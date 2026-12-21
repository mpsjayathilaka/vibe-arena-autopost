#!/usr/bin/env python3
"""
AutoPost Studio — Universal GitHub Actions Runner
Reads autopost.config.json (and optional queue.json), fetches & rotates across
multiple RSS/Atom source URLs, generates branded content via configured AI APIs,
enforces daily budget caps, and publishes to Facebook / Instagram.
"""

import argparse
import base64
import datetime
import hashlib
import html as html_lib
import io
import json
import os
import random
import re
import shutil
import smtplib
import subprocess
import textwrap
import time
import urllib.parse
import xml.etree.ElementTree as ET
from email.message import EmailMessage
from pathlib import Path

import requests
from PIL import Image, ImageDraw, ImageFont, ImageOps


ENGINE_VERSION = "3.0.0"
OUTPUT_DIR = Path("output")
USAGE_LOG = Path("usage_log.json")
HISTORY_FILE = Path("posted_history.json")
QUEUE_FILE = Path("queue.json")
GEMINI_PUBLIC_BASE = "https://generativelanguage.googleapis.com/v1beta"
VERTEX_EXPRESS_BASE = "https://aiplatform.googleapis.com/v1/publishers/google"


def redact_secrets(text) -> str:
    s = str(text or "")
    s = re.sub(r"([?&](?:key|api_key|apikey|access_token|token|client_secret|refresh_token)=)[^&\s'\x22]+", r"\1REDACTED", s, flags=re.IGNORECASE)
    s = re.sub(r"\b(AIza[0-9A-Za-z\-_]{20,}|AQ\.[0-9A-Za-z\-_+/=%]{16,}|EAA[0-9A-Za-z]{20,}|GOCSPX-[0-9A-Za-z\-_]{12,}|1//0[0-9A-Za-z\-_]{16,}|ghp_[0-9A-Za-z]{20,}|github_pat_[0-9A-Za-z_]{20,}|\d{8,10}:[0-9A-Za-z\-_]{30,})\b", "REDACTED", s)
    return s


def is_google_api_key(key: str) -> bool:
    k = (key or "").strip()
    return k.startswith("AIza") or k.startswith("AQ.")


def google_post_with_fallback(base: str, path: str, api_key: str, payload: dict, timeout: int = 60):
    primary_base = (base or GEMINI_PUBLIC_BASE).strip().rstrip("/")
    headers = {"Content-Type": "application/json", "x-goog-api-key": api_key}
    url = f"{primary_base}{path}?key={urllib.parse.quote(api_key, safe='')}"
    try:
        r = requests.post(url, headers=headers, json=payload, timeout=timeout)
    except Exception as exc:
        raise RuntimeError(redact_secrets(exc)) from None
    should_retry = "aiplatform.googleapis.com" not in primary_base and (
        (api_key.startswith("AQ.") and r.status_code in (400, 401, 403))
        or ("generativelanguage.googleapis.com" in primary_base and r.status_code in (401, 403))
    )
    if should_retry:
        fallback_url = f"{VERTEX_EXPRESS_BASE}{path}?key={urllib.parse.quote(api_key, safe='')}"
        print(f"[GoogleAI] Primary endpoint returned {r.status_code}; retrying via Vertex Express endpoint...")
        try:
            r = requests.post(fallback_url, headers=headers, json=payload, timeout=timeout)
        except Exception as exc:
            raise RuntimeError(redact_secrets(exc)) from None
    return r


def load_json(path: Path, default):
    if path.exists():
        try:
            return json.loads(path.read_text(encoding="utf-8"))
        except Exception:
            return default
    return default


def save_json(path: Path, data):
    path.write_text(json.dumps(data, indent=2, ensure_ascii=False), encoding="utf-8")


class PlatformBlockError(RuntimeError):
    """Raised when a social platform returns HTTP 429, 5xx, or a temporary block/throttle error."""


META_THROTTLE_CODES = {4, 17, 32, 341, 368, 613, 80001, 80004}


def get_rate_limit_guard(config: dict) -> dict:
    rg = config.get("rateLimitGuard", {}) or {}
    reels_enabled = bool(config.get("reels", {}).get("enabled", False))
    raw_reels_cap = int(rg.get("maxReelsPerDay", 2 if reels_enabled else 0))
    return {
        "minPostIntervalMinutes": max(0, int(rg.get("minPostIntervalMinutes", 45))),
        "maxPostsPerDay": max(0, int(rg.get("maxPostsPerDay", 6))),
        "maxReelsPerDay": max(0, raw_reels_cap) if reels_enabled else 0,
        "pauseOnRepeatedBlocks": bool(rg.get("pauseOnRepeatedBlocks", True)),
        "maxConsecutiveBlocks": max(1, int(rg.get("maxConsecutiveBlocks", 3))),
        "alertCooldownMinutes": max(5, int(rg.get("alertCooldownMinutes", 180))),
    }


def _parse_utc_iso(ts: str):
    if not ts:
        return None
    try:
        return datetime.datetime.fromisoformat(str(ts).replace("Z", "+00:00")).replace(tzinfo=None)
    except Exception:
        return None


def check_publish_rate_limit(config: dict, platform: str, effective_mode: str = "post"):
    """Returns (allowed: bool, reason: str) enforcing minPostIntervalMinutes, daily caps, and repeated-block pause."""
    rg = get_rate_limit_guard(config)
    usage = load_json(USAGE_LOG, {})
    pub_state = usage.get("publishState", {})
    plat_state = pub_state.get(platform, {})
    now = datetime.datetime.utcnow()
    today = now.strftime("%Y-%m-%d")

    consecutive = int(plat_state.get("consecutiveBlocks", 0))
    if rg["pauseOnRepeatedBlocks"] and consecutive >= rg["maxConsecutiveBlocks"]:
        return False, f"paused after {consecutive} consecutive block/rate-limit errors (limit {rg['maxConsecutiveBlocks']})"

    daily = plat_state.get("dailyCounts", {}).get(today, {})
    if effective_mode == "reel":
        cap = rg["maxReelsPerDay"]
        used = int(daily.get("reel", 0))
        if cap <= 0:
            return False, "Reels publishing disabled or maxReelsPerDay=0"
        if used >= cap:
            return False, f"daily Reels cap reached ({used}/{cap}) for {today}"
    else:
        cap = rg["maxPostsPerDay"]
        used = int(daily.get("post", 0))
        if cap <= 0:
            return False, "maxPostsPerDay=0"
        if used >= cap:
            return False, f"daily Posts cap reached ({used}/{cap}) for {today}"

    min_gap = rg["minPostIntervalMinutes"]
    last_dt = _parse_utc_iso(plat_state.get("lastPublishUtc", ""))
    if min_gap > 0 and last_dt is not None:
        elapsed_min = (now - last_dt).total_seconds() / 60.0
        if elapsed_min < min_gap:
            remain = max(1, int(round(min_gap - elapsed_min)))
            return False, f"minPostIntervalMinutes ({min_gap}m) not met; last publish {int(elapsed_min)}m ago ({remain}m remaining)"

    return True, "ok"


def record_publish_outcome(platform: str, effective_mode: str, success: bool, is_block: bool = False, reason: str = "") -> int:
    usage = load_json(USAGE_LOG, {})
    pub_state = usage.setdefault("publishState", {})
    plat_state = pub_state.setdefault(platform, {})
    now = datetime.datetime.utcnow()
    now_iso = now.strftime("%Y-%m-%dT%H:%M:%SZ")
    today = now.strftime("%Y-%m-%d")

    if success:
        plat_state["lastPublishUtc"] = now_iso
        plat_state["consecutiveBlocks"] = 0
        plat_state["lastError"] = ""
        daily_counts = plat_state.setdefault("dailyCounts", {})
        day_rec = daily_counts.setdefault(today, {"post": 0, "reel": 0})
        key = "reel" if effective_mode == "reel" else "post"
        day_rec[key] = int(day_rec.get(key, 0)) + 1
        # Keep last 14 days of dailyCounts
        if len(daily_counts) > 14:
            for old_k in sorted(daily_counts.keys())[:-14]:
                daily_counts.pop(old_k, None)
        save_json(USAGE_LOG, usage)
        return 0

    if is_block:
        blocks = int(plat_state.get("consecutiveBlocks", 0)) + 1
        plat_state["consecutiveBlocks"] = blocks
        plat_state["lastBlockUtc"] = now_iso
        plat_state["lastError"] = redact_secrets(reason)[:300]
        save_json(USAGE_LOG, usage)
        return blocks

    plat_state["lastError"] = redact_secrets(reason)[:300]
    save_json(USAGE_LOG, usage)
    return int(plat_state.get("consecutiveBlocks", 0))


def _is_block_or_throttle_response(resp, platform: str) -> tuple:
    status = getattr(resp, "status_code", 0)
    if status == 429 or status >= 500:
        return True, f"HTTP {status}"
    try:
        data = resp.json()
    except Exception:
        return False, ""
    if isinstance(data, dict):
        err = data.get("error")
        if isinstance(err, dict):
            code = err.get("code")
            msg = str(err.get("message", ""))
            msg_low = msg.lower()
            if code in META_THROTTLE_CODES or any(k in msg_low for k in ("rate limit", "too many", "temporarily blocked", "quotaexceeded", "ratelimitexceeded", "limit reached", "action blocked")):
                return True, f"API code={code} ({redact_secrets(msg)[:160]})"
            errors_list = err.get("errors")
            if isinstance(errors_list, list):
                for item in errors_list:
                    if isinstance(item, dict) and str(item.get("reason", "")).lower() in ("quotaexceeded", "ratelimitexceeded", "userratelimitexceeded", "backenderror"):
                        return True, f"API reason={item.get('reason')}"
        if data.get("ok") is False and int(data.get("error_code", 0) or 0) in (429, 500, 502, 503, 504):
            return True, f"Telegram error_code={data.get('error_code')}"
    return False, ""


def request_with_backoff(method: str, url: str, platform: str, max_retries: int = 3, **kwargs):
    """Executes an HTTP request with exponential backoff + jitter on 429/5xx/platform throttle responses."""
    last_reason = ""
    for attempt in range(max_retries + 1):
        try:
            resp = requests.request(method, url, **kwargs)
        except requests.RequestException as exc:
            last_reason = redact_secrets(exc)
            if attempt < max_retries:
                delay = min(60.0, (2 ** (attempt + 1)) + random.uniform(0.5, 2.5))
                print(f"[RateLimitGuard:{platform}] Network error ({last_reason}); retrying in {delay:.1f}s ({attempt + 1}/{max_retries})...")
                time.sleep(delay)
                continue
            raise PlatformBlockError(f"{platform} network/timeout after retries: {last_reason}") from None

        is_block, reason = _is_block_or_throttle_response(resp, platform)
        if not is_block:
            return resp

        last_reason = reason
        if attempt < max_retries:
            retry_after = resp.headers.get("Retry-After", "")
            try:
                ra_sec = min(60.0, max(1.0, float(retry_after))) if retry_after else 0.0
            except Exception:
                ra_sec = 0.0
            delay = max(ra_sec, min(60.0, (2 ** (attempt + 1)) + random.uniform(0.5, 2.5)))
            print(f"[RateLimitGuard:{platform}] Throttle/block ({reason}); backing off {delay:.1f}s ({attempt + 1}/{max_retries})...")
            time.sleep(delay)
            continue
        raise PlatformBlockError(f"{platform} rate-limit/block after {max_retries} retries: {last_reason}")

    raise PlatformBlockError(f"{platform} rate-limit/block: {last_reason}")


def send_redacted_block_alert(config: dict, platform: str, consecutive_blocks: int, reason: str):
    """Sends a redacted Telegram and/or SMTP Email alert when repeated blocks halt a run, respecting cooldown."""
    rg = get_rate_limit_guard(config)
    usage = load_json(USAGE_LOG, {})
    pub_state = usage.setdefault("publishState", {})
    now = datetime.datetime.utcnow()
    last_alert_dt = _parse_utc_iso(pub_state.get("lastAlertUtc", ""))
    if last_alert_dt is not None:
        elapsed = (now - last_alert_dt).total_seconds() / 60.0
        if elapsed < rg["alertCooldownMinutes"]:
            print(f"[Alert] Skipping block alert (cooldown active: {int(elapsed)}m / {rg['alertCooldownMinutes']}m).")
            return

    page_name = config.get("page", {}).get("name", "AutoPost Studio Page")
    safe_reason = redact_secrets(reason)[:280]
    alert_text = (
        f"[AutoPost Studio Alert] Publishing paused for '{page_name}' ({platform}) "
        f"after {consecutive_blocks} consecutive rate-limit/block errors. "
        f"Last reason: {safe_reason}"
    )
    sent_any = False

    tg_token = (os.getenv("ALERT_TELEGRAM_BOT_TOKEN", "") or os.getenv("TG_BOT_TOKEN", "")).strip()
    tg_chat = (os.getenv("ALERT_TELEGRAM_CHAT_ID", "") or os.getenv("TG_CHAT_ID", "")).strip()
    if tg_token and tg_chat:
        try:
            r = requests.post(
                f"https://api.telegram.org/bot{tg_token}/sendMessage",
                data={"chat_id": tg_chat, "text": alert_text},
                timeout=20,
            )
            if r.ok:
                print("[Alert] Sent redacted Telegram block alert.")
                sent_any = True
        except Exception as exc:
            print(f"[Alert] Telegram alert failed: {redact_secrets(exc)}")

    smtp_host = os.getenv("ALERT_SMTP_HOST", "").strip()
    smtp_user = os.getenv("ALERT_SMTP_USER", "").strip()
    smtp_pass = os.getenv("ALERT_SMTP_PASS", "").strip()
    email_to = os.getenv("ALERT_EMAIL_TO", "").strip()
    if smtp_host and smtp_user and smtp_pass and email_to:
        try:
            smtp_port = int(os.getenv("ALERT_SMTP_PORT", "587") or "587")
            msg = EmailMessage()
            msg["Subject"] = f"[AutoPost Studio] Publishing Paused — {page_name} ({platform})"
            msg["From"] = smtp_user
            msg["To"] = email_to
            msg.set_content(alert_text)
            with smtplib.SMTP(smtp_host, smtp_port, timeout=20) as server:
                server.starttls()
                server.login(smtp_user, smtp_pass)
                server.send_message(msg)
            print("[Alert] Sent redacted Email block alert.")
            sent_any = True
        except Exception as exc:
            print(f"[Alert] Email alert failed: {redact_secrets(exc)}")

    if sent_any:
        pub_state["lastAlertUtc"] = now.strftime("%Y-%m-%dT%H:%M:%SZ")
        save_json(USAGE_LOG, usage)
    else:
        print(f"[Alert] No Telegram/SMTP alert credentials configured; logged locally: {alert_text}")


def check_and_increment_budget(config: dict, kind: str = "image") -> bool:
    today = datetime.datetime.utcnow().strftime("%Y-%m-%d")
    guard = config.get("budgetGuard", {})
    limit = int(guard.get("maxImagesPerDay" if kind == "image" else "maxVideosPerDay", 5))
    usage = load_json(USAGE_LOG, {})
    day_stats = usage.get(today, {"image": 0, "video": 0})
    if day_stats.get(kind, 0) >= limit:
        print(f"[BudgetGuard] Daily {kind} cap ({limit}) reached for {today}. Skipping.")
        return False
    day_stats[kind] = day_stats.get(kind, 0) + 1
    usage[today] = day_stats
    save_json(USAGE_LOG, usage)
    return True


def get_source_urls(config: dict) -> list:
    posts = config.get("posts", {})
    urls = posts.get("sourceUrls")
    if isinstance(urls, list) and len(urls) > 0:
        return [str(u).strip() for u in urls if str(u).strip()]
    single = str(posts.get("sourceUrl", "")).strip()
    return [single] if single else []


def strip_html(text: str, is_title: bool = False) -> str:
    s = html_lib.unescape(text or "")
    s = re.sub(r"<font[^>]*>[\s\S]*?</font>", " ", s, flags=re.IGNORECASE)
    s = re.sub(r"<[^>]+>", " ", s)
    s = html_lib.unescape(s).replace("\xa0", " ")
    s = re.sub(r"&nbsp;", " ", s, flags=re.IGNORECASE)
    s = re.sub(r"\s+", " ", s).strip()
    if is_title and len(s) > 28:
        s = re.sub(r"\s+[-–—|]\s+[A-Z0-9][A-Za-z0-9 .&'/-]{1,40}$", "", s).strip()
    return s


def upgrade_cdn_image_url(raw_url: str) -> str:
    url = (raw_url or "").strip()
    if not url:
        return ""
    try:
        parsed = urllib.parse.urlsplit(url)
        host = parsed.netloc.lower()
        path = parsed.path
        q = urllib.parse.parse_qs(parsed.query, keep_blank_values=True)
        if "ichef.bbci.co.uk" in host:
            path = re.sub(r"/(standard|news|cpsprodpb)/\d{2,3}/", r"/\1/1024/", path, flags=re.IGNORECASE)
            return urllib.parse.urlunsplit((parsed.scheme, parsed.netloc, path, parsed.query, parsed.fragment))
        if "i.guim.co.uk" in host:
            if "s" not in q and "width" in q:
                try:
                    if int(q["width"][0]) < 1200:
                        q["width"] = ["1200"]
                        return urllib.parse.urlunsplit((parsed.scheme, parsed.netloc, path, urllib.parse.urlencode(q, doseq=True), parsed.fragment))
                except Exception:
                    pass
            return url
        if not any(k in q for k in ("s", "sig", "signature")):
            changed = False
            for param in ("w", "width"):
                if param in q:
                    try:
                        if 0 < int(q[param][0]) < 800:
                            q[param] = ["1200"]
                            changed = True
                    except Exception:
                        pass
            if changed:
                return urllib.parse.urlunsplit((parsed.scheme, parsed.netloc, path, urllib.parse.urlencode(q, doseq=True), parsed.fragment))
    except Exception:
        pass
    return url


def estimate_image_width(url: str, attr_w=0) -> int:
    try:
        w = int(attr_w or 0)
        if w > 0:
            return w
    except Exception:
        pass
    m = re.search(r"[?&](?:width|w)=(\d{2,4})\b", url or "", re.IGNORECASE)
    if m:
        return int(m.group(1))
    m2 = re.search(r"/(?:standard|news|cpsprodpb)/(\d{2,4})/", url or "", re.IGNORECASE)
    if m2:
        return int(m2.group(1))
    return 0


def extract_img_from_html(html_str: str) -> str:
    if not html_str:
        return ""
    for match in re.finditer(r'''<img[^>]+src=["']([^"']+)["']''', html_str, re.IGNORECASE):
        src = (match.group(1) or "").strip()
        low = src.lower()
        if not (low.startswith("http://") or low.startswith("https://")):
            continue
        if any(skip in low for skip in ("pixel", "feedburner", "gravatar", "1x1", "emoji", "tracker")):
            continue
        return upgrade_cdn_image_url(src)
    return ""


def extract_rss_item_image_info(el) -> tuple:
    candidates = []
    for child in el.iter():
        local = child.tag.split("}")[-1].lower()
        if local not in ("content", "enclosure", "thumbnail"):
            continue
        url = (child.attrib.get("url") or child.attrib.get("href") or "").strip()
        if not (url.startswith("http://") or url.startswith("https://")):
            continue
        mime = (child.attrib.get("type") or "").lower()
        medium = (child.attrib.get("medium") or "").lower()
        if mime and not mime.startswith("image/"):
            continue
        if medium and medium != "image":
            continue
        upgraded = upgrade_cdn_image_url(url)
        w = estimate_image_width(upgraded, child.attrib.get("width", 0))
        candidates.append((w, upgraded))
    if candidates:
        candidates.sort(key=lambda pair: pair[0], reverse=True)
        for w, u in candidates:
            if w >= 600:
                return u, w
        return candidates[0][1], candidates[0][0]
    for child in el.iter():
        local = child.tag.split("}")[-1].lower()
        if local in ("encoded", "description", "summary", "content") and child.text:
            found = extract_img_from_html(child.text)
            if found:
                return found, estimate_image_width(found, 0)
    return "", 0


def fetch_article_og_image(article_url: str) -> str:
    if not (article_url and (article_url.startswith("http://") or article_url.startswith("https://"))):
        return ""
    try:
        r = requests.get(article_url, headers={"User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36"}, timeout=15)
        r.raise_for_status()
        html = r.text[:140000]
        patterns = [
            r'''<meta[^>]+(?:property|name)=["'](?:og:image:secure_url|og:image)["'][^>]+content=["']([^"']+)["']''',
            r'''<meta[^>]+content=["']([^"']+)["'][^>]+(?:property|name)=["'](?:og:image:secure_url|og:image)["']''',
            r'''<meta[^>]+(?:property|name)=["']twitter:image(?::src)?["'][^>]+content=["']([^"']+)["']''',
            r'''<meta[^>]+content=["']([^"']+)["'][^>]+(?:property|name)=["']twitter:image(?::src)?["']''',
        ]
        for pat in patterns:
            m = re.search(pat, html, re.IGNORECASE)
            if m and m.group(1):
                return upgrade_cdn_image_url(urllib.parse.urljoin(article_url, html_lib.unescape(m.group(1).strip())))
        fallback_img = extract_img_from_html(html)
        if fallback_img:
            return upgrade_cdn_image_url(urllib.parse.urljoin(article_url, fallback_img))
    except Exception as exc:
        print(f"[RSS] og:image lookup skipped for {article_url}: {exc}")
    return ""


def fetch_rss_items_from_urls(urls: list, per_feed_limit: int = 7) -> list:
    items = []
    seen_feeds = set()
    seen_stories = set()
    headers = {"User-Agent": "AutoPostStudioBot/1.0"}
    for raw_url in urls:
        url = (raw_url or "").strip()
        if not (url.startswith("http://") or url.startswith("https://")):
            continue
        norm_feed = url.rstrip("/").lower()
        if norm_feed in seen_feeds:
            continue
        seen_feeds.add(norm_feed)
        try:
            r = requests.get(url, headers=headers, timeout=20)
            r.raise_for_status()
            root = ET.fromstring(r.content)
            # Standard RSS 2.0 <item> (latest 5-8 per unique feed)
            for item in root.findall(".//item")[:per_feed_limit]:
                title = strip_html(item.findtext("title") or "", is_title=True)
                link = (item.findtext("link") or "").strip()
                desc = strip_html(item.findtext("description") or "")[:300]
                src_img, src_w = extract_rss_item_image_info(item)
                dedup_key = (link or title).strip().lower()
                if title and dedup_key and dedup_key not in seen_stories:
                    seen_stories.add(dedup_key)
                    items.append({"title": title, "link": link, "summary": desc, "source": url, "sourceImageUrl": src_img, "sourceImageWidth": src_w})
            # Atom <entry> (latest 5-8 per unique feed)
            ns = {"atom": "http://www.w3.org/2005/Atom"}
            for entry in root.findall(".//atom:entry", ns)[:per_feed_limit]:
                title = strip_html(entry.findtext("atom:title", namespaces=ns) or "", is_title=True)
                link_el = entry.find("atom:link", ns)
                link = link_el.attrib.get("href", "").strip() if link_el is not None else ""
                summary = strip_html(entry.findtext("atom:summary", namespaces=ns) or "")[:300]
                src_img, src_w = extract_rss_item_image_info(entry)
                dedup_key = (link or title).strip().lower()
                if title and dedup_key and dedup_key not in seen_stories:
                    seen_stories.add(dedup_key)
                    items.append({"title": title, "link": link, "summary": summary, "source": url, "sourceImageUrl": src_img, "sourceImageWidth": src_w})
        except Exception as exc:
            print(f"[RSS] Failed to fetch {url}: {exc}")
    print(f"[RSS] Collected {len(items)} unique stories across {len(seen_feeds)} unique feed(s).")
    return items


def rank_best_rss_item_with_ai(items: list, config: dict):
    if not items:
        return None
    if len(items) == 1:
        return items[0]
    candidates = items[:28]
    page = config.get("page", {})
    posts = config.get("posts", {})
    text_ai = posts.get("textAi") or {}
    text_secret_env = text_ai.get("secretEnv") or ""
    text_key = (os.getenv(text_secret_env, "") if text_secret_env else "").strip()
    text_name_lower = (text_ai.get("name") or "").lower()
    text_endpoint = (text_ai.get("endpoint") or "").strip().rstrip("/")
    text_model = (text_ai.get("model") or (text_ai.get("models") or {}).get("text") or "").strip()
    is_gemini_text = (
        is_google_api_key(text_key)
        or "gemini" in text_name_lower
        or "google" in text_name_lower
        or "generativelanguage.googleapis.com" in text_endpoint
        or "aiplatform.googleapis.com" in text_endpoint
        or text_secret_env.upper() == "GEMINI_API_KEY"
    )
    gemini_key = text_key if (is_google_api_key(text_key) or (is_gemini_text and text_key)) else os.getenv("GEMINI_API_KEY", "").strip()
    compat_key = text_key if (text_key and not is_gemini_text and not is_google_api_key(text_key)) else os.getenv("OPENAI_API_KEY", "").strip()

    lines = []
    for idx, it in enumerate(candidates):
        flag = "[HAS_IMAGE]" if it.get("sourceImageUrl") else "[NO_IMAGE]"
        host = urllib.parse.urlparse(it.get("source", "")).netloc.replace("www.", "")
        snip = f" — {it['summary'][:130]}" if it.get("summary") else ""
        lines.append(f"{idx}. {flag} [{host or 'RSS'}] {it['title']}{snip}")

    joined_lines = "\n".join(lines)
    rank_prompt = (
        f"You are the viral news editor for '{page.get('name', 'Page')}' (Niche: {page.get('niche', 'General')}).\n"
        f"Review these {len(candidates)} latest RSS stories and pick the SINGLE most important, viral, or trending story "
        f"(e.g., breaking match result, major injury, upset, tournament milestone, or major announcement).\n"
        f"When two stories are close in importance, strongly prefer the one marked [HAS_IMAGE].\n\n"
        f"{joined_lines}\n\n"
        f'Return STRICT JSON only: {{"bestIndex": <integer 0-{len(candidates) - 1}>, "reason": "<short reason>"}}'
    )

    raw = ""
    try:
        if gemini_key and (is_gemini_text or not compat_key):
            r = google_post_with_fallback(
                text_endpoint or GEMINI_PUBLIC_BASE,
                f"/models/{text_model or 'gemini-2.5-flash'}:generateContent",
                gemini_key,
                {
                    "contents": [{"parts": [{"text": rank_prompt}]}],
                    "generationConfig": {"responseMimeType": "application/json"},
                },
                timeout=30,
            )
            r.raise_for_status()
            parts = r.json().get("candidates", [{}])[0].get("content", {}).get("parts", [])
            non_thought = [p.get("text", "").strip() for p in parts if not p.get("thought") and p.get("text", "").strip()]
            raw = "\n".join(non_thought) if non_thought else "\n".join(p.get("text", "") for p in parts).strip()
        elif compat_key:
            r = requests.post(
                f"{text_endpoint or 'https://api.openai.com/v1'}/chat/completions",
                headers={"Authorization": f"Bearer {compat_key}"},
                json={
                    "model": text_model or "gpt-4o-mini",
                    "response_format": {"type": "json_object"},
                    "messages": [{"role": "user", "content": rank_prompt}],
                },
                timeout=30,
            )
            r.raise_for_status()
            raw = r.json()["choices"][0]["message"]["content"]
        if raw:
            m = re.search(r"{[sS]*}", clean_json_text(raw))
            if m:
                parsed = json.loads(m.group(0))
                idx = parsed.get("bestIndex", parsed.get("index"))
                if isinstance(idx, int) and 0 <= idx < len(candidates):
                    reason = (parsed.get("reason") or "").strip()
                    print(f"[RSS-AI] Picked #{idx}/{len(candidates)} ({reason}): {candidates[idx]['title']}")
                    return candidates[idx]
    except Exception as exc:
        print(f"[RSS-AI] Smart ranking skipped ({redact_secrets(exc)}); using image-priority fallback.")

    for it in candidates:
        if it.get("sourceImageUrl"):
            return it
    return candidates[0]


def pick_fresh_feed_item(config: dict):
    urls = get_source_urls(config)
    http_urls = [u for u in urls if u.startswith("http://") or u.startswith("https://")]
    if not http_urls:
        return None
    items = fetch_rss_items_from_urls(http_urls, per_feed_limit=7)
    if not items:
        return None
    history = load_json(HISTORY_FILE, [])
    posted_keys = set(history if isinstance(history, list) else [])
    fresh_items = [
        item for item in items
        if (item.get("link") or item.get("title")) and (item.get("link") or item.get("title")) not in posted_keys
    ]
    pool = fresh_items if fresh_items else items
    chosen = rank_best_rss_item_with_ai(pool, config)
    if chosen is None:
        chosen = pool[0]
    chosen_key = chosen.get("link") or chosen.get("title")
    if chosen_key and chosen_key not in posted_keys:
        posted_keys.add(chosen_key)
        save_json(HISTORY_FILE, list(posted_keys)[-300:])
    print(f"[RSS] Selected story from {chosen['source']}: {chosen['title']}")
    cur_w = estimate_image_width(chosen.get("sourceImageUrl", ""), chosen.get("sourceImageWidth", 0))
    if chosen.get("link") and (not chosen.get("sourceImageUrl") or cur_w < 800):
        og_img = fetch_article_og_image(chosen["link"])
        if og_img:
            chosen["sourceImageUrl"] = og_img
            chosen["sourceImageWidth"] = max(1200, estimate_image_width(og_img, 0))
    if chosen.get("sourceImageUrl"):
        print(f"[RSS] High-res source image: {chosen['sourceImageUrl']}")
    return chosen


def clean_json_text(raw: str) -> str:
    txt = (raw or "").strip()
    if txt.startswith("```"):
        txt = re.sub(r"^```(?:json)?s*", "", txt)
        txt = re.sub(r"s*```$", "", txt)
    return txt.strip()


FACT_LOCK_STOPWORDS = {
    "The", "This", "That", "These", "Those", "After", "Before", "When", "Where", "What", "Why", "How", "Who",
    "Breaking", "Update", "Live", "Watch", "Read", "More", "News", "Report", "Latest", "Today", "Tomorrow",
    "Yesterday", "Match", "Game", "Series", "Final", "Win", "Wins", "Loss", "Draw", "Preview", "Review",
    "Exclusive", "Inside", "First", "Second", "Third", "Fourth", "Fifth", "New", "Old", "Big", "Top", "Best",
    "Subscribe", "Comment", "Drop", "Follow", "Share", "Click", "Link", "Shorts", "Reel", "Post", "Video",
    "BBC", "Guardian", "Reuters", "ESPN", "Sky", "Sports", "Sport", "Cricket",
}


def fetch_article_context_text(article_url: str) -> str:
    if not article_url or not article_url.startswith(("http://", "https://")):
        return ""
    try:
        r = requests.get(
            article_url,
            timeout=8,
            headers={"User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AutoPostStudio/1.0"},
        )
        if not r.ok:
            return ""
        raw_html = re.sub(r"<(script|style)[\s\S]*?</\1>", " ", r.text[:150000], flags=re.IGNORECASE)
        snippets = []
        meta_m = re.search(
            r"<meta[^>]+(?:name|property)=['\x22](?:description|og:description)['\x22][^>]+content=['\x22]([^'\x22]+)['\x22]",
            raw_html,
            re.IGNORECASE,
        )
        if meta_m:
            snippets.append(strip_html(meta_m.group(1)))
        for pm in re.finditer(r"<p\b[^>]*>([\s\S]*?)</p>", raw_html, re.IGNORECASE):
            txt = strip_html(pm.group(1))
            if len(txt) >= 45 and not re.search(r"cookie|privacy policy|sign up|subscribe to|all rights reserved|javascript", txt, re.IGNORECASE):
                snippets.append(txt)
                if len(" ".join(snippets)) >= 2200:
                    break
        return " ".join(snippets)[:2200]
    except Exception:
        return ""


def levenshtein_distance(a: str, b: str) -> int:
    s, t = (a or "").lower(), (b or "").lower()
    if s == t:
        return 0
    if not s:
        return len(t)
    if not t:
        return len(s)
    prev = list(range(len(t) + 1))
    for i, cs in enumerate(s, 1):
        curr = [i]
        for j, ct in enumerate(t, 1):
            curr.append(min(prev[j] + 1, curr[j - 1] + 1, prev[j - 1] + (0 if cs == ct else 1)))
        prev = curr
    return prev[-1]


def infer_fact_lock_domain(config: dict, source_urls: list) -> dict:
    page = config.get("page", {})
    posts = config.get("posts", {})
    hay = " ".join(str(x or "") for x in [page.get("niche"), page.get("name"), posts.get("sourceMode"), posts.get("masterPrompt"), *(source_urls or [])]).lower()
    if re.search(r"(cricket|sport|football|soccer|nba|nfl|f1|tennis|rugby|match|tournament|espn|cricinfo|bbc\.co\.uk/sport)", hay):
        return {"id": "sports", "label": "Sports", "entityHint": "players, captains, teams, venues, scores, wickets, tournaments, dates"}
    if re.search(r"(game|gaming|steam|epic|deal|discount|freebie|playstation|xbox|nintendo|gog|price drop)", hay):
        return {"id": "gaming_deals", "label": "Gaming & Deals", "entityHint": "game titles, discount %, prices, currencies, platforms/stores, dates"}
    if re.search(r"(news|explainer|world|politics|economy|finance|market|tech|science|ai|australia|usa|history|travel)", hay):
        return {"id": "news_explainers", "label": "News & Explainers", "entityHint": "people, countries/cities, organizations, statistics, dates, quotes"}
    return {"id": "general", "label": "General", "entityHint": "proper nouns, brand/product names, prices/percentages, numbers, units, URLs"}


def extract_verified_source_facts(source_text: str, domain: dict = None) -> dict:
    clean_src = strip_html(source_text or "")
    entities = {}
    for m in re.finditer(r"\b([A-Z][a-zA-Z0-9'’:&-]{1,}(?:\s+(?:de|van|von|al|el|of|the|and|for)?\s*[A-Z0-9][a-zA-Z0-9'’:&-]{1,}){1,3})\b", clean_src):
        phrase = re.sub(r"\s+", " ", m.group(1)).strip()
        parts = phrase.split(" ")
        if all(p in FACT_LOCK_STOPWORDS for p in parts):
            continue
        trimmed = " ".join(parts[1:]) if (parts[0] in FACT_LOCK_STOPWORDS and len(parts) >= 2) else phrase
        if len(trimmed) >= 4 and " " in trimmed and trimmed.lower() not in entities:
            entities[trimmed.lower()] = trimmed

    nums = []
    seen_nums = set()
    for pat in (
        r"(?:[$€£¥₹]|USD|AUD|EUR|GBP|LKR|Rs\.?)\s*\d[\d,]*(?:\.\d{1,2})?",
        r"\b\d{1,3}(?:\.\d+)?%\s*(?:off|discount)?\b",
        r"\b\d{1,3}\s*[-/]\s*\d{1,2}\b",
        r"\b\d{1,3}\*",
        r"\b\d{1,4}(?:\.\d+)?\s*(?:runs?|wickets?|wkts?|overs?|balls?|sixes|fours|centuries|fifties|million|billion|thousand|GB|TB|Hz|FPS|km|miles)\b",
        r"\b(?:19|20)\d{2}\b",
    ):
        for nm in re.finditer(pat, clean_src, re.IGNORECASE):
            val = re.sub(r"\s+", " ", nm.group(0)).strip()
            if val.lower() not in seen_nums:
                seen_nums.add(val.lower())
                nums.append(val)
    return {
        "domain": domain or {"id": "general", "label": "General", "entityHint": "proper nouns, brand/product names, prices, numbers, dates"},
        "sourceText": clean_src,
        "verifiedEntities": list(entities.values())[:32],
        "verifiedNumbers": nums[:28],
    }


def run_fact_lock_audit(draft: dict, source_facts: dict) -> tuple:
    fields = ("headline", "hook", "caption", "firstComment")
    working = {f: str((draft or {}).get(f) or "") for f in fields}
    entities = [e for e in (source_facts.get("verifiedEntities") or []) if " " in e]
    source_norm = re.sub(r"\s+", " ", (source_facts.get("sourceText") or "").lower())
    source_digits = set(re.findall(r"\b\d+(?:\.\d+)?\b", source_norm))
    spelling_fixes = []
    fixed_set = set()

    for _ in range(10):
        changed = False
        for f in fields:
            if not working[f]:
                continue
            scrubbed = strip_html(working[f], is_title=(f == "headline")) if f == "headline" else html_lib.unescape(working[f]).replace("\u00a0", " ").strip()
            if scrubbed != working[f]:
                working[f] = scrubbed
                changed = True
        if entities:
            for f in fields:
                if not working[f]:
                    continue
                for cm in re.finditer(r"\b([A-Z][a-zA-Z0-9'’-]{1,}\s+[A-Z][a-zA-Z0-9'’-]{1,}(?:\s+[A-Z][a-zA-Z0-9'’-]{1,})?)\b", working[f]):
                    cand = cm.group(1)
                    cand_low = cand.lower()
                    if any(e.lower() == cand_low for e in entities):
                        continue
                    c_parts = cand.split()
                    for canon in entities:
                        k_parts = canon.split()
                        if len(k_parts) != len(c_parts):
                            continue
                        f_dist = levenshtein_distance(c_parts[0], k_parts[0])
                        l_dist = levenshtein_distance(c_parts[-1], k_parts[-1])
                        full_dist = levenshtein_distance(cand_low, canon.lower())
                        max_f = min(3, max(2, max(len(c_parts[0]), len(k_parts[0])) // 2))
                        max_l = min(3, max(2, max(len(c_parts[-1]), len(k_parts[-1])) // 2))
                        near = (
                            (c_parts[-1].lower() == k_parts[-1].lower() and 1 <= f_dist <= max_f and len(c_parts[0]) >= 4 and c_parts[0][0].lower() == k_parts[0][0].lower())
                            or (c_parts[0].lower() == k_parts[0].lower() and 1 <= l_dist <= max_l and len(c_parts[-1]) >= 4 and c_parts[-1][0].lower() == k_parts[-1][0].lower())
                            or (1 <= full_dist <= 2 and len(canon) >= 8 and c_parts[0][0].lower() == k_parts[0][0].lower() and c_parts[-1][0].lower() == k_parts[-1][0].lower())
                        )
                        if near:
                            pat = re.compile(r"\b" + re.escape(cand) + r"\b")
                            for tf in fields:
                                if working[tf] and pat.search(working[tf]):
                                    working[tf] = pat.sub(canon, working[tf])
                                    changed = True
                            if canon not in fixed_set:
                                fixed_set.add(canon)
                                spelling_fixes.append(canon)
                            break
        if not changed:
            break

    issues = []
    if len(source_norm) >= 20:
        check_txt = " ".join(working[f] for f in ("headline", "hook", "caption") if working[f])
        unverified = []
        seen_flag = set()
        for pat in (
            r"(?:[$€£¥₹]|USD|AUD|EUR|GBP|LKR|Rs\.?)\s*\d[\d,]*(?:\.\d{1,2})?",
            r"\b\d{1,3}(?:\.\d+)?%",
            r"\b\d{1,3}\s*[-/]\s*\d{1,2}\b",
            r"\b\d{2,3}\*",
            r"\b\d{1,4}(?:\.\d+)?\s+(?:runs?|wickets?|wkts?|overs?|balls?|sixes|fours|centuries|fifties|million|billion)\b",
            r"\b(?:19|20)\d{2}\b",
        ):
            for sm in re.finditer(pat, check_txt, re.IGNORECASE):
                tok = re.sub(r"\s+", " ", sm.group(0)).strip()
                ntok = tok.lower()
                if ntok in ("2025", "2026", "2027"):
                    continue
                tok_nums = re.findall(r"\d+(?:\.\d+)?", ntok)
                in_src = (ntok in source_norm) or (ntok.replace(" ", "") in source_norm.replace(" ", ""))
                all_digits = bool(tok_nums) and all(d in source_digits for d in tok_nums)
                if not in_src and not all_digits and ntok not in seen_flag:
                    seen_flag.add(ntok)
                    unverified.append(tok)
        if unverified:
            issues.append(f"Unverified figure/price/score not in source: {', '.join(unverified[:4])}")

    status = "needs_fact_check" if issues else ("fixed" if spelling_fixes else "verified")
    return working, {"factCheckStatus": status, "factCheckIssues": issues, "spellingFixes": spelling_fixes}


def generate_copy_with_ai(config: dict, mode: str = "post") -> dict:
    page = config.get("page", {})
    posts = config.get("posts", {})
    reels = config.get("reels", {})
    brand = config.get("brandKit", {})
    source_urls = get_source_urls(config)
    feed_item = pick_fresh_feed_item(config)

    fact_domain = infer_fact_lock_domain(config, source_urls)
    article_body = fetch_article_context_text(feed_item["link"]) if (feed_item and feed_item.get("link")) else ""
    combined_source = "\n".join(x for x in ((feed_item or {}).get("title", ""), (feed_item or {}).get("summary", ""), article_body) if x)
    source_facts = extract_verified_source_facts(combined_source, fact_domain)
    ent_line = ", ".join(source_facts["verifiedEntities"]) or "(use only exact names from source)"
    num_line = ", ".join(source_facts["verifiedNumbers"]) or "(NONE in source — do NOT invent prices, discounts, scores, stats, or dates)"
    fact_lock_block = (
        f"\nFACT-LOCK & SPELLING WHITELIST — {fact_domain['label'].upper()} (STRICT ANTI-HALLUCINATION RULES):\n"
        f"- Domain Focus: {fact_domain['entityHint']}\n"
        f"- Verified Entities (USE EXACT SPELLING ONLY): {ent_line}\n"
        f"- Verified Figures / Scores / Prices / Discounts / Dates: {num_line}\n"
        f"- NEVER invent scores, prices, discount %, run/wicket totals, statistics, or dates not in the source text.\n"
        f"- NEVER leave raw HTML entities (&nbsp;, &amp;, &quot;) in the output.\n"
    ) if feed_item else ""

    source_context = ""
    if feed_item:
        article_excerpt_line = f"Article Excerpt: {article_body[:1400]}\n" if article_body else ""
        source_context = (
            f"\nLatest Feed Story:\n"
            f"Title: {feed_item['title']}\n"
            f"Summary: {feed_item['summary']}\n"
            f"{article_excerpt_line}"
            f"Link: {feed_item['link']}\n"
            f"{fact_lock_block}"
        )
    elif source_urls:
        source_context = f"\nReference Sources / Keywords: {', '.join(source_urls)}\n"

    platforms = page.get("platforms", [])
    is_youtube_shorts = (mode == "reel") or ("youtube" in platforms)
    prompt = (
        f"You are the automated social media creator for '{page.get('name', 'Page')}' "
        f"(Niche: {page.get('niche', 'General')}, Language: {posts.get('language', 'English')}).\n"
        f"Mode: {'YouTube Shorts / 9:16 Reel' if mode == 'reel' else mode}.\n"
        f"Master Prompt: {posts.get('masterPrompt', 'Write an engaging social post.')}\n"
        f"Visual Style: {reels.get('visualPrompt', '') if mode == 'reel' else posts.get('visualPrompt', '')}\n"
        f"Brand Notes: {brand.get('characterNotes', '')}\n"
        f"Hashtags: {posts.get('hashtags', '')}{' #Shorts' if is_youtube_shorts else ''}\n"
        f"Link Rule: {posts.get('linkRule', 'first_comment')}\n"
        f"{source_context}"
        f"Return STRICT JSON with keys: headline, hook, caption, firstComment, visualCue (vivid 1-2 sentence {'9:16 vertical keyframe' if mode == 'reel' else 'image'} generation prompt)."
    )
    if mode == "reel":
        prompt += (
            f"\nShorts/Reel Format: 9:16 (1080x1920), Duration: {reels.get('duration', '30s')}, "
            f"Hook: {reels.get('hookStyle', '')}, Script: {reels.get('scriptPrompt', '')}. "
            f"Format caption as a concise YouTube Shorts / Reel description with #Shorts and niche hashtags."
        )

    text_ai = posts.get("textAi") or {}
    text_secret_env = text_ai.get("secretEnv") or ""
    text_key = (os.getenv(text_secret_env, "") if text_secret_env else "").strip()
    text_name_lower = (text_ai.get("name") or "").lower()
    text_endpoint = (text_ai.get("endpoint") or "").strip().rstrip("/")
    text_model = (text_ai.get("model") or (text_ai.get("models") or {}).get("text") or "").strip()
    is_gemini_text = (
        is_google_api_key(text_key)
        or "gemini" in text_name_lower
        or "google" in text_name_lower
        or "generativelanguage.googleapis.com" in text_endpoint
        or "aiplatform.googleapis.com" in text_endpoint
        or text_secret_env.upper() == "GEMINI_API_KEY"
    )
    gemini_key = text_key if (is_google_api_key(text_key) or (is_gemini_text and text_key)) else os.getenv("GEMINI_API_KEY", "").strip()
    compat_key = text_key if (text_key and not is_gemini_text and not is_google_api_key(text_key)) else os.getenv("OPENAI_API_KEY", "").strip()

    def parse_ai_output(raw_text: str) -> dict:
        txt = clean_json_text(raw_text)
        if not txt:
            return {}
        parsed = None
        try:
            parsed = json.loads(txt)
        except Exception:
            m = re.search(r"\{[\s\S]*\}", txt)
            if m:
                try:
                    parsed = json.loads(m.group(0))
                except Exception:
                    parsed = None
        if isinstance(parsed, list) and parsed:
            parsed = parsed[0]
        if isinstance(parsed, dict):
            low = {re.sub(r"[^a-z0-9]", "", str(k).lower()): v for k, v in parsed.items()}
            def pick(*keys):
                for k in keys:
                    v = low.get(k)
                    if isinstance(v, str) and v.strip():
                        return v.strip()
                return ""
            extra_tags = low.get("hashtags") or low.get("tags") or ""
            if isinstance(extra_tags, list):
                extra_tags = " ".join(str(x).strip() for x in extra_tags if str(x).strip())
            cap = pick("caption", "postcaption", "socialcaption", "body", "content", "message", "text", "script")
            if cap and isinstance(extra_tags, str) and extra_tags.strip():
                first_tok = extra_tags.strip().split()[0].lower()
                if first_tok not in cap.lower():
                    cap = f"{cap}\n\n{extra_tags.strip()}"
            return {
                "headline": pick("headline", "title", "header"),
                "hook": pick("hook", "openinghook", "spokenhook"),
                "caption": cap,
                "firstComment": pick("firstcomment", "comment", "cta"),
                "visualCue": pick("visualcue", "imageprompt", "visualprompt"),
            }
        return {"headline": (feed_item or {}).get("title", ""), "hook": "", "caption": txt}

    def finalize_post_data(data_obj: dict, allow_retry: bool = False) -> dict:
        out = dict(data_obj or {})
        audited, fc_meta = run_fact_lock_audit(out, source_facts)
        if fc_meta["factCheckStatus"] == "needs_fact_check" and allow_retry and gemini_key and feed_item:
            print(f"[FactLock] Mismatch detected ({'; '.join(fc_meta['factCheckIssues'])}); running 1 correction pass...")
            try:
                fix_prompt = (
                    f"Fix ONLY the fact-check issues below using STRICTLY the verified source text.\n"
                    f"Issues: {'; '.join(fc_meta['factCheckIssues'])}\n"
                    f"{fact_lock_block}"
                    f"Source Text:\n{combined_source[:1800]}\n"
                    f"Draft JSON: {json.dumps(audited, ensure_ascii=False)}\n"
                    f"Return STRICT JSON with keys: headline, hook, caption, firstComment."
                )
                model = text_model or "gemini-2.5-flash"
                base = text_endpoint or GEMINI_PUBLIC_BASE
                fr = google_post_with_fallback(
                    base,
                    f"/models/{model}:generateContent",
                    gemini_key,
                    {"contents": [{"parts": [{"text": fix_prompt}]}], "generationConfig": {"responseMimeType": "application/json"}},
                    timeout=45,
                )
                if fr.ok:
                    fparts = fr.json().get("candidates", [{}])[0].get("content", {}).get("parts", [])
                    fraw = "\n".join(p.get("text", "").strip() for p in fparts if not p.get("thought") and p.get("text", "").strip())
                    fparsed = parse_ai_output(fraw)
                    if fparsed.get("caption") or fparsed.get("headline"):
                        audited, fc_meta = run_fact_lock_audit({**audited, **{k: v for k, v in fparsed.items() if v}}, source_facts)
            except Exception as fexc:
                print(f"[FactLock] Correction retry skipped ({redact_secrets(fexc)}).")

        if fc_meta["factCheckStatus"] == "needs_fact_check" and feed_item:
            print(f"[FactLock] Unverified stats remained ({'; '.join(fc_meta['factCheckIssues'])}); reverting to strictly source-grounded RSS copy.")
            audited["headline"] = feed_item.get("title", "")
            audited["caption"] = f"{feed_item.get('title', '')}\n\n{feed_item.get('summary', '')}".strip()
            audited, fc_meta = run_fact_lock_audit(audited, source_facts)
        elif fc_meta["spellingFixes"]:
            print(f"[FactLock] Spelling auto-corrected from source whitelist: {', '.join(fc_meta['spellingFixes'])}")
        else:
            print("[FactLock] Fact-Locked ✓ (all names, scores & entities verified).")

        out.update(audited)
        out["factCheckStatus"] = fc_meta["factCheckStatus"]
        out["spellingFixes"] = fc_meta["spellingFixes"]
        out["factCheckIssues"] = fc_meta.get("factCheckIssues", [])
        headline = strip_html(out.get("headline") or (feed_item or {}).get("title") or f"{page.get('name', 'AutoPost')} Update", is_title=True)
        raw_cap = (out.get("caption") or "").strip()
        if not raw_cap:
            summary_txt = strip_html((feed_item or {}).get("summary", ""))
            raw_cap = f"{headline}\n\n{summary_txt}" if summary_txt else headline
        shorts_tag = "#Shorts" if (mode == "reel" or (bool(reels.get("enabled", False)) and "youtube" in page.get("platforms", []))) else ""
        raw_tags = f"{posts.get('hashtags', '')} {brand.get('hashtags', '')} {shorts_tag}".strip()
        tags = [t if t.startswith("#") else f"#{t}" for t in raw_tags.split() if t.strip()]
        missing_tags = [t for t in dict.fromkeys(tags) if t.lower() not in raw_cap.lower()]
        out["headline"] = headline
        if mode == "reel" and not out.get("hook"):
            out["hook"] = reels.get("hookStyle") or f"Breaking: {headline[:72]}"
        out["caption"] = (f"{raw_cap}\n\n{' '.join(missing_tags)}" if missing_tags else raw_cap).strip()
        if feed_item and feed_item.get("link"):
            out["sourceUrl"] = str(feed_item["link"]).strip()
            if posts.get("linkRule") == "first_comment" and not out.get("firstComment"):
                out["firstComment"] = f"Read more: {feed_item['link']}"
        if feed_item and feed_item.get("sourceImageUrl"):
            out["sourceImageUrl"] = feed_item["sourceImageUrl"]
        return out

    if gemini_key and (is_gemini_text or not compat_key):
        try:
            model = text_model or "gemini-2.5-flash"
            base = text_endpoint or GEMINI_PUBLIC_BASE
            r = google_post_with_fallback(
                base,
                f"/models/{model}:generateContent",
                gemini_key,
                {
                    "contents": [{"parts": [{"text": prompt}]}],
                    "generationConfig": {"responseMimeType": "application/json"},
                },
                timeout=60,
            )
            r.raise_for_status()
            parts = r.json().get("candidates", [{}])[0].get("content", {}).get("parts", [])
            non_thought = [p.get("text", "").strip() for p in parts if not p.get("thought") and p.get("text", "").strip()]
            raw = "\n".join(non_thought) if non_thought else "\n".join(p.get("text", "") for p in parts).strip()
            return finalize_post_data(parse_ai_output(raw), allow_retry=True)
        except Exception as exc:
            print(f"[TextAI] Gemini parse/request failed ({redact_secrets(exc)}); using structured RSS Blueprint caption fallback.")

    if compat_key:
        try:
            model = text_model or "gpt-4o-mini"
            base = text_endpoint or "https://api.openai.com/v1"
            r = requests.post(
                f"{base}/chat/completions",
                headers={"Authorization": f"Bearer {compat_key}"},
                json={
                    "model": model,
                    "response_format": {"type": "json_object"},
                    "messages": [{"role": "user", "content": prompt}],
                },
                timeout=60,
            )
            r.raise_for_status()
            raw = r.json()["choices"][0]["message"]["content"]
            return finalize_post_data(parse_ai_output(raw), allow_retry=True)
        except Exception as exc:
            print(f"[TextAI] OpenAI-compatible request failed ({redact_secrets(exc)}); using structured RSS Blueprint caption fallback.")

    fallback_title = feed_item["title"] if feed_item else f"{page.get('name', 'AutoPost')} Daily Update"
    fallback_comment = f"Read more: {feed_item['link']}" if (feed_item and feed_item.get("link") and posts.get("linkRule") == "first_comment") else ""
    return finalize_post_data({
        "headline": fallback_title,
        "caption": "",
        "firstComment": fallback_comment,
        "visualCue": posts.get("visualPrompt", "") or f"High-impact editorial social graphic for {fallback_title}",
        "sourceImageUrl": (feed_item or {}).get("sourceImageUrl", ""),
    })


def hex_to_rgb(hex_str: str, fallback=(99, 102, 241)):
    try:
        h = hex_str.lstrip("#")
        return tuple(int(h[i : i + 2], 16) for i in (0, 2, 4))
    except Exception:
        return fallback


def build_brand_card(config: dict, headline: str, mode: str = "post") -> Path:
    OUTPUT_DIR.mkdir(parents=True, exist_ok=True)
    out_path = OUTPUT_DIR / "post_card.jpg"
    brand = config.get("brandKit", {})
    c1 = hex_to_rgb(brand.get("primaryColor", "#6366f1"))
    c2 = hex_to_rgb(brand.get("accentColor", "#10b981"))

    w, h = (1080, 1920) if mode == "reel" else (1080, 1350)
    img = Image.new("RGB", (w, h), c1)
    draw = ImageDraw.Draw(img)

    for y in range(h):
        ratio = y / h
        r = int(c1[0] * (1 - ratio) + c2[0] * ratio)
        g = int(c1[1] * (1 - ratio) + c2[1] * ratio)
        b = int(c1[2] * (1 - ratio) + c2[2] * ratio)
        draw.line([(0, y), (w, y)], fill=(r, g, b))

    draw.rounded_rectangle([70, 220, w - 70, h - 220], radius=36, fill=(14, 19, 29))

    try:
        font_lg = ImageFont.truetype("/usr/share/fonts/truetype/dejavu/DejaVuSans-Bold.ttf", 58)
        font_sm = ImageFont.truetype("/usr/share/fonts/truetype/dejavu/DejaVuSans.ttf", 30)
    except Exception:
        font_lg = ImageFont.load_default()
        font_sm = ImageFont.load_default()

    page_name = config.get("page", {}).get("name", "AutoPost Studio")
    draw.text((120, 280), page_name.upper(), fill=(165, 180, 252), font=font_sm)

    wrapped = textwrap.wrap(headline or page_name, width=22)
    y_cursor = 420
    for line in wrapped[:6]:
        draw.text((120, y_cursor), line, fill=(248, 250, 252), font=font_lg)
        y_cursor += 82

    img = apply_watermark_if_present(img, config)
    img.save(out_path, "JPEG", quality=92)
    print(f"[Card] Generated fallback card {out_path}")
    return out_path


def apply_watermark_if_present(img: Image.Image, config: dict) -> Image.Image:
    brand = config.get("brandKit", {})
    pos = brand.get("watermarkPos", "bottom_right")
    logo_path = Path("brand_logo.png")
    if pos == "none" or not logo_path.exists():
        return img
    try:
        logo = Image.open(logo_path).convert("RGBA")
        max_side = int(min(img.size) * 0.14)
        logo.thumbnail((max_side, max_side), Image.Resampling.LANCZOS)
        pad = 28
        w, h = img.size
        lw, lh = logo.size
        coords = {
            "top_left": (pad, pad),
            "top_right": (w - lw - pad, pad),
            "bottom_left": (pad, h - lh - pad),
            "bottom_right": (w - lw - pad, h - lh - pad),
        }.get(pos, (w - lw - pad, h - lh - pad))
        base = img.convert("RGBA")
        base.alpha_composite(logo, coords)
        return base.convert("RGB")
    except Exception as exc:
        print(f"[Watermark] Skipped: {exc}")
        return img


def save_fitted_image(raw_bytes: bytes, config: dict, mode: str = "post") -> Path:
    OUTPUT_DIR.mkdir(parents=True, exist_ok=True)
    out_path = OUTPUT_DIR / "post_card.jpg"
    target_size = (1080, 1920) if mode == "reel" else (1080, 1350)
    img = Image.open(io.BytesIO(raw_bytes)).convert("RGB")
    img = ImageOps.fit(img, target_size, method=Image.Resampling.LANCZOS, centering=(0.5, 0.35))
    img = apply_watermark_if_present(img, config)
    img.save(out_path, "JPEG", quality=94, subsampling=0)
    print(f"[ImageAI] Paid Mode • Native AI Image saved to {out_path} ({target_size[0]}x{target_size[1]})")
    return out_path


def render_infographic_card(raw_bytes: bytes, config: dict, headline: str, mode: str = "post", hook: str = "") -> Path:
    OUTPUT_DIR.mkdir(parents=True, exist_ok=True)
    out_path = OUTPUT_DIR / "post_card.jpg"
    is_vertical = (mode == "reel")
    w, h = (1080, 1920) if is_vertical else (1080, 1350)
    brand = config.get("brandKit", {})
    card_theme = (brand.get("cardTheme") or "dark_broadcast").strip()
    primary = hex_to_rgb(brand.get("primaryColor", "#6366f1"), (99, 102, 241))
    accent = hex_to_rgb(brand.get("accentColor", "#10b981"), (16, 185, 129))

    base = Image.open(io.BytesIO(raw_bytes)).convert("RGB")
    base = ImageOps.fit(base, (w, h), method=Image.Resampling.LANCZOS, centering=(0.5, 0.35)).convert("RGBA")

    scrim = Image.new("RGBA", (w, h), (0, 0, 0, 0))
    sdraw = ImageDraw.Draw(scrim)
    if card_theme == "light_editorial":
        if is_vertical:
            for y in range(0, 300):
                alpha = int(215 * (1 - (y / 300)))
                sdraw.line([(0, y), (w, y)], fill=(248, 250, 252, alpha))
        start_y = int(h * (0.46 if is_vertical else 0.42))
        span = max(1, h - start_y)
        for y in range(start_y, h):
            ratio = (y - start_y) / span
            alpha = int(min(250, (ratio ** 1.15) * 250))
            sdraw.line([(0, y), (w, y)], fill=(248, 250, 252, alpha))
    elif card_theme == "bold_minimal":
        for y in range(h):
            ratio = y / h
            r = int(primary[0] * (1 - ratio) + accent[0] * ratio)
            g = int(primary[1] * (1 - ratio) + accent[1] * ratio)
            b = int(primary[2] * (1 - ratio) + accent[2] * ratio)
            sdraw.line([(0, y), (w, y)], fill=(r, g, b, 198))
        sdraw.rectangle([42, 42, w - 42, h - 42], outline=(255, 255, 255, 95), width=3)
    else:
        if is_vertical:
            for y in range(0, 340):
                alpha = int(200 * (1 - (y / 340)))
                sdraw.line([(0, y), (w, y)], fill=(8, 12, 20, alpha))
        start_y = int(h * (0.48 if is_vertical else 0.44))
        span = max(1, h - start_y)
        for y in range(start_y, h):
            ratio = (y - start_y) / span
            alpha = int(min(242, (ratio ** 1.35) * 242))
            sdraw.line([(0, y), (w, y)], fill=(8, 12, 20, alpha))

    base = Image.alpha_composite(base, scrim)
    draw = ImageDraw.Draw(base)

    hl_size = (66 if is_vertical else 60) if card_theme == "bold_minimal" else (60 if is_vertical else 54)
    try:
        font_hl = ImageFont.truetype("/usr/share/fonts/truetype/dejavu/DejaVuSans-Bold.ttf", hl_size)
        font_kicker = ImageFont.truetype("/usr/share/fonts/truetype/dejavu/DejaVuSans-Bold.ttf", 26)
        font_sub = ImageFont.truetype("/usr/share/fonts/truetype/dejavu/DejaVuSans.ttf", 28)
    except Exception:
        font_hl = ImageFont.load_default()
        font_kicker = ImageFont.load_default()
        font_sub = ImageFont.load_default()

    if is_vertical:
        platforms = config.get("page", {}).get("platforms", [])
        pill_txt = "SHORTS • 9:16 KEYFRAME" if "youtube" in platforms else "REEL • 9:16 KEYFRAME"
        pill_bg = (15, 23, 42, 255) if card_theme == "light_editorial" else ((255, 255, 255, 255) if card_theme == "bold_minimal" else (*accent, 255))
        pill_fg = (248, 250, 252, 255) if card_theme == "light_editorial" else (8, 12, 20, 255)
        draw.rounded_rectangle([68, 76, 468, 126], radius=8 if card_theme == "bold_minimal" else 24, fill=pill_bg)
        draw.text((92, 87), pill_txt, fill=pill_fg, font=font_kicker)

    page_name = (config.get("page", {}).get("name") or "AUTO POST").upper()
    wrapped = textwrap.wrap((headline or page_name).strip(), width=22 if card_theme == "bold_minimal" else (24 if is_vertical else 26))[:4]
    line_h = (80 if is_vertical else 72) if card_theme == "bold_minimal" else (74 if is_vertical else 68)
    block_h = len(wrapped) * line_h
    y_text = h - (260 if is_vertical else 110) - block_h

    kicker_col = (*primary, 255) if card_theme == "light_editorial" else ((255, 255, 255, 255) if card_theme == "bold_minimal" else (*accent, 255))
    draw.rounded_rectangle([68, y_text - 56, 148, y_text - 48], radius=4, fill=kicker_col)
    draw.text((164, y_text - 68), page_name, fill=kicker_col, font=font_kicker)

    hl_fill = (15, 23, 42, 255) if card_theme == "light_editorial" else (248, 250, 252, 255)
    for line in wrapped:
        if card_theme != "light_editorial":
            draw.text((70, y_text + 3), line, fill=(0, 0, 0, 180), font=font_hl)
        draw.text((68, y_text), line, fill=hl_fill, font=font_hl)
        y_text += line_h

    if is_vertical and hook:
        sub_fill = (51, 65, 85, 255) if card_theme == "light_editorial" else (203, 213, 225, 255)
        draw.text((68, y_text + 16), hook.strip()[:62], fill=sub_fill, font=font_sub)

    final_img = apply_watermark_if_present(base.convert("RGB"), config)
    final_img.save(out_path, "JPEG", quality=94, subsampling=0)
    print(f"[Infographic] Rendered Free Mode ({card_theme}) {'9:16 Shorts/Reel keyframe' if is_vertical else '4:5 card'} {out_path} ({w}x{h})")
    return out_path


def render_free_reel_video(card_path: Path, post_data: dict, config: dict):
    if not shutil.which("ffmpeg"):
        print("[FreeReel] ffmpeg not installed; skipping MP4 render.")
        return None
    OUTPUT_DIR.mkdir(parents=True, exist_ok=True)
    audio_path = OUTPUT_DIR / "reel_voice.mp3"
    video_path = OUTPUT_DIR / "reel_video.mp4"
    hook_txt = (post_data.get("hook") or "").strip()
    body_txt = (post_data.get("caption") or post_data.get("headline") or "").split("#")[0].strip()
    narration = (f"{hook_txt}. {body_txt}" if hook_txt and hook_txt.lower() not in body_txt.lower() else body_txt)[:600]
    voice = (config.get("reels", {}).get("edgeVoice") or "en-US-AriaNeural").strip()
    has_audio = False
    if narration:
        try:
            subprocess.run(
                ["edge-tts", "--voice", voice, "--text", narration, "--write-media", str(audio_path)],
                check=True,
                timeout=60,
            )
            has_audio = audio_path.exists() and audio_path.stat().st_size > 1024
        except Exception as exc:
            print(f"[FreeReel] edge-tts skipped: {exc}")
    try:
        cmd = ["ffmpeg", "-y", "-loop", "1", "-i", str(card_path)]
        if has_audio:
            cmd += ["-i", str(audio_path)]
        else:
            cmd += ["-f", "lavfi", "-i", "anullsrc=channel_layout=stereo:sample_rate=44100"]
        cmd += [
            "-vf", "scale=1080:1920:force_original_aspect_ratio=increase,crop=1080:1920,zoompan=z='min(zoom+0.0008,1.14)':d=300:x='iw/2-(iw/zoom/2)':y='ih/2-(ih/zoom/2)':s=1080x1920:fps=25",
            "-c:v", "libx264", "-pix_fmt", "yuv420p", "-r", "25", "-c:a", "aac", "-b:a", "128k", "-movflags", "+faststart",
        ]
        if has_audio:
            cmd += ["-shortest"]
        else:
            cmd += ["-t", "12"]
        cmd.append(str(video_path))
        subprocess.run(cmd, check=True, timeout=180)
        print(f"[FreeReel] Rendered 9:16 (1080x1920) Ken Burns MP4 to {video_path} (audio={'edge-tts' if has_audio else 'silent-aac'})")
        return video_path
    except Exception as exc:
        print(f"[FreeReel] FFmpeg render skipped: {exc}")
        return None


def validate_media_aspect_and_resolution(img_path: Path, mode: str = "post") -> Path:
    """Ensures generated media matches exact 4:5 (1080x1350) or 9:16 (1080x1920) dimensions."""
    target_w, target_h = (1080, 1920) if mode == "reel" else (1080, 1350)
    expected_ratio = target_w / float(target_h)
    ratio_label = "9:16" if mode == "reel" else "4:5"
    img = Image.open(img_path).convert("RGB")
    w, h = img.size
    actual_ratio = (w / float(h)) if h else 0.0
    if w < target_w or h < target_h or abs(actual_ratio - expected_ratio) > 0.02:
        print(f"[MediaGuard] Resizing/fitting {w}x{h} -> {target_w}x{target_h} ({ratio_label})")
        img = ImageOps.fit(img, (target_w, target_h), method=Image.Resampling.LANCZOS)
        img.save(img_path, format="JPEG", quality=94, subsampling=0)
    else:
        print(f"[MediaGuard] Validated {w}x{h} ({ratio_label})")
    return img_path


def build_clean_local_fallback_asset(config: dict, mode: str = "post") -> Path:
    """Tier (d) deterministic clean local fallback asset that cannot fail even without fonts/network."""
    OUTPUT_DIR.mkdir(parents=True, exist_ok=True)
    w, h = (1080, 1920) if mode == "reel" else (1080, 1350)
    brand = config.get("brandKit", {})
    bg_rgb = hex_to_rgb(brand.get("primaryColor", "#1e293b"))
    canvas = Image.new("RGB", (w, h), bg_rgb)
    logo_file = Path("brand_logo.png")
    if logo_file.exists():
        try:
            logo = Image.open(logo_file).convert("RGBA")
            max_dim = int(min(w, h) * 0.35)
            logo.thumbnail((max_dim, max_dim), Image.Resampling.LANCZOS)
            canvas.paste(logo, ((w - logo.width) // 2, (h - logo.height) // 2), logo)
        except Exception:
            pass
    out_path = OUTPUT_DIR / "post_card.jpg"
    canvas.save(out_path, format="JPEG", quality=92, subsampling=0)
    return out_path


def _try_primary_ai_provider(config: dict, prompt: str, mode: str):
    """Tier (a): Primary configured Image AI provider (Google Imagen/Gemini, OpenAI, Fal.ai, or Free Pollinations)."""
    posts = config.get("posts", {})
    image_ai = posts.get("imageAi") or {}
    provider_key = (image_ai.get("providerKey") or "").lower()
    model = (image_ai.get("model") or "").strip()
    model_lower = model.lower()
    plan_mode = (image_ai.get("planMode") or "").lower()
    free_endpoint = (image_ai.get("freeImageEndpoint") or os.getenv("FREE_IMAGE_ENDPOINT", "")).strip().rstrip("/")

    if provider_key == "rss_source_image" or model_lower == "rss_source_image":
        return None, "skipped (RSS-priority mode)"

    if plan_mode == "free" or "pollinations" in model_lower:
        if not free_endpoint:
            return None, "freeImageEndpoint not configured"
        w, h = (1080, 1920) if mode == "reel" else (1080, 1350)
        seed = random.randint(1, 999999)
        url = f"{free_endpoint}/{urllib.parse.quote(prompt[:900])}?width={w}&height={h}&model=flux&nologo=true&seed={seed}"
        r = requests.get(url, timeout=90)
        r.raise_for_status()
        if len(r.content) < 1024:
            raise RuntimeError("Free image provider returned empty payload")
        return r.content, f"Pollinations ({w}x{h})"

    secret_env = image_ai.get("secretEnv") or ""
    api_key = (os.getenv(secret_env, "") if secret_env else "").strip()
    if not api_key:
        for fallback_env in ("GEMINI_API_KEY", "OPENAI_API_KEY", "FAL_KEY", "FAL_API_KEY"):
            val = os.getenv(fallback_env, "").strip()
            if val and image_ai:
                api_key = val
                break
    if not image_ai or not api_key:
        return None, "no paid Image AI key configured"

    name_lower = (image_ai.get("name") or "").lower()
    endpoint = (image_ai.get("endpoint") or "").strip().rstrip("/")
    is_imagen = "imagen" in model_lower
    is_google = is_google_api_key(api_key) or "gemini" in name_lower or "google" in name_lower or "generativelanguage.googleapis.com" in endpoint or "aiplatform.googleapis.com" in endpoint or is_imagen
    is_fal = "fal" in name_lower or "fal.run" in endpoint or "fal.ai" in endpoint or "FAL" in secret_env.upper()
    is_openai = (not is_google) and (api_key.startswith("sk-") or "openai" in name_lower or "dall-e" in model_lower or "gpt-image" in model_lower)

    if is_google and is_imagen:
        base = endpoint or GEMINI_PUBLIC_BASE
        target_model = model or "imagen-3.0-generate-002"
        r = google_post_with_fallback(
            base,
            f"/models/{target_model}:predict",
            api_key,
            {"instances": [{"prompt": prompt}], "parameters": {"sampleCount": 1, "aspectRatio": "9:16" if mode == "reel" else "3:4"}},
            timeout=60,
        )
        r.raise_for_status()
        b64 = r.json()["predictions"][0]["bytesBase64Encoded"]
        return base64.b64decode(b64), f"Google {target_model}"

    if is_google:
        base = endpoint or GEMINI_PUBLIC_BASE
        target_model = model or "gemini-2.5-flash-image"
        r = google_post_with_fallback(
            base,
            f"/models/{target_model}:generateContent",
            api_key,
            {"contents": [{"parts": [{"text": prompt}]}], "generationConfig": {"responseModalities": ["TEXT", "IMAGE"]}},
            timeout=60,
        )
        r.raise_for_status()
        parts = r.json().get("candidates", [{}])[0].get("content", {}).get("parts", [])
        for part in parts:
            inline = part.get("inlineData") or part.get("inline_data")
            if inline and inline.get("data"):
                return base64.b64decode(inline["data"]), f"Google {target_model}"
        raise RuntimeError(f"Gemini image model '{target_model}' returned no inlineData image.")

    if is_openai:
        base = endpoint or "https://api.openai.com/v1"
        target_model = model or "gpt-image-1"
        payload = (
            {"model": target_model, "prompt": prompt, "size": "1024x1536"}
            if target_model.startswith("gpt-image")
            else {"model": target_model, "prompt": prompt, "size": "1024x1792" if mode == "reel" else "1024x1024", "response_format": "b64_json"}
        )
        r = requests.post(f"{base}/images/generations", headers={"Authorization": f"Bearer {api_key}"}, json=payload, timeout=60)
        r.raise_for_status()
        item = r.json()["data"][0]
        if item.get("b64_json"):
            return base64.b64decode(item["b64_json"]), f"OpenAI {target_model}"
        img_res = requests.get(item["url"], timeout=60)
        img_res.raise_for_status()
        return img_res.content, f"OpenAI {target_model}"

    if is_fal:
        fal_model = model or "fal-ai/flux/schnell"
        url = f"https://fal.run/{fal_model}" if (not endpoint or endpoint == "https://fal.run") else endpoint
        r = requests.post(url, headers={"Authorization": f"Key {api_key}"}, json={"prompt": prompt, "image_size": "portrait_16_9" if mode == "reel" else "portrait_4_3"}, timeout=60)
        r.raise_for_status()
        data = r.json()
        img_url = (data.get("images") or [{}])[0].get("url") or (data.get("image") or {}).get("url")
        if not img_url:
            raise RuntimeError("Fal.ai returned no image URL.")
        img_res = requests.get(img_url, timeout=60)
        img_res.raise_for_status()
        return img_res.content, f"Fal {fal_model}"

    return None, f"unsupported provider ({image_ai.get('name', 'Unknown')})"


def _try_rss_article_image(post_data: dict):
    """Tier (b): Fetch RSS article image (media:content / enclosure / og:image)."""
    src_img = (post_data.get("sourceImageUrl") or "").strip()
    if not src_img:
        return None, "no sourceImageUrl in post payload"
    r = requests.get(src_img, headers={"User-Agent": "AutoPostStudioBot/1.0"}, timeout=30)
    r.raise_for_status()
    if len(r.content) < 1024:
        raise RuntimeError(f"RSS image too small ({len(r.content)} bytes)")
    return r.content, redact_secrets(src_img)


def generate_ai_image(config: dict, post_data: dict, mode: str = "post") -> Path:
    posts = config.get("posts", {})
    reels = config.get("reels", {})
    brand = config.get("brandKit", {})
    reels_enabled = bool(reels.get("enabled", False))
    if mode == "reel" and not reels_enabled:
        print("[MediaGuard] Reels disabled in config — skipping 9:16 reel media generation and using 4:5 post format.")
        mode = "post"

    image_ai = posts.get("imageAi") or {}
    provider_key = (image_ai.get("providerKey") or "").lower()
    model_lower = (image_ai.get("model") or "").strip().lower()
    plan_mode = (image_ai.get("planMode") or "").lower()
    use_rss_first = (provider_key == "rss_source_image" or model_lower == "rss_source_image" or plan_mode == "free")

    style_guide = reels.get("visualPrompt", "") if mode == "reel" else posts.get("visualPrompt", "")
    headline_txt = (post_data.get("headline") or config.get("page", {}).get("name", "Social Post")).strip()
    combined_ctx = f"{headline_txt} {config.get('page', {}).get('name', '')} {config.get('page', {}).get('niche', '')} {' '.join(get_source_urls(config))}".lower()
    if re.search(r"(cricket|ipl|t20|odi|wicket|innings|batsman|batter|bowler|bcci|icc|slc|lpl|ashes|cricinfo|cricbuzz|espncricinfo|test match)", combined_ctx):
        prompt = f"{headline_txt}. Editorial cricket match broadcast photography, stadium floodlights, players in action on the green pitch, dynamic telephoto sports lens, vivid natural colors, no portraits, no text, no watermarks"
    elif re.search(r"(football|soccer|nba|basketball|tennis|rugby|f1|formula 1|olympics|world cup|championship|tournament|league|stadium|match|sports)", combined_ctx):
        prompt = f"{headline_txt}. Editorial live sports broadcast photography, stadium floodlights, athletes in action, dynamic telephoto lens, crisp natural lighting, no portraits, no text, no watermarks"
    else:
        prompt_parts = [
            post_data.get("visualCue") or headline_txt,
            f"Style: {style_guide}" if style_guide else "",
            f"Brand/Character: {brand.get('characterNotes', '')}" if brand.get("characterNotes") else "",
            "Composition: 9:16 vertical frame" if mode == "reel" else "Composition: 4:5 vertical portrait social media post, crisp high quality, no text, no watermarks",
        ]
        prompt = ". ".join([p for p in prompt_parts if p])

    card_path = None
    tier_order = ("rss", "primary_ai") if use_rss_first else ("primary_ai", "rss")

    for tier in tier_order:
        if card_path is not None:
            break
        if tier == "primary_ai":
            try:
                img_bytes, detail = _try_primary_ai_provider(config, prompt, mode)
                if img_bytes:
                    if plan_mode == "free" or "pollinations" in model_lower:
                        card_path = render_infographic_card(img_bytes, config, headline_txt, mode, post_data.get("hook", ""))
                    else:
                        card_path = save_fitted_image(img_bytes, config, mode)
                    post_data["visualTier"] = "tier_a_ai"
                    print(f"[MediaFallback] Tier (a) Primary AI provider succeeded ({redact_secrets(detail)})")
                else:
                    print(f"[MediaFallback] Tier (a) Primary AI skipped ({redact_secrets(detail)})")
            except Exception as exc:
                print(f"[MediaFallback] Tier (a) Primary AI failed ({redact_secrets(exc)}); advancing fallback chain...")
        elif tier == "rss":
            try:
                img_bytes, detail = _try_rss_article_image(post_data)
                if img_bytes:
                    card_path = render_infographic_card(img_bytes, config, headline_txt, mode, post_data.get("hook", ""))
                    post_data["visualTier"] = "tier_b_rss"
                    print(f"[MediaFallback] Tier (b) RSS article image succeeded ({detail})")
                else:
                    print(f"[MediaFallback] Tier (b) RSS article image skipped ({detail})")
            except Exception as exc:
                print(f"[MediaFallback] Tier (b) RSS article image failed ({redact_secrets(exc)}); advancing fallback chain...")

    if card_path is None:
        try:
            card_path = build_brand_card(config, headline_txt, mode)
            post_data["visualTier"] = "tier_c_branded_card"
            print("[MediaFallback] Tier (c) Branded Pillow infographic card succeeded.")
        except Exception as exc:
            print(f"[MediaFallback] Tier (c) Branded Pillow card failed ({redact_secrets(exc)}); using Tier (d) clean local fallback.")
            card_path = build_clean_local_fallback_asset(config, mode)
            post_data["visualTier"] = "tier_d_local_fallback"
            print("[MediaFallback] Tier (d) Clean local fallback asset used.")

    card_path = validate_media_aspect_and_resolution(card_path, mode)
    if mode == "reel" and reels_enabled:
        render_free_reel_video(card_path, post_data, config)
    return card_path


def resolve_facebook_page_token(page_id: str, raw_token: str) -> str:
    """Ensure we authenticate to /{page_id}/photos and /{page_id}/feed with a Page Access Token.
    If a User Access Token with pages_manage_posts/pages_show_list was provided, exchange it
    for the target Page's Access Token via Graph API so Meta never rejects with deprecated publish_actions."""
    try:
        me_res = requests.get(
            "https://graph.facebook.com/v21.0/me",
            params={"fields": "id,name", "access_token": raw_token},
            timeout=20,
        )
        if me_res.ok:
            me_data = me_res.json()
            if str(me_data.get("id", "")).strip() == page_id:
                return raw_token
    except Exception:
        pass

    try:
        pg_res = requests.get(
            f"https://graph.facebook.com/v21.0/{page_id}",
            params={"fields": "access_token,name", "access_token": raw_token},
            timeout=20,
        )
        if pg_res.ok:
            pg_data = pg_res.json()
            if pg_data.get("access_token"):
                print(f"[Facebook] Resolved Page Access Token for page_id={page_id}.")
                return str(pg_data["access_token"]).strip()
    except Exception:
        pass

    try:
        acc_res = requests.get(
            "https://graph.facebook.com/v21.0/me/accounts",
            params={"fields": "id,name,access_token", "limit": 100, "access_token": raw_token},
            timeout=20,
        )
        if acc_res.ok:
            for item in acc_res.json().get("data", []):
                if str(item.get("id", "")).strip() == page_id and item.get("access_token"):
                    print(f"[Facebook] Resolved Page Access Token via /me/accounts for page_id={page_id}.")
                    return str(item["access_token"]).strip()
    except Exception:
        pass

    return raw_token


def publish_facebook(image_path: Path, caption: str, first_comment: str = ""):
    page_id = os.getenv("FB_PAGE_ID", "").strip()
    raw_token = (os.getenv("FB_PAGE_ACCESS_TOKEN", "") or os.getenv("META_ACCESS_TOKEN", "")).strip()
    if not page_id or not raw_token:
        print("[Facebook] Skipped (FB_PAGE_ID or FB_PAGE_ACCESS_TOKEN / META_ACCESS_TOKEN not set).")
        return
    if page_id.lower() == "me":
        raise RuntimeError("Facebook publish error: FB_PAGE_ID must be a numeric Page ID, not 'me'.")

    page_token = resolve_facebook_page_token(page_id, raw_token)
    has_image = bool(image_path and Path(image_path).exists())

    if has_image:
        url = f"https://graph.facebook.com/v21.0/{page_id}/photos"
        img_bytes = Path(image_path).read_bytes()
        r = request_with_backoff(
            "POST",
            url,
            "facebook",
            data={"caption": caption, "published": "true", "access_token": page_token},
            files={"source": (Path(image_path).name, img_bytes, "image/jpeg")},
            timeout=60,
        )
    else:
        url = f"https://graph.facebook.com/v21.0/{page_id}/feed"
        r = request_with_backoff(
            "POST",
            url,
            "facebook",
            data={"message": caption, "access_token": page_token},
            timeout=60,
        )

    data = r.json()
    if "error" in data:
        err = data["error"]
        err_msg = redact_secrets(str(err))
        if err.get("code") == 200 or "publish_actions" in str(err.get("message", "")):
            raise RuntimeError(
                f"Facebook publish error (Page Access Token required for page_id={page_id} with "
                f"pages_manage_posts & pages_read_engagement — User tokens trigger Meta's deprecated "
                f"publish_actions error; re-sync your Page Access Token in AutoPost Studio): {err_msg}"
            )
        raise RuntimeError(f"Facebook publish error: {err_msg}")
    post_id = data.get("post_id") or data.get("id")
    print(f"[Facebook] Published post_id={post_id} via {'/photos' if has_image else '/feed'}")

    if first_comment and post_id:
        cr = request_with_backoff(
            "POST",
            f"https://graph.facebook.com/v21.0/{post_id}/comments",
            "facebook",
            max_retries=2,
            data={"message": first_comment, "access_token": page_token},
            timeout=30,
        )
        print(f"[Facebook] First comment response: {cr.status_code}")
    return True


def publish_instagram(image_url: str, caption: str):
    ig_id = os.getenv("IG_USER_ID", "").strip()
    token = os.getenv("META_ACCESS_TOKEN", "").strip()
    if not ig_id or not token or not image_url:
        print("[Instagram] Skipped (IG_USER_ID, META_ACCESS_TOKEN, or public image URL missing).")
        return False

    create = request_with_backoff(
        "POST",
        f"https://graph.facebook.com/v21.0/{ig_id}/media",
        "instagram",
        data={"image_url": image_url, "caption": caption, "access_token": token},
        timeout=60,
    ).json()
    if "error" in create:
        raise RuntimeError(f"Instagram container error: {redact_secrets(create['error'])}")

    pub = request_with_backoff(
        "POST",
        f"https://graph.facebook.com/v21.0/{ig_id}/media_publish",
        "instagram",
        data={"creation_id": create["id"], "access_token": token},
        timeout=60,
    ).json()
    if "error" in pub:
        raise RuntimeError(f"Instagram publish error: {redact_secrets(pub['error'])}")
    print(f"[Instagram] Published media_id={pub.get('id')}")
    return True


def publish_telegram(image_path: Path, caption: str):
    bot_token = os.getenv("TG_BOT_TOKEN", "").strip()
    chat_id = (os.getenv("TG_CHANNEL_ID", "") or os.getenv("TG_CHAT_ID", "")).strip()
    if not bot_token or not chat_id:
        print("[Telegram] Skipped (TG_BOT_TOKEN or TG_CHANNEL_ID/TG_CHAT_ID not set).")
        return False

    has_image = bool(image_path and Path(image_path).exists())
    if has_image:
        img_bytes = Path(image_path).read_bytes()
        r = request_with_backoff(
            "POST",
            f"https://api.telegram.org/bot{bot_token}/sendPhoto",
            "telegram",
            data={"chat_id": chat_id, "caption": caption[:1024]},
            files={"photo": (Path(image_path).name, img_bytes, "image/jpeg")},
            timeout=60,
        )
    else:
        r = request_with_backoff(
            "POST",
            f"https://api.telegram.org/bot{bot_token}/sendMessage",
            "telegram",
            data={"chat_id": chat_id, "text": caption[:4096]},
            timeout=60,
        )
    data = r.json()
    if not data.get("ok"):
        raise RuntimeError(f"Telegram publish error: {redact_secrets(data)}")
    print(f"[Telegram] Published message_id={data.get('result', {}).get('message_id')}")
    return True


def publish_youtube_shorts(video_path: Path, post_data: dict, config: dict, yt_meta: dict = None):
    client_id = os.getenv("YT_CLIENT_ID", "").strip()
    client_secret = os.getenv("YT_CLIENT_SECRET", "").strip()
    refresh_token = os.getenv("YT_REFRESH_TOKEN", "").strip()
    if not (client_id and client_secret and refresh_token):
        print("[YouTube Shorts] Skipped (YT_CLIENT_ID, YT_CLIENT_SECRET, or YT_REFRESH_TOKEN not set).")
        return False
    if not video_path or not video_path.exists():
        print("[YouTube Shorts] Skipped (reel_video.mp4 not found).")
        return False

    tok_res = requests.post(
        "https://oauth2.googleapis.com/token",
        data={
            "client_id": client_id,
            "client_secret": client_secret,
            "refresh_token": refresh_token,
            "grant_type": "refresh_token",
        },
        timeout=30,
    )
    tok_res.raise_for_status()
    access_token = tok_res.json().get("access_token", "").strip()
    if not access_token:
        raise RuntimeError("YouTube OAuth token refresh returned no access_token.")

    yt_meta = yt_meta or {}
    raw_title = (yt_meta.get("title") or post_data.get("headline") or config.get("page", {}).get("name") or "Latest Update").strip()
    if yt_meta.get("appendShortsTag", True) and "#shorts" not in raw_title.lower():
        yt_title = f"{raw_title[:91].rstrip()} #Shorts"
    else:
        yt_title = raw_title[:100]
    yt_desc = (yt_meta.get("description") or post_data.get("caption") or yt_title).strip()
    if yt_meta.get("appendShortsTag", True) and "#shorts" not in yt_desc.lower():
        yt_desc = f"{yt_desc}\n\n#Shorts"
    yt_tags = [str(t).strip() for t in (yt_meta.get("tags") or []) if str(t).strip()][:15]

    niche_low = f"{config.get('page', {}).get('niche', '')} {config.get('page', {}).get('name', '')}".lower()
    category_id = "17" if any(k in niche_low for k in ("sport", "cricket", "football", "nba", "f1")) else ("25" if "news" in niche_low else "22")
    privacy = os.getenv("YT_PRIVACY_STATUS", "public").strip() or "public"
    video_bytes = video_path.read_bytes()
    snippet_obj = {
        "title": yt_title,
        "description": yt_desc[:4900],
        "categoryId": category_id,
    }
    if yt_tags:
        snippet_obj["tags"] = yt_tags

    init_res = request_with_backoff(
        "POST",
        "https://www.googleapis.com/upload/youtube/v3/videos?uploadType=resumable&part=snippet,status",
        "youtube",
        headers={
            "Authorization": f"Bearer {access_token}",
            "Content-Type": "application/json; charset=UTF-8",
            "X-Upload-Content-Length": str(len(video_bytes)),
            "X-Upload-Content-Type": "video/mp4",
        },
        json={
            "snippet": snippet_obj,
            "status": {
                "privacyStatus": privacy,
                "selfDeclaredMadeForKids": False,
            },
        },
        timeout=60,
    )
    init_res.raise_for_status()
    upload_url = init_res.headers.get("Location")
    if not upload_url:
        raise RuntimeError("YouTube Data API did not return a resumable upload Location header.")

    up_res = request_with_backoff(
        "PUT",
        upload_url,
        "youtube",
        headers={
            "Authorization": f"Bearer {access_token}",
            "Content-Type": "video/mp4",
            "Content-Length": str(len(video_bytes)),
        },
        data=video_bytes,
        timeout=300,
    )
    up_res.raise_for_status()
    vid_id = up_res.json().get("id", "")
    print(f"[YouTube Shorts] Published video_id={vid_id} -> https://youtube.com/shorts/{vid_id}")
    return True


def _split_body_and_hashtags(text: str):
    raw = (text or "").strip()
    tags = []
    for tok in re.findall(r"#[A-Za-z0-9_]+", raw):
        if tok.lower() not in [t.lower() for t in tags]:
            tags.append(tok)
    body = re.sub(r"(?:^|\s)#[A-Za-z0-9_]+", "", raw)
    body = re.sub(r"\n{3,}", "\n\n", body).strip()
    return body, tags


def _extract_source_url(post_data: dict) -> str:
    src = str(post_data.get("sourceUrl") or "").strip()
    if src:
        return src
    fc = str(post_data.get("firstComment") or "")
    m = re.search(r"https?://\S+", fc)
    return m.group(0).rstrip(".,)") if m else ""


def morph_post_for_platform(post_data: dict, config: dict, platform: str) -> dict:
    """Smart Format Morphing: adapt one source post into platform-specific caption, hashtags, links, and Shorts metadata."""
    fm = config.get("formatMorphing") or {}
    reels_enabled = bool(config.get("reels", {}).get("enabled", False))
    base_caption = (post_data.get("caption") or "").strip()
    base_comment = (post_data.get("firstComment") or "").strip()
    headline = (post_data.get("headline") or config.get("page", {}).get("name") or "Update").strip()
    hook = (post_data.get("hook") or "").strip()
    source_url = _extract_source_url(post_data)

    if platform == "youtube":
        if not reels_enabled:
            return {"skip": True, "reason": "Reels/Shorts disabled in config — 9:16 rendering & YouTube upload skipped"}
        yt_cfg = fm.get("youtube") or {}
        append_shorts = bool(yt_cfg.get("appendShortsTag", True))
        title_max = int(yt_cfg.get("titleMaxChars") or 92)
        _, cap_tags = _split_body_and_hashtags(base_caption)
        extra_raw = str(yt_cfg.get("extraTags") or "")
        extra_tags = [t.strip().lstrip("#") for t in re.split(r"[,\n]+", extra_raw) if t.strip()]
        merged_tags = []
        for t in [x.lstrip("#") for x in cap_tags] + extra_tags:
            if t and t.lower() not in [m.lower() for m in merged_tags]:
                merged_tags.append(t)
        return {
            "skip": False,
            "title": headline[:title_max].rstrip(),
            "description": base_caption,
            "tags": merged_tags[:15],
            "appendShortsTag": append_shorts,
        }

    if fm.get("enabled") is False:
        return {"skip": False, "caption": base_caption, "firstComment": base_comment}

    body, tags = _split_body_and_hashtags(base_caption)
    if platform == "facebook":
        fb_cfg = fm.get("facebook") or {}
        link_policy = fb_cfg.get("linkPolicy") or config.get("posts", {}).get("linkRule") or "first_comment"
        max_tags = max(0, int(fb_cfg.get("maxHashtags", 5)))
        max_chars = max(200, int(fb_cfg.get("maxChars", 1200)))
        clean_body = re.sub(r"https?://\S+", "", body).strip() if link_policy in ("first_comment", "none") else body
        chosen_tags = " ".join(tags[:max_tags])
        parts = [clean_body]
        if link_policy == "inline" and source_url and source_url not in clean_body:
            parts.append(f"Read more: {source_url}")
        if chosen_tags:
            parts.append(chosen_tags)
        fb_caption = "\n\n".join([p for p in parts if p]).strip()[:max_chars]
        fb_comment = ""
        if link_policy == "first_comment":
            fb_comment = base_comment or (f"Read more: {source_url}" if source_url else "")
        return {"skip": False, "caption": fb_caption, "firstComment": fb_comment}

    if platform == "telegram":
        tg_cfg = fm.get("telegram") or {}
        style = tg_cfg.get("style", "punchy_summary")
        include_link = bool(tg_cfg.get("includeLink", True))
        max_tags = max(0, int(tg_cfg.get("maxHashtags", 3)))
        max_chars = max(160, min(1000, int(tg_cfg.get("maxChars", 650))))
        clean_body = re.sub(r"https?://\S+", "", body).strip()
        chosen_tags = " ".join(tags[:max_tags])
        if style == "headline_link":
            tg_parts = [headline]
            if hook and hook.lower() != headline.lower():
                tg_parts.append(hook)
        elif style == "full_caption":
            tg_parts = [clean_body]
        else:
            # punchy_summary: headline + concise first 1-2 sentences
            sentences = [s.strip() for s in re.split(r"(?<=[.!?])\s+", clean_body.replace("\n", " ")) if s.strip()]
            short_body = " ".join(sentences[:2])[:max_chars].strip()
            if short_body.lower().startswith(headline.lower()[:40]):
                tg_parts = [short_body]
            else:
                tg_parts = [headline, short_body] if short_body else [headline]
        if include_link and source_url:
            tg_parts.append(f"🔗 {source_url}")
        if chosen_tags:
            tg_parts.append(chosen_tags)
        tg_caption = "\n\n".join([p for p in tg_parts if p]).strip()[:1020]
        return {"skip": False, "caption": tg_caption, "firstComment": ""}

    return {"skip": False, "caption": base_caption, "firstComment": base_comment}


def evaluate_risk_triggers(config: dict, post_data: dict) -> list:
    triggers = (config.get("approvalMode") or {}).get("riskTriggers") or {}
    reasons = []
    if triggers.get("factLockWarning", True):
        if post_data.get("factCheckStatus") not in (None, "", "verified"):
            reasons.append(f"Fact-Lock status={post_data.get('factCheckStatus')}")
        elif post_data.get("spellingFixes"):
            reasons.append(f"Fact-Lock auto-corrected {len(post_data.get('spellingFixes'))} name(s)")
    if triggers.get("fallbackVisual", True):
        vtier = str(post_data.get("visualTier") or "")
        if vtier in ("tier_c_branded_card", "tier_d_local_fallback"):
            reasons.append(f"Visual fallback used ({vtier})")
    if triggers.get("breakingKeywords", True):
        blob = f"{post_data.get('headline', '')} {post_data.get('caption', '')}".lower()
        hit = re.search(r"\b(breaking|died|death|arrested|lawsuit|scam|hacked|banned|suspended|crash|leaked|rumor|alleged)\b", blob)
        if hit:
            reasons.append(f"Sensitive/breaking keyword: '{hit.group(1)}'")
    return reasons


def resolve_telegram_approval_creds():
    """Resolve Telegram approval bot token & chat ID with source env var names (never prints values)."""
    bot_token, bot_src = "", ""
    for env_name in ("TG_APPROVAL_BOT_TOKEN", "TG_BOT_TOKEN"):
        val = (os.getenv(env_name, "") or "").strip()
        if val:
            bot_token, bot_src = val, env_name
            break
    chat_id, chat_src = "", ""
    for env_name in ("TG_APPROVAL_CHAT_ID", "ALERT_TELEGRAM_CHAT_ID", "TG_CHAT_ID", "TG_CHANNEL_ID"):
        val = (os.getenv(env_name, "") or "").strip()
        if val:
            chat_id, chat_src = val, env_name
            break
    return bot_token, bot_src, chat_id, chat_src


def send_telegram_approval_test_ping(config: dict) -> bool:
    """Send a safe diagnostic test ping to confirm Telegram bot delivery without generating/publishing a post."""
    bot_token, bot_src, chat_id, chat_src = resolve_telegram_approval_creds()
    page_name = config.get("page", {}).get("name", "AutoPost Studio")
    ap_mode = str((config.get("approvalMode") or {}).get("mode") or "auto").strip().lower()
    print(f"[TelegramTest] Page={page_name} | approvalMode={ap_mode} | engine=v{ENGINE_VERSION}")
    print(f"[TelegramTest] Resolved token source: {bot_src or 'MISSING'} | Resolved chat source: {chat_src or 'MISSING'}")
    if not bot_token or not chat_id:
        print("[TelegramTest] FAILED: Missing bot token or chat ID in GitHub Actions Secrets (TG_APPROVAL_BOT_TOKEN/TG_BOT_TOKEN + TG_APPROVAL_CHAT_ID/TG_CHAT_ID).")
        return False
    base_url = f"https://api.telegram.org/bot{bot_token}"
    ping_text = redact_secrets(
        f"✅ AutoPost Studio Telegram Test Ping\n"
        f"Page: {page_name}\n"
        f"Engine: v{ENGINE_VERSION} | Approval Mode: {ap_mode}\n"
        f"Token Source: {bot_src} | Chat Source: {chat_src}"
    )
    try:
        r = requests.post(f"{base_url}/sendMessage", data={"chat_id": chat_id, "text": ping_text}, timeout=20)
        resp = r.json()
        if not resp.get("ok"):
            print(f"[TelegramTest] FAILED: Telegram API rejected sendMessage ({redact_secrets(resp)})")
            return False
        msg_id = resp.get("result", {}).get("message_id")
        print(f"[TelegramTest] OK: Delivered test ping message_id={msg_id} via {bot_src} -> {chat_src}.")
        return True
    except Exception as exc:
        print(f"[TelegramTest] FAILED: Request error ({redact_secrets(exc)})")
        return False


def request_telegram_approval(config: dict, post_data: dict, card_path: Path, morphed_map: dict, target_platforms: list):
    """Human-in-the-loop Telegram Approval Gate. Secrets come strictly from GitHub Secrets env vars."""
    ap_cfg = config.get("approvalMode") or {}
    mode = str(ap_cfg.get("mode") or "auto").strip().lower()
    if mode == "auto" or not target_platforms:
        return True, "auto"

    risk_reasons = evaluate_risk_triggers(config, post_data)
    if mode == "risky_only" and not risk_reasons:
        print("[ApprovalGate] Mode=risky_only — zero risk triggers detected. Proceeding automatically.")
        return True, "low_risk_auto"

    bot_token, bot_src, chat_id, chat_src = resolve_telegram_approval_creds()
    print(f"[ApprovalGate] mode={mode} | token_source={bot_src or 'MISSING'} | chat_source={chat_src or 'MISSING'}")
    if not bot_token or not chat_id:
        print(f"[ApprovalGate] Approval required (mode={mode}) but TG_APPROVAL_BOT_TOKEN/TG_BOT_TOKEN or TG_APPROVAL_CHAT_ID/TG_CHAT_ID is not set in Secrets. Skipping publish safely.")
        return False, "missing_telegram_secrets"

    timeout_min = max(1, min(45, int(ap_cfg.get("timeoutMinutes") or 15)))
    run_id = hashlib.sha256(f"{time.time()}-{post_data.get('headline', '')}".encode("utf-8")).hexdigest()[:6]
    base_url = f"https://api.telegram.org/bot{bot_token}"

    # Clear old update offset so stale commands are ignored
    last_offset = None
    try:
        upd = requests.get(f"{base_url}/getUpdates", params={"offset": -1, "timeout": 1}, timeout=10).json()
        results = upd.get("result") or []
        if results:
            last_offset = results[-1]["update_id"] + 1
    except Exception:
        pass

    page_name = config.get("page", {}).get("name", "AutoPost")
    plat_label = ", ".join(target_platforms)
    vtier = post_data.get("visualTier") or "standard"
    fc_status = post_data.get("factCheckStatus") or "verified"
    first_plat = target_platforms[0]
    sample_cap = (morphed_map.get(first_plat, {}).get("caption") or post_data.get("caption") or "").strip()
    reason_line = f"Triggers: {', '.join(risk_reasons)}" if risk_reasons else f"Mode: {mode}"
    header_lines = [
        f"📲 APPROVAL NEEDED — {page_name} [#{run_id}]",
        f"Targets: {plat_label} | Visual: {vtier} | Fact-Lock: {fc_status}",
        reason_line,
        f"Headline: {(post_data.get('headline') or '')[:140]}",
        "",
        sample_cap[:520],
        "",
        f"Tap a button below or reply APPROVE / REJECT within {timeout_min}m.",
    ]
    preview_text = redact_secrets("\n".join(header_lines))[:1020]
    reply_markup = json.dumps({
        "inline_keyboard": [[
            {"text": "✅ Approve & Publish", "callback_data": f"approve:{run_id}"},
            {"text": "❌ Reject / Skip", "callback_data": f"reject:{run_id}"},
        ]]
    })

    try:
        if card_path and Path(card_path).exists():
            img_bytes = Path(card_path).read_bytes()
            r = requests.post(
                f"{base_url}/sendPhoto",
                data={"chat_id": chat_id, "caption": preview_text, "reply_markup": reply_markup},
                files={"photo": (Path(card_path).name, img_bytes, "image/jpeg")},
                timeout=45,
            )
        else:
            r = requests.post(
                f"{base_url}/sendMessage",
                data={"chat_id": chat_id, "text": preview_text, "reply_markup": reply_markup},
                timeout=30,
            )
        resp = r.json()
        if not resp.get("ok"):
            print(f"[ApprovalGate] Failed to send Telegram approval card ({redact_secrets(resp)}). Skipping publish safely.")
            return False, "send_failed"
        print(f"[ApprovalGate] Sent preview card [#{run_id}] to Telegram. Waiting up to {timeout_min}m for Approve/Reject...")
    except Exception as exc:
        print(f"[ApprovalGate] Telegram approval send error ({redact_secrets(exc)}). Skipping publish safely.")
        return False, "send_error"

    deadline = time.time() + (timeout_min * 60)
    while time.time() < deadline:
        try:
            params = {"timeout": 10}
            if last_offset is not None:
                params["offset"] = last_offset
            res = requests.get(f"{base_url}/getUpdates", params=params, timeout=20).json()
            for item in res.get("result") or []:
                last_offset = item["update_id"] + 1
                cb = item.get("callback_query")
                if cb:
                    cb_data = str(cb.get("data") or "")
                    cb_chat = str(cb.get("message", {}).get("chat", {}).get("id", ""))
                    if cb_data == f"approve:{run_id}" and (not chat_id.lstrip("-").isdigit() or cb_chat == chat_id):
                        requests.post(f"{base_url}/answerCallbackQuery", data={"callback_query_id": cb["id"], "text": "Approved! Publishing now..."}, timeout=10)
                        requests.post(f"{base_url}/sendMessage", data={"chat_id": chat_id, "text": f"✅ Approved [#{run_id}] — publishing to {plat_label}..."}, timeout=10)
                        print(f"[ApprovalGate] Approved via Telegram button [#{run_id}].")
                        return True, "approved"
                    if cb_data == f"reject:{run_id}" and (not chat_id.lstrip("-").isdigit() or cb_chat == chat_id):
                        requests.post(f"{base_url}/answerCallbackQuery", data={"callback_query_id": cb["id"], "text": "Rejected. Skipping publish."}, timeout=10)
                        requests.post(f"{base_url}/sendMessage", data={"chat_id": chat_id, "text": f"❌ Rejected [#{run_id}] — publish skipped."}, timeout=10)
                        print(f"[ApprovalGate] Rejected via Telegram button [#{run_id}].")
                        return False, "rejected"
                msg = item.get("message") or item.get("channel_post")
                if msg:
                    msg_chat = str(msg.get("chat", {}).get("id", ""))
                    txt = str(msg.get("text") or "").strip().lower()
                    if not chat_id.lstrip("-").isdigit() or msg_chat == chat_id:
                        if txt in ("approve", "yes", "ok", "publish", f"approve {run_id}"):
                            requests.post(f"{base_url}/sendMessage", data={"chat_id": chat_id, "text": f"✅ Approved [#{run_id}] — publishing to {plat_label}..."}, timeout=10)
                            print(f"[ApprovalGate] Approved via Telegram reply [#{run_id}].")
                            return True, "approved"
                        if txt in ("reject", "no", "skip", "cancel", f"reject {run_id}"):
                            requests.post(f"{base_url}/sendMessage", data={"chat_id": chat_id, "text": f"❌ Rejected [#{run_id}] — publish skipped."}, timeout=10)
                            print(f"[ApprovalGate] Rejected via Telegram reply [#{run_id}].")
                            return False, "rejected"
        except Exception as exc:
            print(f"[ApprovalGate] Poll warning ({redact_secrets(exc)}); retrying...")
        time.sleep(5)

    try:
        requests.post(f"{base_url}/sendMessage", data={"chat_id": chat_id, "text": f"⏱ Approval timed out after {timeout_min}m [#{run_id}]. Publish skipped cleanly."}, timeout=10)
    except Exception:
        pass
    print(f"[ApprovalGate] Timed out after {timeout_min}m without approval [#{run_id}]. Skipping publish cleanly.")
    return False, "timeout"


def pop_approved_queue_item():
    q = load_json(QUEUE_FILE, {"items": []})
    items = q.get("items", [])
    for idx, item in enumerate(items):
        if item.get("status") == "approved":
            chosen = items.pop(idx)
            q["items"] = items
            save_json(QUEUE_FILE, q)
            return chosen
    return None


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--config", default="autopost.config.json")
    parser.add_argument("--mode", default="post", choices=["post", "reel"])
    parser.add_argument("--generate-only", action="store_true")
    parser.add_argument("--publish", action="store_true")
    parser.add_argument("--test-telegram", action="store_true")
    parser.add_argument("--image-url", default="")
    args = parser.parse_args()

    config = load_json(Path(args.config), {})
    if args.test_telegram:
        ok = send_telegram_approval_test_ping(config)
        if not ok:
            raise SystemExit(1)
        return

    page_cfg = config.get("page", {})
    if (not page_cfg.get("active", True)) or bool(page_cfg.get("emergencyPause", False)):
        print("[KillSwitch] Page is paused (Emergency Pause / Kill Switch active in AutoPost Studio). Exiting.")
        return

    draft_file = OUTPUT_DIR / "current_post.json"

    reels_enabled = bool(config.get("reels", {}).get("enabled", False))

    if args.generate_only or (not args.generate_only and not args.publish):
        effective_mode = args.mode
        auto_mode = config.get("brandKit", {}).get("automationMode", "full_auto")
        queued = None
        if auto_mode == "approval_queue":
            queued = pop_approved_queue_item()
            if not queued:
                print("[Queue] No approved items in queue.json. Skipping run.")
                return
            if reels_enabled and (queued.get("type") == "reel" or queued.get("platform") == "youtube" or queued.get("aspectRatio") == "9:16"):
                effective_mode = "reel"
            post_data = {
                "headline": queued.get("headline", ""),
                "hook": queued.get("hook", ""),
                "caption": queued.get("caption", ""),
                "firstComment": queued.get("firstComment", ""),
                "visualCue": queued.get("visualCue", ""),
                "sourceImageUrl": queued.get("sourceImageUrl", ""),
                "sourceUrl": queued.get("sourceUrl", ""),
            }
        else:
            if reels_enabled and effective_mode == "post" and "youtube" in config.get("page", {}).get("platforms", []) and not any(p in config.get("page", {}).get("platforms", []) for p in ("facebook", "instagram")):
                effective_mode = "reel"
            if effective_mode == "reel" and not reels_enabled:
                print("[MediaGuard] Reels disabled in config — skipping reel mode and running 4:5 post mode.")
                effective_mode = "post"
            post_data = generate_copy_with_ai(config, mode=effective_mode)

        if not check_and_increment_budget(config, "image" if effective_mode == "post" else "video"):
            return

        card_path = generate_ai_image(config, post_data, mode=effective_mode)
        if effective_mode == "reel" and reels_enabled and not (OUTPUT_DIR / "reel_video.mp4").exists() and card_path.exists():
            render_free_reel_video(card_path, post_data, config)
        OUTPUT_DIR.mkdir(parents=True, exist_ok=True)
        save_json(draft_file, post_data)
        print(f"[Runner] Content generated successfully (mode={effective_mode}).")

        if args.generate_only:
            return

    if args.publish or (not args.generate_only and not args.publish):
        if not draft_file.exists():
            print("[Runner] No generated post found to publish.")
            return
        post_data = load_json(draft_file, {})
        card_path = OUTPUT_DIR / "post_card.jpg"
        video_path = OUTPUT_DIR / "reel_video.mp4"
        platforms = config.get("page", {}).get("platforms", [])
        rg = get_rate_limit_guard(config)

        def _guarded_publish(plat: str, pub_mode: str, fn):
            allowed, reason = check_publish_rate_limit(config, plat, pub_mode)
            if not allowed:
                print(f"[RateLimitGuard] Skipped {plat} ({pub_mode}): {reason}.")
                return False
            try:
                did_pub = fn()
                if did_pub is not False:
                    record_publish_outcome(plat, pub_mode, success=True)
                return False
            except PlatformBlockError as exc:
                blocks = record_publish_outcome(plat, pub_mode, success=False, is_block=True, reason=str(exc))
                print(f"[RateLimitGuard] {plat} block/rate-limit #{blocks}: {redact_secrets(exc)}")
                if rg["pauseOnRepeatedBlocks"] and blocks >= rg["maxConsecutiveBlocks"]:
                    print(f"[RateLimitGuard] Halting further publish attempts for this run after {blocks} consecutive blocks on {plat}.")
                    send_redacted_block_alert(config, plat, blocks, str(exc))
                    return True
                raise

        paused_platforms = set(config.get("page", {}).get("pausedPlatforms") or [])
        target_platforms = []
        morphed_map = {}
        for plat in platforms:
            if plat in paused_platforms:
                print(f"[PlatformGuard] Skipped {plat}: paused via per-platform toggle in AutoPost Studio (config & secrets preserved).")
                continue
            adapted = morph_post_for_platform(post_data, config, plat)
            if adapted.get("skip"):
                print(f"[FormatMorph] Skipped {plat}: {adapted.get('reason', 'disabled')}.")
                continue
            morphed_map[plat] = adapted
            target_platforms.append(plat)

        if not target_platforms:
            print("[Runner] No active unpaused platforms eligible to publish. Exiting cleanly.")
            return

        approved, ap_reason = request_telegram_approval(config, post_data, card_path, morphed_map, target_platforms)
        if not approved:
            print(f"[ApprovalGate] Publish halted cleanly (reason={ap_reason}).")
            return

        for plat in target_platforms:
            adapted = morphed_map[plat]
            halted = False
            if plat == "facebook":
                halted = _guarded_publish("facebook", args.mode, lambda a=adapted: publish_facebook(card_path, a.get("caption", ""), a.get("firstComment", "")))
            elif plat == "instagram":
                halted = _guarded_publish("instagram", args.mode, lambda a=adapted: publish_instagram(args.image_url, a.get("caption", "")))
            elif plat == "youtube":
                def _pub_yt(a=adapted):
                    if not reels_enabled:
                        print("[MediaGuard] Reels disabled — skipping 9:16 video render & YouTube upload.")
                        return False
                    if not video_path.exists() and card_path.exists():
                        render_free_reel_video(card_path, post_data, config)
                    return publish_youtube_shorts(video_path, post_data, config, yt_meta=a)
                halted = _guarded_publish("youtube", "reel", _pub_yt)
            elif plat == "telegram":
                halted = _guarded_publish("telegram", args.mode, lambda a=adapted: publish_telegram(card_path, a.get("caption", "")))
            if halted:
                break


if __name__ == "__main__":
    main()
