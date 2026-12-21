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
import html as html_lib
import io
import json
import os
import random
import re
import shutil
import subprocess
import textwrap
import urllib.parse
import xml.etree.ElementTree as ET
from pathlib import Path

import requests
from PIL import Image, ImageDraw, ImageFont, ImageOps


OUTPUT_DIR = Path("output")
USAGE_LOG = Path("usage_log.json")
HISTORY_FILE = Path("posted_history.json")
QUEUE_FILE = Path("queue.json")
GEMINI_PUBLIC_BASE = "https://generativelanguage.googleapis.com/v1beta"
VERTEX_EXPRESS_BASE = "https://aiplatform.googleapis.com/v1/publishers/google"


def redact_secrets(text) -> str:
    s = str(text or "")
    s = re.sub(r"([?&](?:key|api_key|apikey|access_token|token|client_secret|refresh_token)=)[^&\s'\x22]+", r"\1REDACTED", s, flags=re.IGNORECASE)
    s = re.sub(r"\b(AIza[0-9A-Za-z\-_]{20,}|AQ\.[0-9A-Za-z\-_+/=%]{16,}|EAA[0-9A-Za-z]{20,}|GOCSPX-[0-9A-Za-z\-_]{12,}|1//0[0-9A-Za-z\-_]{16,}|ghp_[0-9A-Za-z]{20,}|github_pat_[0-9A-Za-z_]{20,})\b", "REDACTED", s)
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
        headline = strip_html(out.get("headline") or (feed_item or {}).get("title") or f"{page.get('name', 'AutoPost')} Update", is_title=True)
        raw_cap = (out.get("caption") or "").strip()
        if not raw_cap:
            summary_txt = strip_html((feed_item or {}).get("summary", ""))
            raw_cap = f"{headline}\n\n{summary_txt}" if summary_txt else headline
        shorts_tag = "#Shorts" if (mode == "reel" or "youtube" in page.get("platforms", [])) else ""
        raw_tags = f"{posts.get('hashtags', '')} {brand.get('hashtags', '')} {shorts_tag}".strip()
        tags = [t if t.startswith("#") else f"#{t}" for t in raw_tags.split() if t.strip()]
        missing_tags = [t for t in dict.fromkeys(tags) if t.lower() not in raw_cap.lower()]
        out["headline"] = headline
        if mode == "reel" and not out.get("hook"):
            out["hook"] = reels.get("hookStyle") or f"Breaking: {headline[:72]}"
        out["caption"] = (f"{raw_cap}\n\n{' '.join(missing_tags)}" if missing_tags else raw_cap).strip()
        if feed_item and feed_item.get("link") and posts.get("linkRule") == "first_comment" and not out.get("firstComment"):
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


def generate_ai_image(config: dict, post_data: dict, mode: str = "post") -> Path:
    posts = config.get("posts", {})
    reels = config.get("reels", {})
    brand = config.get("brandKit", {})
    image_ai = posts.get("imageAi") or {}
    provider_key = (image_ai.get("providerKey") or "").lower()
    model = (image_ai.get("model") or "").strip()
    model_lower = model.lower()
    plan_mode = (image_ai.get("planMode") or "").lower()
    free_endpoint = (image_ai.get("freeImageEndpoint") or os.getenv("FREE_IMAGE_ENDPOINT", "")).strip().rstrip("/")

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

    use_rss_priority = (
        provider_key == "rss_source_image"
        or model_lower == "rss_source_image"
        or plan_mode == "free"
        or "pollinations" in model_lower
    )
    if use_rss_priority:
        # Priority 1: RSS / Source Article Image -> 4:5 Dark Infographic News Card + Brand Watermark
        src_img = (post_data.get("sourceImageUrl") or "").strip()
        if src_img:
            try:
                r = requests.get(src_img, headers={"User-Agent": "AutoPostStudioBot/1.0"}, timeout=30)
                r.raise_for_status()
                if len(r.content) > 1024:
                    print(f"[ImageAI] Free Mode • RSS Source Image downloaded: {src_img}")
                    card = render_infographic_card(r.content, config, headline_txt, mode, post_data.get("hook", ""))
                    if mode == "reel":
                        render_free_reel_video(card, post_data, config)
                    return card
            except Exception as exc:
                print(f"[ImageAI] RSS source image failed ({exc}); trying Pollinations fallback...")
        # Priority 2: Pollinations.ai Flux (1080x1920 for Shorts/Reels, 1080x1350 for Posts, nologo=true)
        if free_endpoint:
            try:
                w, h = (1080, 1920) if mode == "reel" else (1080, 1350)
                seed = random.randint(1, 999999)
                url = f"{free_endpoint}/{urllib.parse.quote(prompt[:900])}?width={w}&height={h}&model=flux&nologo=true&seed={seed}"
                r = requests.get(url, timeout=90)
                r.raise_for_status()
                print(f"[ImageAI] Free Mode • Pollinations Fallback generated ({w}x{h})")
                card = render_infographic_card(r.content, config, headline_txt, mode, post_data.get("hook", ""))
                if mode == "reel":
                    render_free_reel_video(card, post_data, config)
                return card
            except Exception as exc:
                print(f"[ImageAI] Pollinations fallback failed ({exc}); using brand card...")
        # Priority 3: Brand Gradient Card Fallback
        card = build_brand_card(config, headline_txt, mode)
        if mode == "reel":
            render_free_reel_video(card, post_data, config)
        return card

    secret_env = image_ai.get("secretEnv") or ""
    api_key = (os.getenv(secret_env, "") if secret_env else "").strip()
    if not api_key:
        for fallback_env in ("GEMINI_API_KEY", "OPENAI_API_KEY", "FAL_KEY", "FAL_API_KEY"):
            val = os.getenv(fallback_env, "").strip()
            if val and image_ai:
                api_key = val
                break

    if not image_ai or not api_key:
        print("[ImageAI] No Image Generation AI configured — using brand card fallback.")
        return build_brand_card(config, post_data.get("headline", ""))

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
            {
                "instances": [{"prompt": prompt}],
                "parameters": {"sampleCount": 1, "aspectRatio": "9:16" if mode == "reel" else "3:4"},
            },
            timeout=60,
        )
        r.raise_for_status()
        b64 = r.json()["predictions"][0]["bytesBase64Encoded"]
        return save_fitted_image(base64.b64decode(b64), config, mode)

    if is_google:
        base = endpoint or GEMINI_PUBLIC_BASE
        target_model = model or "gemini-2.5-flash-image"
        r = google_post_with_fallback(
            base,
            f"/models/{target_model}:generateContent",
            api_key,
            {
                "contents": [{"parts": [{"text": prompt}]}],
                "generationConfig": {"responseModalities": ["TEXT", "IMAGE"]},
            },
            timeout=60,
        )
        r.raise_for_status()
        parts = r.json().get("candidates", [{}])[0].get("content", {}).get("parts", [])
        for part in parts:
            inline = part.get("inlineData") or part.get("inline_data")
            if inline and inline.get("data"):
                return save_fitted_image(base64.b64decode(inline["data"]), config, mode)
        raise RuntimeError(f"Gemini image model '{target_model}' returned no inlineData image.")

    if is_openai:
        base = endpoint or "https://api.openai.com/v1"
        target_model = model or "gpt-image-1"
        payload = (
            {"model": target_model, "prompt": prompt, "size": "1024x1536"}
            if target_model.startswith("gpt-image")
            else {"model": target_model, "prompt": prompt, "size": "1024x1792" if mode == "reel" else "1024x1024", "response_format": "b64_json"}
        )
        r = requests.post(
            f"{base}/images/generations",
            headers={"Authorization": f"Bearer {api_key}"},
            json=payload,
            timeout=60,
        )
        r.raise_for_status()
        item = r.json()["data"][0]
        if item.get("b64_json"):
            return save_fitted_image(base64.b64decode(item["b64_json"]), config, mode)
        img_res = requests.get(item["url"], timeout=60)
        img_res.raise_for_status()
        return save_fitted_image(img_res.content, config, mode)

    if is_fal:
        fal_model = model or "fal-ai/flux/schnell"
        url = f"https://fal.run/{fal_model}" if (not endpoint or endpoint == "https://fal.run") else endpoint
        r = requests.post(
            url,
            headers={"Authorization": f"Key {api_key}"},
            json={"prompt": prompt, "image_size": "portrait_16_9" if mode == "reel" else "portrait_4_3"},
            timeout=60,
        )
        r.raise_for_status()
        data = r.json()
        img_url = (data.get("images") or [{}])[0].get("url") or (data.get("image") or {}).get("url")
        if not img_url:
            raise RuntimeError("Fal.ai returned no image URL.")
        img_res = requests.get(img_url, timeout=60)
        img_res.raise_for_status()
        return save_fitted_image(img_res.content, config, mode)

    raise RuntimeError(f"Unsupported Image AI provider: {image_ai.get('name', 'Unknown')}")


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
        with open(image_path, "rb") as f:
            r = requests.post(
                url,
                data={"caption": caption, "published": "true", "access_token": page_token},
                files={"source": f},
                timeout=60,
            )
    else:
        url = f"https://graph.facebook.com/v21.0/{page_id}/feed"
        r = requests.post(
            url,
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
        cr = requests.post(
            f"https://graph.facebook.com/v21.0/{post_id}/comments",
            data={"message": first_comment, "access_token": page_token},
            timeout=30,
        )
        print(f"[Facebook] First comment response: {cr.status_code}")


def publish_instagram(image_url: str, caption: str):
    ig_id = os.getenv("IG_USER_ID", "").strip()
    token = os.getenv("META_ACCESS_TOKEN", "").strip()
    if not ig_id or not token or not image_url:
        print("[Instagram] Skipped (IG_USER_ID, META_ACCESS_TOKEN, or public image URL missing).")
        return

    create = requests.post(
        f"https://graph.facebook.com/v21.0/{ig_id}/media",
        data={"image_url": image_url, "caption": caption, "access_token": token},
        timeout=60,
    ).json()
    if "error" in create:
        raise RuntimeError(f"Instagram container error: {create['error']}")

    pub = requests.post(
        f"https://graph.facebook.com/v21.0/{ig_id}/media_publish",
        data={"creation_id": create["id"], "access_token": token},
        timeout=60,
    ).json()
    print(f"[Instagram] Published media_id={pub.get('id')}")


def publish_youtube_shorts(video_path: Path, post_data: dict, config: dict):
    client_id = os.getenv("YT_CLIENT_ID", "").strip()
    client_secret = os.getenv("YT_CLIENT_SECRET", "").strip()
    refresh_token = os.getenv("YT_REFRESH_TOKEN", "").strip()
    if not (client_id and client_secret and refresh_token):
        print("[YouTube Shorts] Skipped (YT_CLIENT_ID, YT_CLIENT_SECRET, or YT_REFRESH_TOKEN not set).")
        return
    if not video_path or not video_path.exists():
        print("[YouTube Shorts] Skipped (reel_video.mp4 not found).")
        return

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

    raw_title = (post_data.get("headline") or config.get("page", {}).get("name") or "Latest Update").strip()
    if "#shorts" not in raw_title.lower():
        yt_title = f"{raw_title[:91].rstrip()} #Shorts"
    else:
        yt_title = raw_title[:100]
    yt_desc = (post_data.get("caption") or yt_title).strip()
    if "#shorts" not in yt_desc.lower():
        yt_desc = f"{yt_desc}\n\n#Shorts"

    niche_low = f"{config.get('page', {}).get('niche', '')} {config.get('page', {}).get('name', '')}".lower()
    category_id = "17" if any(k in niche_low for k in ("sport", "cricket", "football", "nba", "f1")) else ("25" if "news" in niche_low else "22")
    privacy = os.getenv("YT_PRIVACY_STATUS", "public").strip() or "public"
    video_bytes = video_path.read_bytes()

    init_res = requests.post(
        "https://www.googleapis.com/upload/youtube/v3/videos?uploadType=resumable&part=snippet,status",
        headers={
            "Authorization": f"Bearer {access_token}",
            "Content-Type": "application/json; charset=UTF-8",
            "X-Upload-Content-Length": str(len(video_bytes)),
            "X-Upload-Content-Type": "video/mp4",
        },
        json={
            "snippet": {
                "title": yt_title,
                "description": yt_desc[:4900],
                "categoryId": category_id,
            },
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

    up_res = requests.put(
        upload_url,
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
    parser.add_argument("--image-url", default="")
    args = parser.parse_args()

    config = load_json(Path(args.config), {})
    if not config.get("page", {}).get("active", True):
        print("[Runner] Page is paused in AutoPost Studio. Exiting.")
        return

    draft_file = OUTPUT_DIR / "current_post.json"

    if args.generate_only or (not args.generate_only and not args.publish):
        effective_mode = args.mode
        auto_mode = config.get("brandKit", {}).get("automationMode", "full_auto")
        queued = None
        if auto_mode == "approval_queue":
            queued = pop_approved_queue_item()
            if not queued:
                print("[Queue] No approved items in queue.json. Skipping run.")
                return
            if queued.get("type") == "reel" or queued.get("platform") == "youtube" or queued.get("aspectRatio") == "9:16":
                effective_mode = "reel"
            post_data = {
                "headline": queued.get("headline", ""),
                "hook": queued.get("hook", ""),
                "caption": queued.get("caption", ""),
                "firstComment": queued.get("firstComment", ""),
                "visualCue": queued.get("visualCue", ""),
                "sourceImageUrl": queued.get("sourceImageUrl", ""),
            }
        else:
            if effective_mode == "post" and "youtube" in config.get("page", {}).get("platforms", []) and not any(p in config.get("page", {}).get("platforms", []) for p in ("facebook", "instagram")):
                effective_mode = "reel"
            post_data = generate_copy_with_ai(config, mode=effective_mode)

        if not check_and_increment_budget(config, "image" if effective_mode == "post" else "video"):
            return

        card_path = generate_ai_image(config, post_data, mode=effective_mode)
        if effective_mode == "reel" and not (OUTPUT_DIR / "reel_video.mp4").exists() and card_path.exists():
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

        if "facebook" in platforms:
            publish_facebook(card_path, post_data.get("caption", ""), post_data.get("firstComment", ""))
        if "instagram" in platforms:
            publish_instagram(args.image_url, post_data.get("caption", ""))
        if "youtube" in platforms:
            if not video_path.exists() and card_path.exists():
                render_free_reel_video(card_path, post_data, config)
            publish_youtube_shorts(video_path, post_data, config)


if __name__ == "__main__":
    main()
