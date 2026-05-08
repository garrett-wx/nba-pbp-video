"""
NBA Play-by-Play Video Compiler
================================
Downloads every play clip with video for a given NBA game and concatenates
them into a single condensed-game MP4.

Requirements:
  - Python 3.8+
  - requests  (pip install requests)
  - ffmpeg on PATH  (https://ffmpeg.org/download.html)

Usage examples:
  # Full condensed game (every play with a clip)
  python nba_compiler.py 0022501058

  # Only made field goals, custom output filename
  python nba_compiler.py 0022501058 --filter made_shots --output hou_vs_min_highlights.mp4

  # Scored plays (made shots + free throws) at medium quality
  python nba_compiler.py 0022501058 --filter scored --quality medium

  # All action plays (shots/rebounds/turnovers/fouls/jump balls)
  python nba_compiler.py 0022501058 --filter action

  # Single team's plays only
  python nba_compiler.py 0022501058 --team MIN
  python nba_compiler.py 0022501058 --filter made_shots --team HOU

  # Single player highlights
  python nba_compiler.py 0022501058 --player gobert
  python nba_compiler.py 0022501058 --filter made_shots --player "a. edwards"

  # Clutch plays: 4th quarter, last 2 minutes, close game (margin ≤ 5)
  python nba_compiler.py 0022501058 --period 4 --last-minutes 2 --max-margin 5

  # Overtime only
  python nba_compiler.py 0022501058 --period 5

  # Shot type filters: dunks, threes from deep, paint plays
  python nba_compiler.py 0022501058 --filter made_shots --sub-type dunk
  python nba_compiler.py 0022501058 --filter made_shots --min-distance 25
  python nba_compiler.py 0022501058 --filter made_shots --area "restricted area"

  # Fast break highlights
  python nba_compiler.py 0022501058 --qualifier fastbreak

  # Download clips only (skip concatenation), store in custom directory
  python nba_compiler.py 0022501058 --no-concat --clips-dir my_clips/

  # Tune parallelism and rate-limiting
  python nba_compiler.py 0022501058 --workers 2 --delay 1.5

  # Disable dedup or widen the dedup window
  python nba_compiler.py 0022501058 --no-dedup
  python nba_compiler.py 0022501058 --dedup-window 12

  # Combine multiple filters (AND logic)
  python nba_compiler.py 0022501058 --team MIN --period 4 --filter scored --quality small
"""

import argparse
import datetime
import hashlib
import random
import re
import subprocess
import sys
import threading
import time
from concurrent.futures import ThreadPoolExecutor, as_completed
from pathlib import Path

import requests

# ---------------------------------------------------------------------------
# Request headers
# ---------------------------------------------------------------------------

# Headers for stats.nba.com (video asset lookups)
STATS_HEADERS = {
    "Host": "stats.nba.com",
    "User-Agent": (
        "Mozilla/5.0 (Windows NT 10.0; Win64; x64; rv:145.0) "
        "Gecko/20100101 Firefox/145.0"
    ),
    "Accept": "application/json, text/plain, */*",
    "Accept-Language": "en-US,en;q=0.5",
    # Omit brotli — Python requests only handles gzip/deflate by default;
    # a brotli response without the brotli package causes a decode error.
    "Accept-Encoding": "gzip, deflate",
    "x-nba-stats-origin": "stats",
    "x-nba-stats-token": "true",
    "Connection": "keep-alive",
    "Referer": "https://www.nba.com/",
    "Origin": "https://www.nba.com",
    "Sec-Fetch-Dest": "empty",
    "Sec-Fetch-Mode": "cors",
    "Sec-Fetch-Site": "same-site",
}

# Headers for cdn.nba.com (play-by-play JSON, no auth required)
CDN_HEADERS = {
    "User-Agent": (
        "Mozilla/5.0 (Windows NT 10.0; Win64; x64; rv:145.0) "
        "Gecko/20100101 Firefox/145.0"
    ),
    "Accept": "application/json, */*",
    "Accept-Encoding": "gzip, deflate",
    "Referer": "https://www.nba.com/",
}

VIDEO_HEADERS = {
    "User-Agent": (
        "Mozilla/5.0 (Windows NT 10.0; Win64; x64; rv:145.0) "
        "Gecko/20100101 Firefox/145.0"
    ),
    "Referer": "https://www.nba.com/",
}

# Event type codes from NBA play-by-play
EVENTMSGTYPE_MADE_SHOT = 1
EVENTMSGTYPE_MISSED_SHOT = 2
EVENTMSGTYPE_FREE_THROW = 3
EVENTMSGTYPE_REBOUND = 4
EVENTMSGTYPE_TURNOVER = 5
EVENTMSGTYPE_FOUL = 6
EVENTMSGTYPE_VIOLATION = 7
EVENTMSGTYPE_SUBSTITUTION = 8
EVENTMSGTYPE_TIMEOUT = 9
EVENTMSGTYPE_JUMP_BALL = 10
EVENTMSGTYPE_EJECTION = 11
EVENTMSGTYPE_PERIOD_BEGIN = 12
EVENTMSGTYPE_PERIOD_END = 13

FILTER_EVENT_TYPES = {
    "all": None,  # no filter — try every event
    "scored": {EVENTMSGTYPE_MADE_SHOT, EVENTMSGTYPE_FREE_THROW},
    "made_shots": {EVENTMSGTYPE_MADE_SHOT},
    "action": {
        EVENTMSGTYPE_MADE_SHOT,
        EVENTMSGTYPE_MISSED_SHOT,
        EVENTMSGTYPE_FREE_THROW,
        EVENTMSGTYPE_REBOUND,
        EVENTMSGTYPE_TURNOVER,
        EVENTMSGTYPE_FOUL,
        EVENTMSGTYPE_JUMP_BALL,
    },
}

QUALITY_KEY = {
    "large": "lurl",   # 1280×720
    "medium": "murl",  # 960×540
    "small": "surl",   # 640×360
}

# Minimum expected size (bytes) for a genuine play clip, per quality.
# The NBA CDN serves a real "Video not available" placeholder MP4 for missing
# clips instead of returning 404.  Those files are only a few KB; even the
# shortest legitimate play clip is several hundred KB at large quality.
_MIN_CLIP_BYTES_DEFAULT: dict[str, int] = {
    "large":  200 * 1024,   # 200 KB @ 1280×720
    "medium": 100 * 1024,   # 100 KB @ 960×540
    "small":   50 * 1024,   #  50 KB @ 640×360
}


# ---------------------------------------------------------------------------
# CDN action-type → EVENTMSGTYPE mapping
# ---------------------------------------------------------------------------
# The CDN play-by-play uses string actionType/shotResult; normalise to the
# numeric codes the rest of the script expects.
_CDN_TYPE: dict[tuple[str, str] | str, int] = {
    ("2pt", "Made"): EVENTMSGTYPE_MADE_SHOT,
    ("2pt", "Missed"): EVENTMSGTYPE_MISSED_SHOT,
    ("3pt", "Made"): EVENTMSGTYPE_MADE_SHOT,
    ("3pt", "Missed"): EVENTMSGTYPE_MISSED_SHOT,
    ("freethrow", "Made"): EVENTMSGTYPE_FREE_THROW,
    ("freethrow", "Missed"): EVENTMSGTYPE_FREE_THROW,
    "freethrow": EVENTMSGTYPE_FREE_THROW,
    "rebound": EVENTMSGTYPE_REBOUND,
    "turnover": EVENTMSGTYPE_TURNOVER,
    "foul": EVENTMSGTYPE_FOUL,
    "violation": EVENTMSGTYPE_VIOLATION,
    "substitution": EVENTMSGTYPE_SUBSTITUTION,
    "timeout": EVENTMSGTYPE_TIMEOUT,
    "jumpball": EVENTMSGTYPE_JUMP_BALL,
    "ejection": EVENTMSGTYPE_EJECTION,
    "period": EVENTMSGTYPE_PERIOD_BEGIN,
}


def _cdn_clock_to_string(clock: str) -> str:
    """Convert ISO-8601 duration 'PT11M42.00S' → '11:42'."""
    m = re.match(r"PT(\d+)M([\d.]+)S", clock)
    if not m:
        return clock
    mins = int(m.group(1))
    secs = int(float(m.group(2)))
    return f"{mins}:{secs:02d}"


def _clock_to_secs(clock: str) -> float:
    """Convert 'PT11M42.00S' → 702.0 (seconds remaining in period)."""
    m = re.match(r"PT(\d+)M([\d.]+)S", clock)
    if not m:
        return 0.0
    return int(m.group(1)) * 60 + float(m.group(2))


def _parse_time_actual(time_str: str) -> float:
    """Parse '2026-03-26T01:43:10.5Z' → Unix timestamp float, or 0.0 on error."""
    if not time_str:
        return 0.0
    try:
        dt = datetime.datetime.fromisoformat(time_str.replace("Z", "+00:00"))
        return dt.timestamp()
    except Exception:
        return 0.0


def _safe_int(val: object) -> int | None:
    """Return int(val) or None if val is falsy/non-numeric."""
    if val is None or val == "":
        return None
    try:
        return int(str(val))
    except (TypeError, ValueError):
        return None


def _cdn_action_to_eventmsgtype(action: dict) -> int:
    atype = (action.get("actionType") or "").lower()
    shot_result = action.get("shotResult") or ""
    return (
        _CDN_TYPE.get((atype, shot_result))
        or _CDN_TYPE.get(atype)
        or 0
    )


# ---------------------------------------------------------------------------
# Shared session — seeded with nba.com cookies so stats.nba.com accepts us
# ---------------------------------------------------------------------------

_SESSION: requests.Session | None = None
_SESSION_LOCK = threading.Lock()

# Per-thread sessions for parallel video-asset API calls.
# stats.nba.com rejects concurrent requests on a single session, so each
# worker thread maintains its own independent seeded session.
_THREAD_SESSIONS: dict[int, requests.Session] = {}
_THREAD_SESSIONS_LOCK = threading.Lock()

# Serialize all stats.nba.com calls through a single slot. Even 2 concurrent
# requests is enough for Akamai to flag the traffic as automated.
_STATS_SEMAPHORE = threading.Semaphore(1)
# Minimum wall-clock gap enforced between consecutive stats.nba.com requests
# so back-to-back calls (even when serialised) don't look like a bot burst.
_LAST_STATS_TIME: float = 0.0
_LAST_STATS_TIME_LOCK = threading.Lock()
_STATS_MIN_INTERVAL: float = 1.0  # seconds


def _make_seeded_session() -> requests.Session:
    """Create a new session seeded with nba.com cookies.

    Copies cookies from the shared master session when available so that
    nba.com is only visited once per run (in main()). Visiting nba.com
    once per worker thread in a parallel pool causes Akamai to see multiple
    rapid browser-like GETs from the same IP, which it uses as a bot signal.
    """
    s = requests.Session()
    # Reuse master-session cookies to avoid extra nba.com visits.
    # Read _SESSION without the lock — we only need a snapshot of the cookies
    # and _get_session() may already be holding _SESSION_LOCK on this thread.
    master = _SESSION
    if master is not None and master.cookies:
        s.cookies.update(master.cookies)
    else:
        # Master not ready yet (first call ever) — seed from scratch.
        seed_headers = {
            "User-Agent": STATS_HEADERS["User-Agent"],
            "Accept": "text/html,application/xhtml+xml,application/xml;q=0.9,*/*;q=0.8",
            "Accept-Language": "en-US,en;q=0.5",
            "Accept-Encoding": "gzip, deflate",
            "Connection": "keep-alive",
        }
        try:
            s.get("https://www.nba.com/", headers=seed_headers, timeout=20)
        except Exception:
            pass
    s.headers.update(STATS_HEADERS)
    return s


def _get_thread_session() -> requests.Session:
    """Return (or create) the stats session for the calling thread."""
    tid = threading.get_ident()
    with _THREAD_SESSIONS_LOCK:
        if tid not in _THREAD_SESSIONS:
            _THREAD_SESSIONS[tid] = _make_seeded_session()
        return _THREAD_SESSIONS[tid]


def _reset_thread_session() -> None:
    """Discard the current thread's session so it is re-seeded on next use."""
    tid = threading.get_ident()
    with _THREAD_SESSIONS_LOCK:
        _THREAD_SESSIONS.pop(tid, None)


def _get_session() -> requests.Session:
    """
    Return a requests.Session pre-loaded with nba.com cookies.
    Used for the initial seed check in main(). Worker threads use
    _get_thread_session() instead.
    """
    global _SESSION
    with _SESSION_LOCK:
        if _SESSION is not None:
            return _SESSION
        _SESSION = _make_seeded_session()
        return _SESSION


# ---------------------------------------------------------------------------
# API helpers
# ---------------------------------------------------------------------------

def _stats_request_with_retry(
    url: str, max_retries: int = 5, timeout: int = 15
) -> requests.Response:
    """GET url via the calling thread's session with retry+back-off.

    Session refresh happens OUTSIDE the semaphore so a re-seed (which may
    visit nba.com) never blocks other waiting threads.
    The semaphore is held only for the actual HTTP request + min-interval
    enforcement, keeping the critical section as short as possible.
    """
    last_exc: Exception = RuntimeError("no attempts made")
    global _LAST_STATS_TIME
    for attempt in range(1, max_retries + 1):
        # Ensure the thread has a live session BEFORE waiting for the semaphore.
        # If the session was reset (after a previous failed attempt), this may
        # visit nba.com to re-seed — we must not hold the semaphore during that.
        sess = _get_thread_session()
        with _STATS_SEMAPHORE:
            # Enforce minimum gap between successive stats.nba.com calls.
            with _LAST_STATS_TIME_LOCK:
                elapsed = time.monotonic() - _LAST_STATS_TIME
                if elapsed < _STATS_MIN_INTERVAL:
                    time.sleep(_STATS_MIN_INTERVAL - elapsed)
                _LAST_STATS_TIME = time.monotonic()
            try:
                resp = sess.get(url, timeout=timeout)
                resp.raise_for_status()
                ct = resp.headers.get("Content-Type", "")
                if "html" in ct:
                    # Akamai served a block page — re-seed and retry.
                    raise requests.ConnectionError(
                        f"stats.nba.com returned HTML (blocked). Status {resp.status_code}."
                    )
                return resp
            except (requests.Timeout, requests.ConnectionError) as exc:
                last_exc = exc
                _reset_thread_session()  # will be re-seeded at top of next loop
            except requests.HTTPError:
                raise  # 4xx/5xx → don't retry
        # Semaphore released — sleep here so other threads can proceed.
        if attempt < max_retries:
            wait = 2 ** attempt + random.uniform(0.0, 1.5)
            print(f"  [retry {attempt}/{max_retries}] connection issue — re-seeding session, waiting {wait:.1f}s ...")
            time.sleep(wait)
    raise last_exc


def get_playbyplay(game_id: str, force_stats: bool = False) -> list[dict]:
    """
    Fetch play-by-play from the NBA CDN (no auth required, no rate-limiting).
    Falls back to stats.nba.com if the CDN is unavailable, or always uses
    stats.nba.com when force_stats=True.

    Use force_stats=True (--use-stats-pbp) when CDN actionNumbers don't match
    the GameEventIDs expected by the videoeventsasset API, which can happen
    for play-in and playoff games.

    Ordering guarantee: actions are returned sorted by (period, actionNumber)
    which is the same chronological order as the game.
    """
    if force_stats:
        print("        (--use-stats-pbp: skipping CDN, going straight to stats.nba.com)")
    cdn_url = (
        "https://cdn.nba.com/static/json/liveData/playbyplay/"
        f"playbyplay_{game_id}.json"
    )
    try:
        if force_stats:
            raise RuntimeError("force_stats=True — skipping CDN")
        resp = requests.get(cdn_url, headers=CDN_HEADERS, timeout=30)
        resp.raise_for_status()
        data = resp.json()
        actions: list[dict] = data["game"]["actions"]
        # Normalise to the column names the rest of the script expects
        plays = []
        for a in actions:
            clock = a.get("clock") or "PT0M0.00S"
            score_home = _safe_int(a.get("scoreHome"))
            score_away = _safe_int(a.get("scoreAway"))
            plays.append({
                "EVENTNUM": a.get("actionNumber") or a.get("actionId") or 0,
                "PERIOD": a.get("period", 0),
                "PERIOD_TYPE": a.get("periodType", "REGULAR"),
                "PCTIMESTRING": _cdn_clock_to_string(clock),
                "CLOCK_SECS": _clock_to_secs(clock),
                "EVENTMSGTYPE": _cdn_action_to_eventmsgtype(a),
                "HOMEDESCRIPTION": a.get("description") or None,
                "VISITORDESCRIPTION": None,
                "NEUTRALDESCRIPTION": None,
                # Filterable enrichment fields
                "ACTION_TYPE": (a.get("actionType") or "").lower(),
                "TEAM": (a.get("teamTricode") or "").upper(),
                "PLAYER": a.get("playerNameI") or a.get("playerName") or "",
                "SUBTYPE": (a.get("subType") or "").lower(),
                "DESCRIPTOR": (a.get("descriptor") or "").lower(),
                "QUALIFIERS": [q.lower() for q in (a.get("qualifiers") or [])],
                "AREA": (a.get("area") or "").lower(),
                "SHOT_DISTANCE": a.get("shotDistance"),
                "SCORE_HOME": score_home,
                "SCORE_AWAY": score_away,
                "SCORE_MARGIN": (
                    abs(score_home - score_away)
                    if score_home is not None and score_away is not None
                    else None
                ),
                # Deduplication fields
                "SHOT_ACTION_NUM": a.get("shotActionNumber") or None,
                "TIME_ACTUAL_TS": _parse_time_actual(a.get("timeActual") or ""),
            })
        # Sort chronologically: period first, then event number within period
        plays.sort(key=lambda p: (p["PERIOD"], p["EVENTNUM"]))
        print(f"        (source: NBA CDN)  {len(plays)} total actions.")
        return plays
    except Exception as cdn_exc:
        print(f"  CDN fetch failed ({cdn_exc}), falling back to stats.nba.com ...")

    # --- Fallback: stats.nba.com ---
    stats_url = (
        "https://stats.nba.com/stats/playbyplayv2"
        f"?GameID={game_id}&StartPeriod=0&EndPeriod=14"
    )
    resp = _stats_request_with_retry(stats_url)
    raw = resp.json()
    if "resultSets" not in raw:
        raise ValueError(
            f"Unexpected stats API response. Keys: {list(raw.keys())}\n"
            f"Response preview: {resp.text[:300]}"
        )
    result_set = raw["resultSets"][0]
    col_names = result_set["headers"]
    rows = result_set["rowSet"]
    plays = [dict(zip(col_names, row)) for row in rows]
    plays.sort(key=lambda p: (p.get("PERIOD", 0), p.get("EVENTNUM", 0)))
    print(f"        (source: stats.nba.com)  {len(plays)} total actions.")
    return plays


def get_video_urls(game_id: str, event_id: int) -> dict | None:
    """
    Return a dict with keys 'lurl', 'murl', 'surl' for the clip, or None if
    no video exists for the event.

    The NBA API response structure:
      resultSets.Meta.videoUrls[0]  → {lurl, murl, surl, ...}
      resultSets.playlist[0]        → metadata only (no URLs)
    """
    url = (
        "https://stats.nba.com/stats/videoeventsasset"
        f"?GameID={game_id}&GameEventID={event_id}"
    )
    resp = _stats_request_with_retry(url)
    data = resp.json()

    video_urls = (
        data.get("resultSets", {})
            .get("Meta", {})
            .get("videoUrls", [])
    )
    if not video_urls:
        return None

    item = video_urls[0]
    urls = {
        "lurl": item.get("lurl"),
        "murl": item.get("murl"),
        "surl": item.get("surl"),
    }
    return urls if any(urls.values()) else None


def apply_filters(plays: list[dict], args: argparse.Namespace) -> list[dict]:
    """
    Apply all active filters and return the matching subset of plays.
    Filters are stacked (AND logic). Inactive filters (None/default) are skipped.
    """
    predicates: list = []

    # Play-type bucket (--filter)
    allowed_types = FILTER_EVENT_TYPES[args.filter]
    if allowed_types:
        predicates.append(lambda p, t=allowed_types: p.get("EVENTMSGTYPE") in t)

    # Period(s)  e.g. --period 4  or  --period 4,5
    if args.period:
        periods = {int(x.strip()) for x in args.period.split(",")}
        predicates.append(lambda p, ps=periods: p.get("PERIOD") in ps)

    # Last N minutes of a period  e.g. --last-minutes 2
    if args.last_minutes is not None:
        cutoff = args.last_minutes * 60.0
        predicates.append(lambda p, c=cutoff: p.get("CLOCK_SECS", 9999.0) <= c)

    # Team  e.g. --team MIN
    if args.team:
        team_uc = args.team.upper()
        predicates.append(lambda p, t=team_uc: p.get("TEAM", "") == t)

    # Player name substring  e.g. --player gobert
    if args.player:
        player_lc = args.player.lower()
        predicates.append(
            lambda p, pl=player_lc: pl in p.get("PLAYER", "").lower()
        )

    # Shot sub-type substring  e.g. --sub-type dunk  or  --sub-type "jump shot"
    if args.sub_type:
        st_lc = args.sub_type.lower()
        predicates.append(
            lambda p, st=st_lc: st in p.get("SUBTYPE", "") or st in p.get("DESCRIPTOR", "")
        )

    # Court area substring  e.g. --area "restricted area"  or  --area "above the break"
    if args.area:
        area_lc = args.area.lower()
        predicates.append(lambda p, a=area_lc: a in p.get("AREA", ""))

    # Play qualifier  e.g. --qualifier fastbreak  or  --qualifier pointsinthepaint
    if args.qualifier:
        qual_lc = args.qualifier.lower()
        predicates.append(lambda p, q=qual_lc: q in p.get("QUALIFIERS", []))

    # Maximum score margin  e.g. --max-margin 5  (clutch / close-game plays)
    if args.max_margin is not None:
        predicates.append(
            lambda p, m=args.max_margin:
                p.get("SCORE_MARGIN") is not None and p["SCORE_MARGIN"] <= m
        )

    # Shot distance range  e.g. --min-distance 25
    if args.min_distance is not None:
        predicates.append(
            lambda p, d=args.min_distance:
                p.get("SHOT_DISTANCE") is not None and p["SHOT_DISTANCE"] >= d
        )
    if args.max_distance is not None:
        predicates.append(
            lambda p, d=args.max_distance:
                p.get("SHOT_DISTANCE") is not None and p["SHOT_DISTANCE"] <= d
        )

    result = plays
    for pred in predicates:
        result = [p for p in result if pred(p)]
    return result


# ---------------------------------------------------------------------------
# Deduplication
# ---------------------------------------------------------------------------

# Significance scores: higher = more likely to be kept when two plays cover
# the same game moment.
_SIGNIFICANCE: dict[int, int] = {
    EVENTMSGTYPE_MADE_SHOT:   10,
    EVENTMSGTYPE_MISSED_SHOT:  7,
    EVENTMSGTYPE_TURNOVER:     8,
    EVENTMSGTYPE_FREE_THROW:   6,
    EVENTMSGTYPE_FOUL:         5,
    EVENTMSGTYPE_JUMP_BALL:    5,
    EVENTMSGTYPE_REBOUND:      3,
    EVENTMSGTYPE_VIOLATION:    4,
}


# Administrative event types that never have meaningful video —
# always stripped before deduplication regardless of --filter.
_ADMIN_EVENT_TYPES = {
    EVENTMSGTYPE_SUBSTITUTION,
    EVENTMSGTYPE_TIMEOUT,
    EVENTMSGTYPE_PERIOD_BEGIN,
    EVENTMSGTYPE_PERIOD_END,
    EVENTMSGTYPE_EJECTION,
}


def _play_significance(play: dict) -> int:
    """Return a priority score for keeping this play over another."""
    etype = play.get("EVENTMSGTYPE", 0)
    subtype = play.get("SUBTYPE", "")
    action_type = play.get("ACTION_TYPE", "")
    base = _SIGNIFICANCE.get(etype, 2)
    # Boost for especially exciting variants
    if etype == EVENTMSGTYPE_MADE_SHOT:
        if "dunk" in subtype:  base = 12  # slam dunk > regular 3PT
        elif action_type == "3pt":  base = 11
    if etype == EVENTMSGTYPE_MISSED_SHOT and "dunk" in subtype:
        base = 9  # blocked dunk attempt
    return base


def dedup_plays(
    plays: list[dict],
    window_secs: float = 4.0,
) -> tuple[list[dict], int]:
    """
    Remove redundant plays that cover the same game moment, returning
    (deduped_list, num_removed).

    Two strategies are applied in order:

    1. shotActionNumber pruning
       Rebounds (and other linked events) carry a ``shotActionNumber``
       that points back to the shot they followed.  If that source shot is
       already in the filtered list the follow-up event is redundant —
       its video clip will re-show the shot as context before the
       rebound/block.  Drop the follow-up, keep the shot.

    2. Real-time proximity grouping
       Any remaining plays within ``window_secs`` seconds of each other
       (wall-clock time) in the same period are grouped together.  Only
       the play with the highest significance score survives each group.
       This catches simultaneous events (block + rebound + foul all
       logged at the same clock value) that aren’t linked by
       shotActionNumber.
    """
    if not plays:
        return plays, 0

    original_count = len(plays)

    # --- Strategy 0: drop admin events that never have unique footage ---
    plays = [p for p in plays if p.get("EVENTMSGTYPE") not in _ADMIN_EVENT_TYPES]

    event_id_set = {p["EVENTNUM"] for p in plays}

    # --- Strategy 1: drop follow-up events whose source shot is present ---
    kept: list[dict] = []
    for play in plays:
        san = play.get("SHOT_ACTION_NUM")
        if san is not None and san in event_id_set:
            continue  # source shot already included — this is redundant
        kept.append(play)

    # --- Strategy 2: time-proximity grouping ---
    result: list[dict] = []
    if kept:
        group: list[dict] = [kept[0]]
        for play in kept[1:]:
            prev = group[-1]
            t_prev = prev.get("TIME_ACTUAL_TS", 0.0)
            t_curr = play.get("TIME_ACTUAL_TS", 0.0)
            same_period = play.get("PERIOD") == prev.get("PERIOD")
            within_window = (
                same_period
                and t_prev > 0
                and t_curr > 0
                and (t_curr - t_prev) <= window_secs
            )
            if within_window:
                group.append(play)
            else:
                result.append(max(group, key=_play_significance))
                group = [play]
        result.append(max(group, key=_play_significance))

    return result, original_count - len(result)


def download_clip(video_url: str, dest_path: Path) -> None:
    """Stream-download a video clip to dest_path.

    videos.nba.com requires no authentication — sending session cookies from
    nba.com/stats.nba.com actually triggers Akamai bot detection on the video
    CDN because those domain-bound cookies look like a replay attack when sent
    cross-domain.  Rate limiting (via _VIDEO_SEMAPHORE in the caller) is the
    correct defence against the CDN serving 'Video not available' placeholders.
    """
    resp = requests.get(video_url, headers=VIDEO_HEADERS, stream=True, timeout=60)
    resp.raise_for_status()
    with open(dest_path, "wb") as fh:
        for chunk in resp.iter_content(chunk_size=65536):
            fh.write(chunk)


# ---------------------------------------------------------------------------
# ffmpeg helpers
# ---------------------------------------------------------------------------

def check_ffmpeg() -> None:
    """Raise RuntimeError if ffmpeg is not on PATH."""
    try:
        subprocess.run(
            ["ffmpeg", "-version"],
            stdout=subprocess.DEVNULL,
            stderr=subprocess.DEVNULL,
            check=True,
        )
    except (FileNotFoundError, subprocess.CalledProcessError):
        raise RuntimeError(
            "ffmpeg not found on PATH.\n"
            "Download from https://ffmpeg.org/download.html and add to PATH."
        )


def concatenate_clips(
    clip_paths: list[Path],
    output_path: Path,
    *,
    compress: bool = True,
    crf: int = 23,
    preset: str = "medium",
) -> None:
    """
    Stitch clips via ffmpeg concat demuxer.

    If compress=True, re-encode with H.264/AAC to reduce final file size.
    If compress=False, use stream copy for fastest output.
    """
    list_file = output_path.parent / "_concat_list.txt"
    try:
        with open(list_file, "w", encoding="utf-8") as fh:
            for p in clip_paths:
                # ffmpeg requires forward slashes even on Windows
                fh.write(f"file '{p.as_posix()}'\n")

        cmd = ["ffmpeg", "-y", "-f", "concat", "-safe", "0", "-i", str(list_file)]
        if compress:
            cmd.extend([
                "-c:v", "libx264",
                "-preset", preset,
                "-crf", str(crf),
                "-pix_fmt", "yuv420p",
                "-c:a", "aac",
                "-b:a", "128k",
                "-movflags", "+faststart",
            ])
        else:
            cmd.extend(["-c", "copy"])
        cmd.append(str(output_path))

        result = subprocess.run(cmd, capture_output=True, text=True)
        if result.returncode != 0:
            print(f"ffmpeg stderr:\n{result.stderr}", file=sys.stderr)
            result.check_returncode()
    finally:
        if list_file.exists():
            list_file.unlink()


# ---------------------------------------------------------------------------
# Main
# ---------------------------------------------------------------------------

def play_description(play: dict) -> str:
    return (
        play.get("HOMEDESCRIPTION")
        or play.get("VISITORDESCRIPTION")
        or play.get("NEUTRALDESCRIPTION")
        or "(no description)"
    )


def main() -> None:
    parser = argparse.ArgumentParser(
        description="Compile NBA play-by-play clips into a condensed game video."
    )
    parser.add_argument(
        "game_id",
        help="NBA Game ID, e.g. 0022501058",
    )
    parser.add_argument(
        "--output",
        default=None,
        help="Output MP4 filename (default: <game_id>_condensed.mp4)",
    )
    parser.add_argument(
        "--filter",
        choices=list(FILTER_EVENT_TYPES.keys()),
        default="all",
        help=(
            "Which play types to include. "
            "'all'=every event that has a clip, "
            "'scored'=made shots + free throws, "
            "'made_shots'=field goals only, "
            "'action'=shots/rebounds/turnovers/fouls/jump balls"
        ),
    )
    parser.add_argument(
        "--quality",
        choices=["large", "medium", "small"],
        default="large",
        help="Video quality: large=1280×720, medium=960×540, small=640×360",
    )
    parser.add_argument(
        "--no-compress",
        action="store_true",
        help="Disable final re-encoding compression and use stream copy for the stitched output.",
    )
    parser.add_argument(
        "--crf",
        type=int,
        default=23,
        metavar="N",
        help="Compression quality for final output (x264 CRF, lower=better quality/larger size, default: 23).",
    )
    parser.add_argument(
        "--preset",
        choices=["ultrafast", "superfast", "veryfast", "faster", "fast", "medium", "slow", "slower", "veryslow"],
        default="medium",
        help="x264 encoding speed preset for final compression (default: medium).",
    )
    parser.add_argument(
        "--delay",
        type=float,
        default=0.0,
        help="Extra seconds to sleep between each worker's API request "
             "(default: 0 — no delay). Increase if you hit rate-limiting.",
    )
    parser.add_argument(
        "--clips-dir",
        default=None,
        help="Directory to store downloaded clips (default: clips_<game_id>/)",
    )
    parser.add_argument(
        "--no-concat",
        action="store_true",
        help="Download clips only; skip final concatenation step.",
    )
    parser.add_argument(
        "--no-dedup",
        action="store_true",
        help="Disable automatic deduplication of overlapping play clips. "
             "By default, plays that cover the same game moment "
             "(e.g. a missed shot + its rebound) are collapsed to one clip.",
    )
    parser.add_argument(
        "--dedup-window",
        type=float,
        default=8.0,
        metavar="SECS",
        help="Real-time window (seconds) for proximity-based deduplication "
             "(default: 8). Increase if you still see repeated moments.",
    )
    parser.add_argument(
        "--workers",
        type=int,
        default=4,
        metavar="N",
        help="Number of parallel workers for API lookups and video downloads "
             "(default: 4). Higher values are faster but may trigger rate-limiting.",
    )

    # ------- Granular play filters -------
    parser.add_argument(
        "--period",
        default=None,
        metavar="N[,N]",
        help="Only include plays from these period(s). Comma-separated. "
             "1-4=regulation, 5=OT1, 6=OT2, … e.g. --period 4 or --period 4,5",
    )
    parser.add_argument(
        "--last-minutes",
        type=float,
        default=None,
        metavar="N",
        help="Only include plays in the last N minutes of their period. "
             "Combine with --period 4 for clutch plays. e.g. --last-minutes 2",
    )
    parser.add_argument(
        "--team",
        default=None,
        metavar="TRICODE",
        help="Only include plays by this team. e.g. --team MIN or --team HOU",
    )
    parser.add_argument(
        "--player",
        default=None,
        metavar="NAME",
        help="Only include plays by this player (case-insensitive substring). "
             "e.g. --player gobert or --player \"j. randle\"",
    )
    parser.add_argument(
        "--sub-type",
        default=None,
        metavar="TYPE",
        help="Only include plays matching this shot sub-type or descriptor "
             "(case-insensitive substring). "
             "e.g. --sub-type dunk  --sub-type layup  --sub-type \"jump shot\"  --sub-type cutting",
    )
    parser.add_argument(
        "--area",
        default=None,
        metavar="AREA",
        help="Only include plays from this court area (case-insensitive substring). "
             "e.g. --area \"restricted area\"  --area \"above the break\"",
    )
    parser.add_argument(
        "--qualifier",
        default=None,
        metavar="TAG",
        help="Only include plays with this qualifier tag. "
             "Options include: fastbreak, pointsinthepaint, fromturnover, 2ndchance. "
             "e.g. --qualifier fastbreak",
    )
    parser.add_argument(
        "--max-margin",
        type=int,
        default=None,
        metavar="N",
        help="Only include plays when the score margin is ≤ N points (clutch filter). "
             "e.g. --max-margin 5",
    )
    parser.add_argument(
        "--min-distance",
        type=float,
        default=None,
        metavar="FT",
        help="Only include shots from at least this many feet. e.g. --min-distance 25",
    )
    parser.add_argument(
        "--max-distance",
        type=float,
        default=None,
        metavar="FT",
        help="Only include shots from at most this many feet. e.g. --max-distance 8",
    )
    parser.add_argument(
        "--min-clip-kb",
        type=int,
        default=None,
        metavar="KB",
        help="Minimum clip size in KB to accept as a valid play "
             "(default: 200/100/50 for large/medium/small quality). "
             "Files smaller than this are treated as \"Video not available\" "
             "NBA CDN placeholders and discarded.",
    )
    parser.add_argument(
        "--use-stats-pbp",
        action="store_true",
        help="Force play-by-play fetch from stats.nba.com instead of the NBA CDN. "
             "Use this when you see many placeholder clips — it ensures the event IDs "
             "sent to videoeventsasset come from the same source (stats.nba.com) that "
             "the video API indexes against. Most useful for play-in and playoff games.",
    )
    parser.add_argument(
        "--verbose",
        action="store_true",
        help="Print the resolved video URL for every clip (useful for diagnosing "
             "placeholder issues and inspecting what the API is returning).",
    )

    args = parser.parse_args()

    game_id = args.game_id
    output_path = Path(args.output or f"{game_id}_condensed.mp4")
    clips_dir = Path(args.clips_dir or f"clips_{game_id}")
    clips_dir.mkdir(parents=True, exist_ok=True)
    quality_key = QUALITY_KEY[args.quality]
    min_clip_bytes = (
        args.min_clip_kb * 1024
        if args.min_clip_kb is not None
        else _MIN_CLIP_BYTES_DEFAULT[args.quality]
    )

    if not args.no_concat:
        check_ffmpeg()

    # Seed the shared session with nba.com cookies before any stats API calls
    print("       Seeding session with nba.com cookies ...")
    _get_session()

    # ------------------------------------------------------------------
    # Step 1: fetch play-by-play
    # ------------------------------------------------------------------
    print(f"[1/3] Fetching play-by-play for game {game_id} ...")
    try:
        plays = get_playbyplay(game_id, force_stats=args.use_stats_pbp)
    except requests.HTTPError as exc:
        print(f"ERROR fetching play-by-play: {exc}", file=sys.stderr)
        sys.exit(1)

    plays = apply_filters(plays, args)

    if not args.no_dedup:
        plays, n_removed = dedup_plays(plays, window_secs=args.dedup_window)
        if n_removed:
            print(f"        Deduplication: {n_removed} overlapping plays removed "
                  f"({len(plays)} unique moments remaining).")

    # Build a summary of which filters are active for display
    _active: list[str] = []
    if args.filter != "all":
        _active.append(f"filter={args.filter}")
    for _name, _val in [
        ("period", args.period),
        ("last_minutes", args.last_minutes),
        ("team", args.team),
        ("player", args.player),
        ("sub_type", args.sub_type),
        ("area", args.area),
        ("qualifier", args.qualifier),
        ("max_margin", args.max_margin),
        ("min_distance", args.min_distance),
        ("max_distance", args.max_distance),
    ]:
        if _val is not None:
            _active.append(f"{_name}={_val}")
    _filter_summary = ", ".join(_active) if _active else "none"
    print(f"        {len(plays)} plays after filters ({_filter_summary})")

    # ------------------------------------------------------------------
    # Step 2: parallel API lookups then parallel video downloads
    # ------------------------------------------------------------------
    print(f"[2/3] Downloading clips (quality={args.quality}, workers={args.workers}) ...")

    # --- Phase 2a: resolve video URLs in parallel ---
    # Each worker thread uses its own seeded session (stats.nba.com rejects
    # concurrent use of a single session).
    print(f"      Phase 2a: resolving video URLs ...")

    _print_lock = threading.Lock()

    def _log(*parts: object) -> None:
        with _print_lock:
            print(*parts)

    def _resolve(play: dict) -> tuple[dict, str | None]:
        """Return (play, video_url) or (play, None) if no clip exists."""
        event_id: int = play.get("EVENTNUM") or 0
        if not event_id:
            return play, None
        try:
            urls = get_video_urls(game_id, event_id)
            if args.delay:
                time.sleep(args.delay)
        except Exception:
            return play, None
        if not urls:
            return play, None
        video_url = (
            urls.get(quality_key)
            or urls.get("lurl")
            or urls.get("murl")
            or urls.get("surl")
        )
        return play, video_url

    def _fmt_url(url: str) -> str:
        """Trim URL for display: show only the last path component."""
        return url.split("/")[-1] if "/" in url else url

    # Plays that are already cached skip the API entirely
    to_resolve: list[dict] = []
    cached: list[Path] = []
    for play in plays:
        event_id: int = play.get("EVENTNUM") or 0
        if not event_id:
            continue
        clip_path = clips_dir / f"{event_id:05d}.mp4"
        if clip_path.exists() and clip_path.stat().st_size >= min_clip_bytes:
            cached.append(clip_path)
        else:
            to_resolve.append(play)

    if cached:
        _log(f"      {len(cached)} clips already cached, skipping API lookup.")

    # Map event_id -> video_url for plays that need downloading
    url_map: dict[int, str] = {}
    resolve_errors = 0
    total = len(to_resolve)
    completed_count = 0

    with ThreadPoolExecutor(max_workers=args.workers) as pool:
        futures = {pool.submit(_resolve, p): p for p in to_resolve}
        for fut in as_completed(futures):
            play, video_url = fut.result()
            completed_count += 1
            event_id = play.get("EVENTNUM") or 0
            period = play.get("PERIOD", "?")
            clock = play.get("PCTIMESTRING", "?")
            prefix = f"  [{completed_count:>4}/{total}] P{period} {clock:>5}  Ev#{event_id}"
            if video_url:
                url_map[event_id] = video_url
                url_hint = f"  → {_fmt_url(video_url)}" if args.verbose else ""
                _log(f"{prefix}  OK{url_hint}")
            else:
                resolve_errors += 1
                _log(f"{prefix}  no video")

    _log(f"      URLs resolved: {len(url_map)}  |  No video / errors: {resolve_errors}")

    # --- URL dedup: same MP4 served for multiple events (e.g. end-of-period
    # cluster where the NBA API returns identical URLs for several events at
    # the same clock value). Keep only the first event_id seen per URL.
    seen_urls: set[str] = set()
    deduped_url_map: dict[int, str] = {}
    for eid, vurl in url_map.items():
        if vurl not in seen_urls:
            seen_urls.add(vurl)
            deduped_url_map[eid] = vurl
    url_dedup_removed = len(url_map) - len(deduped_url_map)
    if url_dedup_removed:
        _log(f"      URL dedup: {url_dedup_removed} duplicate clip(s) removed "
             f"({len(deduped_url_map)} unique URLs remaining).")
    url_map = deduped_url_map

    # --- Phase 2b: download video files in parallel ---
    # Cap concurrent video downloads at 2.  The NBA CDN sometimes serves a
    # 'Video not available' placeholder MP4 when a clip is not yet published.
    # No auth cookies are needed — sending nba.com cookies cross-domain triggers
    # Akamai bot detection and makes the problem worse.
    _VIDEO_SEMAPHORE = threading.Semaphore(2)
    print(f"      Phase 2b: downloading {len(url_map)} clips ...")

    downloaded: list[Path] = list(cached)
    download_errors = 0
    placeholder_count = 0
    dl_count = 0
    dl_total = len(url_map)

    # Shared placeholder fingerprints.  Once one placeholder is identified,
    # subsequent workers can detect the same file via HEAD (cheap) rather than
    # downloading the full ~30 MB each time.
    _known_placeholder_digests: set[str] = set()   # MD5 hashes
    _known_placeholder_bytes: set[int] = set()     # exact file sizes in bytes
    _known_placeholder_lock = threading.Lock()     # guards both sets

    def _download(item: tuple[int, str]) -> tuple[int, Path | None, str, str, str]:
        """Download one clip. Returns (event_id, path_or_None, error_msg, video_url, md5).

        Strategy:
          1. If the placeholder file-size is already known (from an earlier result),
             do a cheap HEAD request first — skip the 30 MB download entirely if the
             Content-Length matches the placeholder.
          2. Otherwise download the full file and verify via MD5 against the shared
             _known_placeholder_digests set.  On confirmation, record the byte-size
             so all subsequent clips can use the fast HEAD path.
          3. Retry up to 2 times with exponential back-off in case the NBA CDN
             publishes the clip between attempts.
        """
        event_id, video_url = item
        clip_path = clips_dir / f"{event_id:05d}.mp4"
        max_dl_attempts = 3
        for dl_attempt in range(1, max_dl_attempts + 1):
            try:
                # --- Fast HEAD pre-check (only when placeholder size is known) ---
                with _known_placeholder_lock:
                    ph_bytes = frozenset(_known_placeholder_bytes)
                if ph_bytes:
                    try:
                        head = requests.head(video_url, headers=VIDEO_HEADERS,
                                             timeout=10)
                        content_len = int(head.headers.get("Content-Length", 0))
                        if content_len in ph_bytes:
                            if dl_attempt < max_dl_attempts:
                                wait = 2 ** dl_attempt
                                _log(f"      Ev#{event_id}: not yet published "
                                     f"(HEAD {content_len//1024} KB, attempt "
                                     f"{dl_attempt}/{max_dl_attempts}), "
                                     f"retrying in {wait}s ...")
                                time.sleep(wait)
                                continue
                            return event_id, None, (
                                f"SKIP: video not yet published — "
                                f"NBA CDN returns {content_len//1024} KB placeholder"
                            ), video_url, ""
                    except Exception:
                        pass  # HEAD failed; fall through to full download

                # --- Full download ---
                with _VIDEO_SEMAPHORE:
                    download_clip(video_url, clip_path)
                size = clip_path.stat().st_size
                if size < min_clip_bytes:
                    clip_path.unlink()
                    if dl_attempt < max_dl_attempts:
                        time.sleep(2 ** dl_attempt)
                        continue
                    return event_id, None, (
                        f"SKIP: tiny clip "
                        f"({size // 1024} KB < {min_clip_bytes // 1024} KB min)"
                    ), video_url, ""
                md5 = hashlib.md5(clip_path.read_bytes()).hexdigest()
                with _known_placeholder_lock:
                    is_placeholder = md5 in _known_placeholder_digests
                if is_placeholder:
                    # Record size so future workers can use the fast HEAD path.
                    with _known_placeholder_lock:
                        _known_placeholder_bytes.add(size)
                    clip_path.unlink()
                    if dl_attempt < max_dl_attempts:
                        wait = 2 ** dl_attempt
                        _log(f"      Ev#{event_id}: placeholder detected "
                             f"(attempt {dl_attempt}/{max_dl_attempts}), "
                             f"retrying in {wait}s ...")
                        time.sleep(wait)
                        continue
                    return event_id, None, (
                        f"SKIP: video not yet published — "
                        f"placeholder after {max_dl_attempts} attempt(s)"
                    ), video_url, md5
                return event_id, clip_path, "", video_url, md5
            except Exception as exc:
                if clip_path.exists():
                    clip_path.unlink()
                if dl_attempt < max_dl_attempts:
                    time.sleep(2 ** dl_attempt)
                    continue
                return event_id, None, str(exc), video_url, ""
        # Unreachable — every loop path returns or continues — but satisfies the
        # type-checker which can't see that range(1, max_dl_attempts+1) is non-empty.
        return event_id, None, "SKIP: unreachable fallback", video_url, ""  # pragma: no cover

    # hash → list of (event_id, path) — end-of-batch sweep catches any
    # placeholders whose digest wasn't yet known when they downloaded.
    hash_map: dict[str, list[tuple[int, Path]]] = {}

    with ThreadPoolExecutor(max_workers=args.workers) as pool:
        futures_dl = {pool.submit(_download, item): item for item in url_map.items()}
        for fut in as_completed(futures_dl):
            event_id, clip_path, err, video_url, md5 = fut.result()
            dl_count += 1
            play_meta = next(
                (p for p in plays if p.get("EVENTNUM") == event_id), {}
            )
            period = play_meta.get("PERIOD", "?")
            clock = play_meta.get("PCTIMESTRING", "?")
            desc = play_description(play_meta)
            prefix = f"  [{dl_count:>4}/{dl_total}] P{period} {clock:>5}  Ev#{event_id}"
            if clip_path:
                size_kb = clip_path.stat().st_size // 1024
                _log(f"{prefix}  {size_kb:>5} KB  {desc[:55]}")
                if args.verbose:
                    _log(f"           URL: {video_url}")
                downloaded.append(clip_path)
                if md5:
                    bucket = hash_map.setdefault(md5, [])
                    bucket.append((event_id, clip_path))
                    # As soon as 2 clips share a digest, it must be the
                    # placeholder — publish it so in-flight workers can use
                    # the fast HEAD path on retries.
                    if len(bucket) == 2:
                        with _known_placeholder_lock:
                            _known_placeholder_digests.add(md5)
                            _known_placeholder_bytes.add(
                                clip_path.stat().st_size
                            )
            elif err.startswith("SKIP:"):
                _log(f"{prefix}  {err}")
                if args.verbose:
                    _log(f"           URL: {video_url}")
                placeholder_count += 1
            else:
                _log(f"{prefix}  ERROR: {err[:60]}")
                download_errors += 1

    # --- End-of-batch hash sweep ---
    # Purge any placeholders whose digest was matched by the main loop above
    # (they were added to hash_map but the _download worker finished before
    # the duplicate was spotted, so couldn't retry).
    dup_hashes = {h: paths for h, paths in hash_map.items() if len(paths) > 1}
    if dup_hashes:
        dup_paths: set[Path] = set()
        for paths in dup_hashes.values():
            for _, p in paths:
                dup_paths.add(p)
        for p in dup_paths:
            if p.exists():
                p.unlink()
        placeholder_count += len(dup_paths)
        downloaded = [p for p in downloaded if p not in dup_paths]
        n_hashes = len(dup_hashes)
        print(
            f"\n  WARNING: {len(dup_paths)} clip(s) were identical 'Video not available' "
            f"placeholders from the NBA CDN.\n"
            f"  The NBA has not yet published these specific clips (or they are region-restricted).\n"
            f"  Options:\n"
            f"    • Wait a few hours and re-run (clips typically appear within 24h of the game).\n"
            f"    • Verify the clips play on nba.com for this game/event.\n"
            f"    • Try on a different network or VPN (possible regional restriction)."
        )


    placeholder_str = f"  |  Placeholders purged: {placeholder_count}" if placeholder_count else ""
    print(
        f"\n      Downloaded: {len(downloaded)}  |  "
        f"No video: {resolve_errors}{placeholder_str}  |  Download errors: {download_errors}"
    )

    if not downloaded:
        print("No clips to concatenate. Exiting.")
        sys.exit(0)

    if args.no_concat:
        print(f"Clips saved to: {clips_dir.resolve()}")
        sys.exit(0)

    # ------------------------------------------------------------------
    # Step 3: sort clips into chronological order, then concatenate.
    #
    # Clip filenames are zero-padded EVENTNUM values (e.g. 00007.mp4).
    # Sorting by filename therefore preserves the chronological order
    # returned by get_playbyplay(), which itself is sorted by
    # (PERIOD, EVENTNUM).  Any clips that were already on disk from a
    # previous run are pulled from `downloaded` in the same order.
    # ------------------------------------------------------------------
    downloaded.sort(key=lambda p: int(p.stem))
    if args.no_compress:
        print(f"[3/3] Concatenating {len(downloaded)} clips (stream copy) → {output_path} ...")
    else:
        print(
            f"[3/3] Concatenating + compressing {len(downloaded)} clips "
            f"(preset={args.preset}, crf={args.crf}) → {output_path} ..."
        )
    try:
        concatenate_clips(
            downloaded,
            output_path,
            compress=not args.no_compress,
            crf=args.crf,
            preset=args.preset,
        )
    except (subprocess.CalledProcessError, RuntimeError) as exc:
        print(f"ERROR during concatenation: {exc}", file=sys.stderr)
        sys.exit(1)

    size_mb = output_path.stat().st_size / (1024 * 1024)
    print(f"\nDone!  {output_path.resolve()}  ({size_mb:.1f} MB)")


if __name__ == "__main__":
    main()
