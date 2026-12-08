# Archivist - by rzxu
@nightyScript(
    name="Archivist",
    author="rzxu",
    description="Archives messages, attachments, embeds, components, reactions, "
                "links, custom emojis, stickers and author profiles from a server, "
                "channel, thread or DM to local files. Read only: it never deletes, "
                "edits, sends or reacts. Running it again adds only new messages.",
    usage="Everything runs from the Archivist tab. No chat commands are registered."
)
def archivist_script():
    import asyncio
    import base64
    import collections
    import hashlib
    import json
    import logging
    import os
    import random
    import re
    import threading
    import time
    import traceback
    import uuid
    from collections import deque
    from datetime import datetime, timezone
    from pathlib import Path

    try:
        import aiohttp
    except Exception:
        aiohttp = None

    SCRIPT = "Archivist"
    VERSION = "1.47"
    PER_REQUEST = 100
    SAFE_CEILING_RPS = 8.0
    HARD_MAX_RPS = 250.0
    BATCH = 500
    DEBUG_LIMIT = 4 * 1024 * 1024
    DISCORD_EPOCH = 1420070400000
    MAX_SLICES = 24
    CRAWL_FETCHERS = 8
    MAX_FETCHERS = 40
    RATE_WINDOW = 6.0
    FALLBACK_SPEED = 250.0
    CLOUDFLARE_WAIT = 60.0
    MAX_READ_FAILURES = 5
    ACTIVE = ("starting", "running", "stopping")
    PROBLEM_STATES = ("error", "no access", "gone")
    PLAIN_TYPES = ("default", "reply", "chat_input_command", "context_menu_command")
    DOWNLOAD_TRIES = 3
    LIST_TRIES = 3
    FIND_PAUSE = 0.35
    SPAWN_TRIES = 40
    SPAWN_WAIT = 0.5
    AVATAR_SIZE = 256
    HISTORY_WAIT = 0.4
    WEBPAGE = "archive.html"
    PAGE_KINDS = {"text": "text", "news": "news", "voice": "voice", "stage_voice": "stage", "forum": "forum",
                  "media": "forum", "news_thread": "thread", "public_thread": "thread",
                  "private_thread": "thread", "private": "dm", "group": "group"}
    STICKER_CDN = "https://media.discordapp.net/stickers/%s.%s?size=160"
    MEMBER_ASKS = 10
    MEMBERS_ASKED = set()
    THREAD_LISTS = 8
    THREAD_SCAN = 500
    THREAD_FETCHES = 40
    THREADS_ASKED = set()
    THREAD_CACHE = {}
    PEEK_BYTES = 6000
    PEEK_LINES = 100
    PEEK_BUDGET = 3000000
    TEXT_FILES = (".txt", ".py", ".js", ".ts", ".json", ".md", ".log", ".cfg", ".ini", ".yml", ".yaml", ".xml",
                  ".html", ".css", ".c", ".cpp", ".h", ".cs", ".java", ".lua", ".sh", ".bat", ".ps1", ".sql",
                  ".toml", ".csv", ".go", ".rs", ".php", ".rb", ".kt")
    WEB_BUSY = {"since": 0.0}
    LIVE_FLUSH = 3.0
    CUT_GAP = 2.0
    BURST = 1.0
    PROBE_AFTER = 120.0
    PACE_WINDOW = 5.0
    FLOOR_SHARE = 0.5
    MIN_RPS = 2.0
    MAX_RPS = 8.0
    CHANNEL_READERS = 4
    SETTLE = 0.5
    CUT_SHARE = 0.85
    SPLIT_LEFT = 3000
    SPLIT_SPAN = 3600000 << 22
    STATS_EVERY = 30.0
    PAGE_MESSAGES = 300000
    ARCHIVE_ITEMS = ("readable", "raw", "attachments", "avatars", "emojis", "stickers",
                     "archivist_state.json", "archivist_messages.tsv",
                     "archivist_downloads.jsonl", "archivist_debug.log",
                     "archivist_debug.log.1")
    DOWNLOAD_CHUNK = 1024 * 1024
    RATE_NOTES = ("We are being rate limited", "Global rate limit",
                  "Cloudflare rate limit")

    TITLE = {"size": "lg", "weight": "bold"}
    HEAD = {"size": "base", "weight": "medium"}
    STATUS = HEAD
    BODY = {"size": "sm", "color": "secondary"}
    ALERT = {"size": "sm", "color": "accent"}
    FOOT = BODY
    GAP_SECTION = 3
    GAP_CARD = 2
    GAP_TIGHT = 1

    PROFILE_ORDER = ["safe", "balanced", "fast", "custom"]
    PROFILES = {
        "safe": {"label": "Safe", "rps": 4.0, "readers": 4, "jitter": 0.06},
        "balanced": {"label": "Balanced", "rps": 6.0, "readers": 6, "jitter": 0.03},
        "fast": {"label": "Fast", "rps": 8.0, "readers": 8, "jitter": 0.0},
        "custom": {"label": "Custom", "rps": 8.0, "readers": 8, "jitter": 0.0},
    }

    def preset_title(key):
        if key == "custom":
            return "Custom"
        return "%s, %.0f/sec" % (PROFILES[key]["label"], PROFILES[key]["rps"])

    def start_rps():
        key = cfg.get("profile", "safe")
        if key in PROFILES and key != "custom":
            return PROFILES[key]["rps"]
        try:
            return max(0.5, min(MAX_RPS, float(cfg.get("rps", MAX_RPS))))
        except Exception:
            return MAX_RPS

    def start_readers():
        key = cfg.get("profile", "safe")
        if key in PROFILES and key != "custom":
            return PROFILES[key]["readers"]
        return cfg.get("readers", 4)

    CONTENT_KEYS = [
        ("messages", "Messages", True),
        ("attachments", "Attachments", True),
        ("embeds", "Embeds", True),
        ("components", "Components", True),
        ("reactions", "Reactions", False),
        ("links", "Links", True),
        ("emojis", "Custom emojis", True),
        ("stickers", "Stickers", False),
        ("authors", "People", True),
    ]
    CONTENT_TIPS = {}

    URL_RE = re.compile(r"https?://[^\s<>\"'\)\]]+")
    EMOJI_RE = re.compile(r"<(a?):([A-Za-z0-9_~]+):(\d+)>")
    UNSAFE_NAME_RE = re.compile(r"[^A-Za-z0-9._-]")

    ROOT = Path(getScriptsPath())
    DEFAULT_OUT = ROOT / "scriptData" / "archivist"
    CONFIG_FILE = ROOT / "json" / "archivist_config.json"

    for folder in (DEFAULT_OUT, CONFIG_FILE.parent):
        try:
            folder.mkdir(parents=True, exist_ok=True)
        except Exception:
            pass

    RUNTIME_KEY = "_archivist_runtime"
    previous_runtime = getattr(bot, RUNTIME_KEY, None)
    if not isinstance(previous_runtime, dict):
        previous_runtime = {}
    GENERATION = int(previous_runtime.get("generation", 0)) + 1
    PREVIOUS_JOB = previous_runtime.get("job")
    runtime = {"generation": GENERATION, "closed": False, "job": None}
    previous_runtime["closed"] = True
    setattr(bot, RUNTIME_KEY, runtime)
    if previous_runtime.get("rate_watch") is not None:
        logging.getLogger("discord.http").removeHandler(previous_runtime["rate_watch"])
    if PREVIOUS_JOB is not None:
        PREVIOUS_JOB.cancel = True
        PREVIOUS_JOB.pause_requested = False
        if PREVIOUS_JOB.status in ACTIVE:
            PREVIOUS_JOB.status = "stopping"

    def stale():
        return runtime["closed"]

    def log(message, type_="INFO"):
        try:
            print("%s | %s" % (SCRIPT, message), type_=type_)
        except Exception:
            pass

    def toast_text(value):
        return (str(value).replace("\\", "/").replace("'", "\u2019").replace('"', "\u201d")
                .replace("\n", " "))

    def notify(title, description, kind="INFO"):
        if stale():
            return
        dlog("toast %s: %s" % (kind, description))
        try:
            tab.toast(toast_text(title), toast_text(description), kind)
        except Exception:
            pass

    def now_iso():
        return datetime.now(timezone.utc).isoformat(timespec="seconds")

    class RateWatch(logging.Handler):

        def emit(self, record):
            try:
                job = runtime["job"]
                note = str(record.msg)
                if job is None or job.status not in ACTIVE or "erroring" in note:
                    return
                if not note.startswith(RATE_NOTES):
                    return
                args = record.args if isinstance(record.args, tuple) else ()
                if note.startswith(RATE_NOTES[0]) and "/messages" not in str(args):
                    return
                numbers = [a for a in args if isinstance(a, (int, float))]
                wait = numbers[-1] if numbers else 1.0
                if note.startswith(RATE_NOTES[2]):
                    wait = max(wait, CLOUDFLARE_WAIT)
                cut = job.gov.penalise(wait)
                dlog("throttled: %s | pace %.1f, limiter %.1f, settled at %.1f of %.0f requests/sec, %s"
                     % (record.getMessage()[:200], job.gov.last_pace, job.gov.rps, job.gov.ceiling,
                        job.gov.base_rps, "slowed down" if cut else "kept the speed"))
            except Exception:
                pass

    runtime["rate_watch"] = RateWatch()
    http_log = logging.getLogger("discord.http")
    http_log.addHandler(runtime["rate_watch"])
    if not http_log.isEnabledFor(logging.WARNING):
        http_log.setLevel(logging.WARNING)

    debug_queue = deque()
    debug_on = {"value": False}
    debug_file = {"path": str(ROOT / "scriptData" / "archivist_debug.log")}
    debug_wake = threading.Event()

    def dlog(message):
        if not debug_on["value"]:
            return
        try:
            debug_queue.append("%s | gen %d | %s"
                               % (datetime.now().strftime("%Y-%m-%d %H:%M:%S.%f")[:-3],
                                  GENERATION, message))
            debug_wake.set()
        except Exception:
            pass

    def debug_writer():
        while True:
            debug_wake.wait(1.0)
            debug_wake.clear()
            lines = []
            while debug_queue:
                try:
                    lines.append(debug_queue.popleft())
                except IndexError:
                    break
            if not lines:
                if stale():
                    return
                continue
            target = debug_file["path"]
            try:
                folder = os.path.dirname(target)
                if folder and not os.path.isdir(folder):
                    os.makedirs(folder, exist_ok=True)
                if os.path.exists(target) and os.path.getsize(target) > DEBUG_LIMIT:
                    os.replace(target, target + ".1")
                handle = open(target, "a", encoding="utf-8")
                try:
                    handle.write("\n".join(lines) + "\n")
                finally:
                    handle.close()
            except Exception:
                pass

    threading.Thread(target=debug_writer, name="archivist-debug", daemon=True).start()

    def describe(value):
        try:
            shown = repr(value)
        except Exception:
            shown = "<unrepresentable>"
        if len(shown) > 80:
            shown = shown[:77] + "..."
        return "%s:%s" % (type(value).__name__, shown)

    def thread_note():
        try:
            asyncio.get_running_loop()
            loop_note = "loop-running"
        except RuntimeError:
            loop_note = "no-loop"
        except Exception:
            loop_note = "loop-unknown"
        return "%s/%s" % (threading.current_thread().name, loop_note)

    def peek(element):
        if element is None:
            return "-"
        for name in ("checked", "value", "selected_items"):
            try:
                if name in element._data:
                    return "%s=%r" % (name, getattr(element, name))
            except Exception:
                pass
        for name in ("checked", "value", "selected_items"):
            found = getattr(element, name, None)
            if found is not None:
                return "%s=%r" % (name, found)
        return "-"

    def guarded(name, func, element=None):
        def wrapper(*args):
            if stale():
                dlog("%s skipped, generation %d superseded" % (name, GENERATION))
                return None
            started = time.monotonic()
            before = peek(element)
            shown = ", ".join(describe(a) for a in args) or "none"
            try:
                result = func(*args)
                dlog("%s ok on %s in %.1fms | args %s | %s -> %s"
                     % (name, thread_note(), (time.monotonic() - started) * 1000.0,
                        shown, before, peek(element)))
                return result
            except Exception:
                dlog("%s RAISED on %s after %.1fms | args %s | %s\n%s"
                     % (name, thread_note(), (time.monotonic() - started) * 1000.0,
                        shown, before, traceback.format_exc()))
                log("%s failed, see archivist_debug.log" % name, type_="ERROR")
                return None
        wrapper.__name__ = "archivist_" + re.sub(r"[^a-z0-9]+", "_", name.lower()).strip("_")
        return wrapper

    def put(element, attribute, value):
        if element is None or stale():
            return False
        try:
            if getattr(element, attribute, None) == value:
                return False
        except Exception:
            pass
        try:
            setattr(element, attribute, value)
            return True
        except Exception:
            return False

    def force(element, attribute, value):
        if stale():
            return False
        try:
            setattr(element, attribute, value)
            return True
        except Exception:
            return False

    def text(parent, content, style=None, **extra):
        options = dict(style if style is not None else BODY)
        options.update(extra)
        return parent.create_ui_element(UI.Text, content=content, **options)

    async def run_in_thread(func, *args, **kwargs):
        loop = asyncio.get_running_loop()
        return await loop.run_in_executor(None, lambda: func(*args, **kwargs))

    def spawn(coro, tries=0):
        try:
            running = asyncio.get_running_loop()
        except Exception:
            running = None
        if running is not None:
            return running.create_task(coro)
        loop = getattr(bot, "loop", None)
        try:
            usable = callable(getattr(loop, "call_soon_threadsafe", None)) and not loop.is_closed()
        except Exception:
            usable = False
        if not usable:
            if tries < SPAWN_TRIES and not stale():
                retry = threading.Timer(SPAWN_WAIT, spawn, (coro, tries + 1))
                retry.daemon = True
                retry.start()
                return None
            try:
                coro.close()
            except Exception:
                pass
            log("no event loop available to run that", type_="ERROR")
            dlog("spawn failed, bot.loop unavailable")
            return None
        try:
            return asyncio.run_coroutine_threadsafe(coro, loop)
        except Exception:
            try:
                coro.close()
            except Exception:
                pass
            dlog("spawn failed\n%s" % traceback.format_exc())
            return None

    DEFAULT_CONFIG = {
        "mode": "server",
        "guild_id": None,
        "channel_id": None,
        "dm_id": None,
        "people": "",
        "profile": "safe",
        "rps": 15.0,
        "readers": 4,
        "per_channel_limit": 0,
        "download_files": False,
        "download_avatars": False,
        "diagnostics": False,
        "raw_output": False,
        "observed_rate": 0.0,
        "output_dir": "",
        "skipped": {},
        "folds": {},
        "local_times": False,
        "finish_sound": False,
        "live_capture": False,
        "learned_rps": 0.0,
        "folders": {},
        "observed_files": {},
        "content": dict((key, default) for key, _, default in CONTENT_KEYS),
    }

    def load_config():
        config = json.loads(json.dumps(DEFAULT_CONFIG))
        try:
            if CONFIG_FILE.exists():
                stored = json.loads(CONFIG_FILE.read_text(encoding="utf-8-sig"))
                for key, value in stored.items():
                    if key == "content" and isinstance(value, dict):
                        for inner, flag in value.items():
                            if inner in config["content"]:
                                config["content"][inner] = bool(flag)
                    elif key in config:
                        config[key] = value
        except Exception as exc:
            log("settings unreadable, using defaults: %s" % exc, type_="ERROR")
        return config

    cfg = load_config()
    debug_on["value"] = bool(cfg.get("diagnostics", False))

    save_wake = threading.Event()

    def retry_locked(action):
        for attempt in range(5):
            try:
                return action()
            except PermissionError:
                if attempt == 4:
                    raise
                time.sleep(0.1 * (attempt + 1))

    def write_replace(path, payload):
        path = Path(path)
        tmp = path.with_name("%s.%s.tmp" % (path.name, uuid.uuid4().hex))
        try:
            tmp.write_text(payload, encoding="utf-8", errors="replace")
            retry_locked(lambda: os.replace(str(tmp), str(path)))
        except OSError:
            try:
                tmp.unlink()
            except OSError:
                pass
            raise

    def config_writer():
        while not stale():
            if not save_wake.wait(1.0):
                continue
            save_wake.clear()
            time.sleep(0.4)
            if stale():
                return
            try:
                write_replace(CONFIG_FILE, json.dumps(cfg, indent=2))
            except Exception as exc:
                dlog("config write failed: %s" % exc)

    threading.Thread(target=config_writer, name="archivist-config", daemon=True).start()

    def save_config():
        save_wake.set()

    def out_root():
        custom = str(cfg.get("output_dir", "") or "").strip().strip('"')
        if custom:
            try:
                return Path(custom).expanduser()
            except Exception:
                return DEFAULT_OUT
        return DEFAULT_OUT

    def sync_debug_path():
        debug_file["path"] = str(ROOT / "scriptData" / "archivist_debug.log")

    sync_debug_path()

    probe_seq = [0]
    probe_lock = threading.Lock()

    def next_token():
        with probe_lock:
            probe_seq[0] += 1
            return probe_seq[0]

    def ensure_out(path=None):
        target = Path(path) if path else out_root()
        target.mkdir(parents=True, exist_ok=True)
        probe = target / (".archivist_write_test_%d_%d" % (os.getpid(), next_token()))
        probe.write_text("ok", encoding="utf-8")
        try:
            probe.unlink()
        except Exception:
            pass
        return target

    def snowflake_at(milliseconds):
        return max(0, int(milliseconds) - DISCORD_EPOCH) << 22

    def millis_of(snowflake):
        return (int(snowflake) >> 22) + DISCORD_EPOCH

    SPEC = (
        ("messages", None, 7, (
            "created", "channel", "author", "reply_to", "edited", "content", "id",
            "channel_id", "guild_id", "author_id", "pinned", "attachment_count",
            "embed_count")),
        ("attachments", None, 6, (
            "filename", "size", "content_type", "file", "url", "message_id", "id",
            "channel_id", "width", "height", "sha256")),
        ("embeds", None, 2, ("message_id", "payload", "channel_id", "idx")),
        ("components", None, 3, ("message_id", "webhook_id", "payload", "channel_id")),
        ("reactions", None, 3, ("emoji", "count", "message_id", "emoji_id")),
        ("links", None, 3, ("domain", "url", "message_id", "channel_id")),
        ("stickers", None, 4, ("name", "format", "file", "id", "url")),
        ("files", None, 4, ("filename", "kind", "size", "file", "url", "sha256", "saved")),
        ("failures", None, 4, ("kind", "item", "reason", "noted")),
        ("authors", "messages", 5, (
            "name", "display_name", "bot", "messages", "id", "avatar_url", "file")),
        ("emojis", "uses", 5, (
            "name", "animated", "uses", "file", "id", "guild_id", "url")),
        ("channels", None, 6, (
            "name", "server", "kind", "saved", "finished", "id", "cursor", "started",
            "updated")),
    )

    FIELDS = dict((name, cols) for name, _, _, cols in SPEC)
    SHOW = dict((name, cols[:n]) for name, _, n, cols in SPEC)
    TALLY = dict((name, tally) for name, tally, _, _ in SPEC)
    STREAMS = tuple(name for name, tally, _, _ in SPEC
                    if tally is None and name != "channels")
    TALLIES = tuple(name for name, tally, _, _ in SPEC if tally)
    WRITTEN = STREAMS + TALLIES
    COUNTED = WRITTEN + ("channels",)
    EMPTY_ROWS = dict((name, []) for name in WRITTEN)

    FOLDER_LOCKS = {}
    FOLDER_GUARD = threading.Lock()

    def folder_lock(path):
        key = os.path.normcase(os.path.abspath(str(path)))
        with FOLDER_GUARD:
            lock = FOLDER_LOCKS.get(key)
            if lock is None:
                lock = threading.RLock()
                FOLDER_LOCKS[key] = lock
            return lock

    BREAKS = ("\r\n", "\n", "\r", "\x0b", "\x0c", "\x1c", "\x1d", "\x1e",
              "\x85", "\u2028", "\u2029")

    def clean(value):
        if value is None:
            return ""
        text_value = str(value)
        if "\t" in text_value:
            text_value = text_value.replace("\t", " ")
        for mark in BREAKS:
            if mark in text_value:
                text_value = text_value.replace(mark, "\\n")
        return text_value

    def failure_key(kind, item):
        item = str(item)
        if kind in ("threads", "channel") and item.split():
            item = item.split()[-1]
        return "%s:%s" % (kind, item)

    def embed_summary(embed):
        if not isinstance(embed, dict):
            return ""
        author = embed.get("author") if isinstance(embed.get("author"), dict) else {}
        footer = embed.get("footer") if isinstance(embed.get("footer"), dict) else {}
        parts = [author.get("name"), embed.get("title"), embed.get("description")]
        for field in embed.get("fields") or []:
            if isinstance(field, dict):
                name = " ".join(str(field.get("name") or "").replace("\u200b", " ").split())
                value = " ".join(str(field.get("value") or "").replace("\u200b", " ").split())
                parts.append("%s: %s" % (name, value) if name and value else (name or value))
        parts.append(footer.get("text"))
        words = [" ".join(str(part or "").replace("\u200b", " ").replace("\\n", " ").split())
                 for part in parts]
        summary = " | ".join(word for word in words if word)
        if not summary:
            summary = str(embed.get("url") or "")
        if len(summary) > 240:
            summary = summary[:237].rstrip() + "..."
        return "(embed) %s" % summary if summary else ""

    class Buffer:

        __slots__ = tuple(WRITTEN) + ("n", "queued", "payloads")

        def __init__(self):
            self.reset()

        def reset(self):
            for name in STREAMS:
                setattr(self, name, [])
            for name in TALLIES:
                setattr(self, name, {})
            self.queued = []
            self.payloads = []
            self.n = 0

        def empty(self):
            if self.queued or self.payloads:
                return False
            for name in WRITTEN:
                if getattr(self, name):
                    return False
            return True

        def rows(self):
            out = {"queued": self.queued, "payloads": self.payloads}
            for name in STREAMS:
                out[name] = getattr(self, name)
            for name in TALLIES:
                out[name] = list(getattr(self, name).values())
            return out

    class Store:

        def __init__(self, root, raw=False, write=True):
            self.root = Path(root)
            self.raw_wanted = bool(raw)
            self.write = bool(write)
            self.lock = folder_lock(root)
            self.work = self.root / "archivist_messages.tsv"
            self.journal = self.root / "archivist_downloads.jsonl"
            self.state = {"channels": {}, "slices": {}, "counts": {}, "tops": {},
                          "filter": {}, "failures": {}, "homes": {}, "live": {}}
            for name in TALLIES:
                self.state[name] = {}
            self.dirty = False
            self.written = 0.0
            self.save_failing = False
            self.local_times = False

        def _when(self, created):
            if not self.local_times:
                return created
            try:
                return datetime.fromisoformat(created).astimezone().isoformat(timespec="seconds")
            except Exception:
                return created

        def _state_file(self):
            return self.root / "archivist_state.json"

        def _write_atomic(self, path, payload):
            write_replace(path, json.dumps(payload, ensure_ascii=False))

        def _read_state(self):
            path = self._state_file()
            if not path.exists():
                return {}
            stored = json.loads(retry_locked(
                lambda: path.read_text(encoding="utf-8-sig")))
            if not isinstance(stored, dict):
                raise ValueError("%s is not an archive state file" % path)
            return stored

        def open(self):
            with self.lock:
                readable_dir = self.root / "readable"
                readable_dir.mkdir(parents=True, exist_ok=True)
                stored = self._read_state()
                for key in self.state:
                    if isinstance(stored.get(key), dict):
                        self.state[key] = stored[key]
                if not isinstance(stored.get("failures"), dict):
                    self.state["failures"] = self._old_failures()
                    if self.state["failures"] and self.write:
                        self._write_failures()

                if self.raw_wanted and self.write:
                    (self.root / "raw").mkdir(parents=True, exist_ok=True)
            return self

        def close(self):
            if not self.write:
                return
            with self.lock:
                for step in (self._write_tallies, self._render_messages):
                    try:
                        step()
                    except Exception as exc:
                        log("could not finish the readable files: %s" % exc,
                            type_="ERROR")
                self._save_state(force=True)

        def _save_state(self, force=False):
            if not (self.dirty or force):
                return
            if not force and (time.monotonic() - self.written) < 3.0:
                return
            try:
                self._write_atomic(self._state_file(), self.state)
            except OSError as exc:
                self.dirty = True
                if not self.save_failing:
                    self.save_failing = True
                    log("could not save resume state, will retry: %s" % exc,
                        type_="ERROR")
                return
            self.save_failing = False
            self.dirty = False
            self.written = time.monotonic()

        def _write_tallies(self):
            for name in TALLIES + ("channels",):
                rows = self.state.get(name) or {}
                if not rows:
                    continue
                fields = FIELDS[name]
                pick = [fields.index(c) for c in SHOW[name]]
                try:
                    table = [list(SHOW[name])]
                    table.extend([clean(row[i]) for i in pick] for row in rows.values())
                    widths = [min(40, max(len(line[col]) for line in table))
                              for col in range(len(pick))]
                    body = ["  ".join(cell.ljust(width)
                                      for cell, width in zip(line, widths)).rstrip()
                            for line in table]
                    write_replace(self.root / "readable" / ("%s.txt" % name),
                                  "\n".join(body) + "\n")
                except Exception:
                    pass
                if not self.raw_wanted:
                    continue
                try:
                    dumps = json.dumps
                    lines = [dumps(dict(zip(fields, row)), ensure_ascii=False)
                             for row in rows.values()]
                    write_replace(self.root / "raw" / ("%s.jsonl" % name),
                                  "\n".join(lines) + "\n")
                except Exception:
                    pass

        def _old_failures(self):
            path = self.root / "readable" / "failures.txt"
            found = {}
            if not path.exists():
                return found
            try:
                lines = path.read_text(encoding="utf-8", errors="replace").splitlines()
            except OSError:
                return found
            for line in lines:
                bits = line.split("\t")
                if len(bits) < 4 or bits[:2] == ["kind", "item"]:
                    continue
                found[failure_key(bits[0], bits[1])] = bits[:4]
            return found

        def _note_failures(self, batch, resolved):
            target = self.state.setdefault("failures", {})
            for key in resolved:
                target.pop(str(key), None)
            for row in batch:
                row = [clean(value) for value in list(row)[:4]]
                target[failure_key(row[0], row[1])] = row
            self.state["counts"]["failures"] = len(target)
            self.dirty = True
            self._write_failures()

        def _write_failures(self):
            path = self.root / "readable" / "failures.txt"
            rows = sorted((self.state.get("failures") or {}).values(),
                          key=lambda r: (str(r[3]), str(r[0]), str(r[1])))
            if not rows:
                if path.exists():
                    try:
                        path.unlink()
                    except OSError:
                        pass
                return
            table = [["noted", "kind", "item", "reason"]]
            for kind, item, reason, noted in rows:
                when = self._when(str(noted)).replace("T", " ")[:16]
                item = str(item)
                if len(item) > 60:
                    item = item[:57] + "..."
                table.append([when, str(kind), item, str(reason)])
            widths = [max(len(line[col]) for line in table) for col in range(3)]
            body = ["  ".join(cell.ljust(widths[col]) for col, cell in enumerate(line[:3]))
                    + "  " + line[3] for line in table]
            write_replace(path, "\n".join(body) + "\n")

        def _embed_text(self, wanted):
            path = self.root / "readable" / "embeds.txt"
            found = {}
            if not wanted or not path.exists():
                return found
            handle = open(str(path), "r", encoding="utf-8", errors="replace")
            try:
                for line in handle:
                    bits = line.rstrip("\n").split("\t")
                    if len(bits) < 2 or bits[0] not in wanted or bits[0] in found:
                        continue
                    try:
                        summary = embed_summary(json.loads(bits[1]))
                    except ValueError:
                        continue
                    if summary:
                        found[bits[0]] = summary
            finally:
                handle.close()
            return found

        def _layout_text(self, wanted):
            path = self.root / "readable" / "components.txt"
            found = {}
            if not wanted or not path.exists():
                return found
            handle = open(str(path), "r", encoding="utf-8")
            try:
                for line in handle:
                    bits = line.rstrip("\n").split("\t")
                    if len(bits) < 3 or bits[0] not in wanted:
                        continue
                    texts = []
                    try:
                        walk_components(json.loads(bits[2]), texts, [])
                    except ValueError:
                        continue
                    if texts:
                        found[bits[0]] = clean("\n".join(texts))
            finally:
                handle.close()
            return found

        def _headings(self, rows):
            channels = self.state["channels"]
            owners = {}
            for cid, row in channels.items():
                owners.setdefault(row[0], []).append(cid)
            first_label = {}
            owner_of = {}
            for parts in rows:
                owner = parts[8] if len(parts) == 9 and parts[8] else None
                if owner is None:
                    named = owners.get(parts[1], [])
                    owner = named[0] if len(named) == 1 else parts[1]
                owner_of[parts[6]] = owner
                first_label.setdefault(owner, parts[1])
            titles = {}
            for owner, label in first_label.items():
                row = channels.get(owner)
                title = label
                if row:
                    title = "%s / %s" % (row[1], row[0]) if row[1] else row[0]
                titles[owner] = title
            used = {}
            for title in titles.values():
                used[title] = used.get(title, 0) + 1
            for owner, title in titles.items():
                if used[title] > 1:
                    titles[owner] = "%s (%s)" % (title, owner)
            return dict((mid, titles[owner]) for mid, owner in owner_of.items())

        def _render_messages(self):
            if not self.work.exists():
                return
            found = {}
            handle = open(str(self.work), "r", encoding="utf-8")
            try:
                for line in handle:
                    parts = line.rstrip("\n").split("\t")
                    if len(parts) not in (8, 9):
                        continue
                    kept = found.get(parts[6])
                    if kept is None or len(parts) > len(kept):
                        found[parts[6]] = parts
            finally:
                handle.close()
            if not found:
                return
            rows = list(found.values())
            recovered = self._layout_text(set(r[6] for r in rows if not r[5]))
            described = self._embed_text(set(r[6] for r in rows if not r[5]) - set(recovered))
            headings = self._headings(rows)
            rows.sort(key=lambda r: (headings[r[6]], r[0], r[6]))
            width = min(18, max(len(r[2]) for r in rows))
            out = []
            channel = None
            day = None
            for parts in rows:
                created, _, author, reply, edited, body, mid, files = parts[:8]
                created = self._when(created)
                chan = headings[mid]
                if chan != channel:
                    channel = chan
                    day = None
                    out.append("")
                    out.append(chan)
                    out.append("-" * max(8, len(chan)))
                stamp, _, clock = created.partition("T")
                if stamp != day:
                    day = stamp
                    out.append("")
                    out.append(stamp)
                if not body:
                    body = recovered.get(mid, "") or described.get(mid, "")
                if not body:
                    count = 0
                    try:
                        count = int(files or 0)
                    except Exception:
                        count = 0
                    body = ("(%d file%s)" % (count, "" if count == 1 else "s")
                            if count else "(no text)")
                if reply:
                    body = "re: " + body
                if edited:
                    body += "  (edited)"
                out.append("%s  %-*s  %s" % (clock[:5], width,
                                             author[:width], body))
            write_replace(self.root / "readable" / "messages.txt",
                          "\n".join(out).lstrip("\n") + "\n")

        def flush(self, rows):
            with self.lock:
                if rows.get("queued"):
                    self._append(self.journal, None,
                                 "".join(json.dumps(list(item)) + "\n"
                                         for item in rows["queued"]))
                if rows.get("payloads") and self.raw_wanted:
                    self._append(self.root / "raw" / "discord.jsonl", None,
                                 "".join(line + "\n" for line in rows["payloads"]))
                if rows.get("failures") or rows.get("resolved"):
                    self._note_failures(rows.get("failures") or (), rows.get("resolved") or ())
                for name in STREAMS:
                    batch = rows.get(name)
                    if not batch or name == "failures":
                        continue
                    self._emit(name, batch)
                    self.state["counts"][name] = (
                        self.state["counts"].get(name, 0) + len(batch))
                for name in TALLIES:
                    batch = rows.get(name)
                    if not batch:
                        continue
                    fields = FIELDS[name]
                    tally = fields.index(TALLY[name])
                    key = fields.index("id")
                    target = self.state[name]
                    for row in batch:
                        ident = str(row[key])
                        seen = target.get(ident)
                        if seen is None:
                            target[ident] = list(row)
                        else:
                            seen[tally] = (seen[tally] or 0) + (row[tally] or 0)
                    self.state["counts"][name] = len(target)
                    self.dirty = True
                self._save_state()

        def _append(self, path, header, body):
            fresh = not path.exists() or path.stat().st_size == 0
            handle = retry_locked(lambda: open(str(path), "a", encoding="utf-8",
                                                   errors="replace"))
            try:
                if fresh and header:
                    handle.write(header + "\n")
                handle.write(body)
            finally:
                handle.close()

        def _emit(self, name, batch):
            fields = FIELDS[name]
            if name == "messages":
                pick = [fields.index(c) for c in
                        ("created", "channel", "author", "reply_to", "edited",
                         "content", "id", "attachment_count", "channel_id")]
                self._append(self.work, None,
                             "".join("\t".join(clean(row[i]) for i in pick) + "\n"
                                     for row in batch))
            else:
                pick = [fields.index(c) for c in SHOW[name]]
                self._append(
                    self.root / "readable" / ("%s.txt" % name),
                    "\t".join(SHOW[name]),
                    "".join("\t".join(clean(row[i]) for i in pick) + "\n"
                            for row in batch))
            if not self.raw_wanted:
                return
            dumps = json.dumps
            self._append(
                self.root / "raw" / ("%s.jsonl" % name), None,
                "".join(dumps(dict(zip(fields, row)), ensure_ascii=False) + "\n"
                        for row in batch))

        def mark_channel(self, row, home=None):
            fields = FIELDS["channels"]
            record = dict(zip(fields, row))
            with self.lock:
                if home:
                    self.state.setdefault("homes", {})[str(record["id"])] = home
                self.state["channels"][str(record["id"])] = list(row)
                self.state["channels"][str(record["id"])][3] = int(
                    record.get("saved") or 0)
                self.state["counts"]["channels"] = len(self.state["channels"])
                self.dirty = True
                self._save_state(force=True)

        def channel_state(self, cid):
            row = self.state["channels"].get(str(cid))
            if not row:
                return None
            fields = FIELDS["channels"]
            record = dict(zip(fields, row))
            return (record.get("cursor"), record.get("saved", 0),
                    record.get("finished", 0))

        def mark_slices(self, rows):
            with self.lock:
                for row in rows:
                    key = "%s:%s" % (row[0], row[1])
                    row = list(row)
                    old = self.state["slices"].get(key)
                    if old and old[2] and row[2] is not None and old[2] > row[2]:
                        row[2] = old[2]
                    self.state["slices"][key] = row
                self.dirty = True
                self._save_state(force=True)

        def split_slice(self, cid, idx, mid):
            prefix = "%s:" % cid
            with self.lock:
                row = self.state["slices"].get("%s:%s" % (cid, idx))
                if not row or row[6] or (row[4] is not None and int(row[4]) <= mid):
                    return None
                if int(row[2] or 0) >= mid:
                    return None
                new = 1 + max(int(key[len(prefix):]) for key in self.state["slices"]
                              if key.startswith(prefix))
                self.state["slices"]["%s:%s" % (cid, new)] = [cid, new, row[2], mid, mid, 0, 0]
                row[2] = mid
                self.dirty = True
                return new

        def slices_of(self, cid):
            prefix = "%s:" % cid
            with self.lock:
                return [list(row) for key, row in self.state["slices"].items()
                        if key.startswith(prefix)]

        def slice_state(self, cid, idx):
            row = self.state["slices"].get("%s:%s" % (cid, idx))
            if not row:
                return None
            return (row[4], row[5], row[6])

        def people_differ(self, wanted):
            with self.lock:
                return (bool(self.state["channels"])
                        and self.state["filter"].get("people", []) != sorted(wanted))

        def claim_people(self, wanted):
            with self.lock:
                if self.people_differ(wanted):
                    raise ValueError("this folder was archived with a different "
                                     "Only from list, change the list or the folder")
                self.state["filter"]["people"] = sorted(wanted)
                self.dirty = True
                self._save_state(force=True)

        def archived_ids(self):
            with self.lock:
                return set(self.state["channels"])

        def content_differs(self, content):
            with self.lock:
                stored = self.state["filter"].get("content")
                return (bool(self.state["channels"]) and stored is not None
                        and stored != content)

        def note_content(self, content):
            with self.lock:
                self.state["filter"]["content"] = content
                self.dirty = True
                self._save_state(force=True)

        def note_live(self, pairs):
            with self.lock:
                live = self.state.setdefault("live", {})
                for cid, mid in pairs:
                    live.setdefault(str(cid), []).append(int(mid))
                self.dirty = True
                self._save_state(force=True)

        def live_ids(self):
            with self.lock:
                live = self.state.get("live") or {}
                tops = self.state["tops"]
                channels = self.state["channels"]
                kept = {}
                for cid, ids in live.items():
                    row = channels.get(cid)
                    finished = isinstance(row, list) and len(row) > 4 and bool(row[4])
                    top = int(tops.get(cid) or 0)
                    left = sorted(set(int(i) for i in ids if not (finished and int(i) <= top)))
                    if left:
                        kept[cid] = left
                if kept != live:
                    self.state["live"] = kept
                    self.dirty = True
                    self._save_state(force=True)
                return dict((int(k), set(v)) for k, v in kept.items())

        def note_top(self, cid, mid):
            with self.lock:
                if mid > (self.state["tops"].get(str(cid)) or 0):
                    self.state["tops"][str(cid)] = mid
                    self.dirty = True

        def fill_tops(self):
            with self.lock:
                tops = self.state["tops"]
                channels = self.state["channels"]
                missing = set(cid for cid, row in channels.items()
                              if row[4] and cid not in tops)
                if not missing or not self.work.exists():
                    return
                owners = {}
                for cid, row in channels.items():
                    owners.setdefault(row[0], []).append(cid)
                newest = {}
                handle = open(str(self.work), "r", encoding="utf-8")
                try:
                    for line in handle:
                        parts = line.rstrip("\n").split("\t")
                        if len(parts) == 9:
                            owner = parts[8]
                        elif len(parts) == 8 and len(owners.get(parts[1], [])) == 1:
                            owner = owners[parts[1]][0]
                        else:
                            continue
                        if owner in missing and parts[6].isdigit():
                            newest[owner] = max(newest.get(owner, 0), int(parts[6]))
                finally:
                    handle.close()
                if newest:
                    tops.update(newest)
                    self.dirty = True
                    self._save_state(force=True)

        def open_update(self, cid):
            prefix = "%s:" % cid
            with self.lock:
                top = self.state["tops"].get(str(cid))
                old = [key for key in self.state["slices"] if key.startswith(prefix)]
                rows = [self.state["slices"][key] for key in old]
                low = top + 1 if top else int(cid)
                fresh = []
                if top and rows:
                    fresh.append([cid, 0, min(row[2] or 0 for row in rows), low, low,
                                  sum(row[5] or 0 for row in rows), 1])
                fresh.append([cid, len(fresh), low, None, None, 0, 0])
                for key in old:
                    del self.state["slices"][key]
                self.mark_slices(fresh)
                return fresh

        def pending_downloads(self):
            if not self.journal.exists():
                return []
            found = {}
            handle = retry_locked(
                lambda: open(str(self.journal), "r", encoding="utf-8"))
            try:
                for line in handle:
                    try:
                        item = json.loads(line)
                    except ValueError:
                        continue
                    if isinstance(item, list) and len(item) == 5:
                        found[(item[1], item[2])] = item
            finally:
                handle.close()
            return [item for item in found.values()
                    if not (self.root / item[1] / item[2]).exists()]

        def compact_downloads(self, gone):
            with self.lock:
                keep = [item for item in self.pending_downloads()
                        if (item[1], item[2]) not in gone]
                if keep:
                    write_replace(self.journal, "".join(json.dumps(item) + "\n"
                                                        for item in keep))
                else:
                    try:
                        self.journal.unlink()
                    except OSError:
                        pass
                return len(keep)

        def counts(self):
            out = dict((name, int(self.state["counts"].get(name, 0)))
                       for name in COUNTED)
            total = 0
            try:
                for entry in self.root.rglob("*"):
                    if entry.is_file():
                        total += entry.stat().st_size
            except Exception:
                pass
            out["bytes"] = total
            return out

        @staticmethod
        def present(root):
            return (Path(root) / "readable" / "messages.txt").exists()

    def set_aside_archive(folder):
        folder = Path(folder)
        target = folder / ("previous-%s" % datetime.now().strftime("%Y%m%d-%H%M%S"))
        with folder_lock(folder):
            target.mkdir()
            for name in ("readable", "raw", "archivist_state.json",
                         "archivist_messages.tsv", "archivist_downloads.jsonl"):
                item = folder / name
                if item.exists():
                    retry_locked(lambda: os.replace(str(item), str(target / name)))
        return target

    def archive_items(folder):
        folder = Path(folder)
        found = [folder / name for name in ARCHIVE_ITEMS if (folder / name).exists()]
        for pattern in ("previous-*", "archivist_*.tmp", ".archivist_write_test_*"):
            found.extend(sorted(folder.glob(pattern)))
        return found

    def recycle(paths):
        import ctypes
        from ctypes import wintypes

        class Operation(ctypes.Structure):
            _pack_ = 1 if ctypes.sizeof(ctypes.c_void_p) == 4 else 8
            _fields_ = [("hwnd", wintypes.HWND), ("wFunc", wintypes.UINT),
                        ("pFrom", ctypes.c_void_p), ("pTo", wintypes.LPCWSTR),
                        ("fFlags", ctypes.c_uint16),
                        ("fAnyOperationsAborted", wintypes.BOOL),
                        ("hNameMappings", ctypes.c_void_p),
                        ("lpszProgressTitle", wintypes.LPCWSTR)]

        names = ctypes.create_unicode_buffer(
            "\0".join(str(Path(p).resolve()) for p in paths) + "\0")
        operation = Operation(None, 3, ctypes.cast(names, ctypes.c_void_p).value, None,
                              0x4000 | 0x0400 | 0x0040 | 0x0010 | 0x0004, False, None, None)
        result = ctypes.windll.shell32.SHFileOperationW(ctypes.byref(operation))
        if result or operation.fAnyOperationsAborted:
            raise OSError("Windows did not move it to the Recycle Bin (code %s)" % result)

    def archive_summary(folder, items):
        try:
            stored = json.loads((Path(folder) / "archivist_state.json").read_text(
                encoding="utf-8-sig"))
            messages = int((stored.get("counts") or {}).get("messages", 0) or 0)
        except Exception:
            messages = 0
        size = 0
        for item in items:
            try:
                if item.is_file():
                    size += item.stat().st_size
                else:
                    size += sum(f.stat().st_size for f in item.rglob("*") if f.is_file())
            except OSError:
                pass
        return messages, size

    def store_present(root):
        try:
            return Store.present(root)
        except Exception:
            return False

    class RateGovernor:

        def __init__(self, rps, jitter=0.0, start=None):
            self.base_rps = max(0.5, min(MAX_RPS, float(rps)))
            self.floor = min(self.base_rps, MIN_RPS)
            self.bad = 0.0
            self.bad_at = 0.0
            self.hits = collections.deque()
            self.ceiling = self.base_rps
            if start:
                self.ceiling = max(self.floor, min(self.base_rps, float(start)))
            self.rps = self.ceiling
            self.min_rps = 1.0
            self.jitter = float(jitter)
            self.allowance = 1.0
            self.last = time.monotonic()
            self.since = time.monotonic()
            self.lock = None
            self.penalty_until = 0.0
            self.requests = 0
            self.throttled = 0
            self.consecutive = 0
            self.last_cut = 0.0
            self.last_pace = 0.0
            self.recent = collections.deque()
            self.calm_since = time.monotonic()
            self.halted = lambda: False

        async def bind(self):
            self.lock = asyncio.Lock()
            self.last = time.monotonic()
            self.since = self.last
            self.allowance = 1.0
            self.calm_since = self.last

        async def acquire(self):
            async with self.lock:
                while True:
                    now = time.monotonic()
                    if now < self.penalty_until:
                        if self.halted():
                            return
                        self.last = now
                        self.allowance = 0.0
                        await asyncio.sleep(min(0.5, self.penalty_until - now))
                        continue
                    elapsed = now - self.last
                    self.last = now
                    self.allowance = min(BURST, self.allowance + elapsed * self.rps)
                    if self.allowance >= 1.0:
                        self.allowance -= 1.0
                        self.requests += 1
                        self.recent.append(now)
                        if self.jitter:
                            await asyncio.sleep(random.uniform(0.0, self.jitter))
                        return
                    await asyncio.sleep(max(0.005, (1.0 - self.allowance) / self.rps))

        def pace(self, now):
            while self.recent and now - self.recent[0] > PACE_WINDOW:
                self.recent.popleft()
            return len(self.recent) / max(1.0, min(PACE_WINDOW, now - self.since))

        def penalise(self, retry_after=1.0):
            self.throttled += 1
            self.consecutive += 1
            now = time.monotonic()
            wait = max(0.25, float(retry_after or 1.0))
            self.penalty_until = max(self.penalty_until, now + wait + SETTLE)
            self.allowance = 0.0
            self.calm_since = now
            self.last_pace = self.pace(now)
            if now - self.last_cut < CUT_GAP:
                return False
            self.bad = min(self.bad or self.rps, self.rps)
            self.bad_at = now
            self.ceiling = max(self.floor, min(self.ceiling, self.rps) * CUT_SHARE)
            self.rps = self.ceiling
            self.last_cut = now
            return True

        def reward(self):
            if self.consecutive:
                self.consecutive = 0
            now = time.monotonic()
            if self.ceiling < self.base_rps and now - self.calm_since >= PROBE_AFTER:
                top = self.base_rps
                if self.bad:
                    top = min(top, max(self.ceiling, self.bad * CUT_SHARE))
                self.ceiling = min(top, self.ceiling + max(0.25, self.ceiling * 0.03))
                self.calm_since = now
            if self.rps < self.ceiling:
                self.rps = min(self.ceiling, self.rps + 0.1)

    def history_allowed(channel, guild):
        try:
            me = getattr(guild, "me", None) if guild is not None else None
            if me is not None:
                perms = channel.permissions_for(me)
                if not getattr(perms, "read_message_history", True):
                    return False
        except Exception:
            pass
        return True

    def readable(channel, guild):
        return hasattr(channel, "history") and history_allowed(channel, guild)

    def thread_parents(guild):
        return [c for c in list(getattr(guild, "channels", None) or [])
                if hasattr(c, "archived_threads") and history_allowed(c, guild)]

    def can_list_private_threads(channel, guild):
        if not hasattr(channel, "history"):
            return False
        try:
            return bool(channel.permissions_for(guild.me).manage_threads)
        except Exception:
            return False

    class WholeGuild(list):
        guilds = ()

    archived_cache = {}

    def guild_channels(guild, threads=True):
        found = WholeGuild()
        found.guilds = [guild]
        seen = set()

        def add(channel):
            try:
                cid = int(getattr(channel, "id", 0) or 0)
            except Exception:
                return
            if not cid or cid in seen or not readable(channel, guild):
                return
            seen.add(cid)
            found.append(channel)

        for channel in list(getattr(guild, "channels", None) or []):
            add(channel)
            if threads:
                for thread in list(getattr(channel, "threads", None) or []):
                    add(thread)
        if threads:
            for thread in list(getattr(guild, "threads", None) or []):
                add(thread)
            for thread in archived_cache.get(str(getattr(guild, "id", "")), ()):
                add(thread)
        return found

    def channel_order(channel):
        category = getattr(channel, "category", None)
        kind = str(getattr(channel, "type", ""))
        return (getattr(category, "position", 0) if category is not None else -1,
                1 if "voice" in kind or "stage" in kind else 0,
                getattr(channel, "position", 0) or 0,
                int(getattr(channel, "id", 0) or 0))

    def picker_title(channel):
        category = getattr(getattr(channel, "category", None), "name", None)
        label = channel_label(channel)
        return "%s / %s" % (category, label) if category else label

    def split_list(value):
        return [part.strip() for part in str(value or "").split(",") if part.strip()]

    def from_people(message, people):
        author = getattr(message, "author", None)
        names = (getattr(author, "id", None), getattr(author, "name", None),
                 getattr(author, "display_name", None))
        return any(str(name).lower() in people for name in names if name)

    def private_channels():
        return [c for c in list(getattr(bot, "private_channels", None) or [])
                if hasattr(c, "history")]

    def person_name(person):
        return str(getattr(person, "global_name", None)
                   or getattr(person, "display_name", None)
                   or getattr(person, "name", None) or "someone")

    def channel_label(channel):
        guild = getattr(channel, "guild", None)
        name = getattr(channel, "name", None)
        recipients = list(getattr(channel, "recipients", None) or [])
        if guild is not None:
            return "#%s" % (name or "channel %s" % getattr(channel, "id", "?"))
        if len(recipients) > 1:
            if not name:
                name = ", ".join(person_name(p) for p in recipients[:3])
                if len(recipients) > 3:
                    name += " and %d more" % (len(recipients) - 3)
            return "%s (%d people)" % (name, len(recipients))
        if not name:
            recipient = getattr(channel, "recipient", None) or (
                recipients[0] if recipients else None)
            name = getattr(recipient, "name", None) or "channel %s" % getattr(
                channel, "id", "?")
        return "@%s" % name

    def channel_kind(channel):
        if getattr(channel, "guild", None) is not None:
            return "guild"
        return "group" if len(list(getattr(channel, "recipients", None) or [])) > 1 \
            else "dm"

    def small_avatar(url):
        if not url:
            return url
        if re.search(r"[?&]size=\d+", url):
            return re.sub(r"([?&]size=)\d+", r"\g<1>%d" % AVATAR_SIZE, url)
        return url + ("&" if "?" in url else "?") + "size=%d" % AVATAR_SIZE

    def media_ext(url, fallback):
        try:
            tail = url.split("?", 1)[0].rsplit("/", 1)[-1]
            if "." in tail:
                ext = tail.rsplit(".", 1)[-1].lower()
                if 1 <= len(ext) <= 5 and ext.isalnum():
                    return ext
        except Exception:
            pass
        return fallback

    def sticker_ext(sticker, url):
        shape = str(getattr(sticker, "format", "") or "").lower()
        if "gif" in shape:
            fallback = "gif"
        elif "lottie" in shape or "json" in shape:
            fallback = "json"
        else:
            fallback = "png"
        return media_ext(url, fallback)

    def walk_components(parts, texts, media):
        for part in parts or []:
            if not isinstance(part, dict):
                continue
            if part.get("type") == 10 and part.get("content"):
                texts.append(str(part["content"]))
            for key in ("media", "file"):
                holder = part.get(key)
                url = holder.get("url") if isinstance(holder, dict) else None
                if url and str(url).startswith(("https://", "http://")):
                    media.append(str(url))
            walk_components(part.get("components"), texts, media)
            walk_components(part.get("items"), texts, media)
            walk_components([part.get("accessory")], texts, media)

    def forwards_of(raw):
        found = []
        if not isinstance(raw, dict):
            return found
        for snapshot in raw.get("message_snapshots") or []:
            inner = snapshot.get("message") if isinstance(snapshot, dict) else None
            if isinstance(inner, dict):
                found.append(inner)
        return found

    def poll_text(raw):
        poll = raw.get("poll") if isinstance(raw, dict) else None
        if not isinstance(poll, dict):
            return ""
        lines = [(poll.get("question") or {}).get("text") or ""]
        for answer in poll.get("answers") or []:
            lines.append((answer.get("poll_media") or {}).get("text") or "")
        return " / ".join(line for line in lines if line)

    def placeholder_text(message):
        names = [str(getattr(sticker, "name", "") or "sticker")
                 for sticker in getattr(message, "stickers", None) or []]
        if names:
            return "[sticker] %s" % ", ".join(names)
        kind = getattr(getattr(message, "type", None), "name", None)
        return "[%s]" % kind if kind and kind not in PLAIN_TYPES else ""

    class Bare:

        def __init__(self, data):
            self.__dict__.update(data if isinstance(data, dict) else {})

    def bare_message(raw):
        message = Bare(raw)
        message.id = int(raw.get("id") or 0)
        message.created_at = raw.get("timestamp")
        message.edited_at = raw.get("edited_timestamp")
        author = Bare(raw.get("author"))
        author.name = getattr(author, "username", "")
        author.display_name = getattr(author, "global_name", None) or author.name
        author.avatar = None
        message.author = author
        message.attachments = [Bare(item) for item in raw.get("attachments") or []]
        message.embeds = [Bare(item) for item in raw.get("embeds") or []]
        message.stickers = [Bare(item) for item in raw.get("sticker_items") or []]
        message.reactions = []
        message.components = []
        message.type = None
        reference = raw.get("message_reference")
        message.reference = Bare(reference) if reference else None
        return message

    def count_of(number, noun):
        return "%s %s%s" % (fmt_int(number), noun, "" if number == 1 else "s")

    def snowflake_ref(value):
        if not value:
            return None
        try:
            return discord.Object(id=int(value))
        except Exception:
            class Ref(object):
                def __init__(self, inner):
                    self.id = inner
            return Ref(int(value))

    def iso(value):
        if value is None:
            return None
        try:
            return value.isoformat(timespec="seconds")
        except Exception:
            return str(value)

    def fmt_int(value):
        return "{:,}".format(int(value))

    def fmt_bytes(value):
        value = float(value or 0)
        for unit in ("B", "KB", "MB", "GB", "TB"):
            if value < 1024 or unit == "TB":
                return "%d B" % int(value) if unit == "B" else "%.1f %s" % (value, unit)
            value /= 1024.0
        return "0 B"

    def fmt_duration(seconds):
        seconds = int(max(0, seconds))
        if seconds < 60:
            return "%ds" % seconds
        if seconds < 3600:
            return "%dm %ds" % (seconds // 60, seconds % 60)
        hours, rest = divmod(seconds, 3600)
        if hours < 48:
            return "%dh %dm" % (hours, rest // 60)
        return "%dd %dh" % (hours // 24, hours % 24)

    def retry_after_of(exc):
        value = getattr(exc, "retry_after", None)
        if value:
            try:
                return float(value)
            except Exception:
                pass
        headers = getattr(getattr(exc, "response", None), "headers", None) or {}
        try:
            return float(headers.get("Retry-After")
                         or headers.get("retry-after") or 1.0)
        except Exception:
            return 1.0

    def is_rate_limit(exc):
        if getattr(exc, "status", None) == 429:
            return True
        if getattr(getattr(exc, "response", None), "status", None) == 429:
            return True
        lowered = str(exc).lower()
        return ("429" in lowered or "rate limit" in lowered
                or "too many requests" in lowered)

    def status_of(exc):
        status = getattr(exc, "status", None)
        if status is None:
            status = getattr(getattr(exc, "response", None), "status", None)
        return status

    def chime(problem):
        try:
            import ctypes
            ctypes.windll.user32.MessageBeep(0x10 if problem else 0x40)
        except Exception:
            pass

    def slice_plan(readers, channel_count, limit=0):
        if limit or channel_count <= 0:
            return 1
        if channel_count >= readers:
            return 1
        return max(1, min(MAX_SLICES, int(readers / channel_count) * 2))

    def spread(items):
        order, step = [], 1
        while step < len(items):
            step *= 2
        while step >= 1:
            order.extend(i for i in range(0, len(items), step) if i not in order)
            step //= 2
        return [items[i] for i in order]

    def read_estimate(per_channel):
        read = 0.0
        known = []
        unknown = 0
        for entry in per_channel.values():
            ended = entry.get("state") not in ("queued", "reading")
            spans = entry.get("spans")
            if not spans:
                unknown += 0 if ended else 1
                continue
            for part in spans.values():
                read += part["read"]
                if part["done"] or ended:
                    known.append(part["read"])
                    continue
                start, cursor, low = part["start"], part["cursor"], part["low"]
                covered = 0.0
                if start and cursor and start > low:
                    covered = min(1.0, max(0.0, float(start - cursor) / (start - low)))
                if covered >= 0.003:
                    known.append(part["read"] / covered)
                else:
                    unknown += 1
        if not known:
            return None
        expected = sum(known) + unknown * sum(known) / len(known)
        return min(1.0, read / expected) if expected > 0 else None

    class Job:

        def __init__(self, targets, options, description):
            self.targets = list(targets)
            self.options = options
            self.description = description
            self.out = out_root()
            self.store = None
            self.gov = RateGovernor(options["rps"], options["jitter"], options.get("learned"))
            self.gov.halted = lambda: self.cancel
            self.cancel = False
            self.pause_requested = False
            self.started = time.monotonic()
            self.finished_at = None
            self.messages = 0
            self.files = 0
            self.bytes = 0
            self.errors = 0
            self.status = "starting"
            self.current = ""
            self.scanned = 0
            self.read_started = None
            self.prep_started = time.monotonic()
            self.fetch_done_at = None
            self.crawling = None
            self.samples = deque(maxlen=64)
            self.slices_total = 0
            self.running = {}
            self.splits = 0
            self.stat = {"pages": 0, "net": 0.0, "wait": 0.0, "at": time.monotonic()}
            self.per_channel = {}
            self.progress_shown = 0.0
            self.session = None
            self.reporter = None
            self.downloads = None
            self.download_tasks = []
            self.download_seen = set()
            self.download_lock = threading.Lock()
            self.file_rows = []
            self.file_lock = None
            self.file_gone = set()
            self.files_left = 0
            self.carried = 0
            self.kind_files = {}
            self.failure_rows = []
            self.resolved = set()
            self.listed = {}
            self.live_on = bool(options.get("live"))
            self.watching = False
            self.watch_ids = set()
            self.labels = {}
            self.crawl_top = {}
            self.live_seen = {}
            self.live_buf = Buffer()
            self.live_new = []
            self.live_saved = 0
            self.live_task = None

        def paused(self):
            return self.pause_requested

        async def hold(self):
            while self.pause_requested and not self.cancel:
                await asyncio.sleep(0.2)

        def rate(self):
            now = self.fetch_done_at or self.finished_at or time.monotonic()
            self.samples.append((now, self.scanned))
            while len(self.samples) > 1 and now - self.samples[0][0] > RATE_WINDOW:
                self.samples.popleft()
            if len(self.samples) > 1:
                span = now - self.samples[0][0]
                if span > 0.5:
                    return (self.scanned - self.samples[0][1]) / span
            elapsed = now - (self.read_started or self.started)
            return self.scanned / elapsed if elapsed > 0.05 else 0.0

        def average(self):
            end = self.fetch_done_at or self.finished_at or time.monotonic()
            elapsed = end - (self.read_started or self.started)
            return self.scanned / elapsed if elapsed > 0.05 else 0.0

        def transfer_mbps(self):
            elapsed = (self.finished_at or time.monotonic()) - self.started
            return (self.bytes / 1048576.0) / elapsed if elapsed > 0.05 else 0.0

        def pending_downloads(self):
            if self.downloads is None:
                return 0
            try:
                return self.downloads.qsize()
            except Exception:
                return 0

        async def run(self):
            self.crawling = asyncio.Event()
            self.file_lock = asyncio.Lock()
            failure = None
            try:
                while (PREVIOUS_JOB is not None
                       and PREVIOUS_JOB.status in ACTIVE and not self.cancel):
                    await asyncio.sleep(0.2)
                if self.status == "starting":
                    self.status = "running"
                await self.gov.bind()
                if not self.cancel:
                    await self._execute()
            except Exception as exc:
                failure = exc
                log("archive failed: %s" % exc, type_="ERROR")
                notify(SCRIPT, "Archive failed: %s" % exc, "ERROR")
                if cfg.get("finish_sound"):
                    chime(True)
                dlog("job failed\n%s" % traceback.format_exc())
            finally:
                await self._close_down()
                self.finished_at = time.monotonic()
                if failure is not None:
                    self.status = "failed"
                else:
                    self.status = "stopped" if self.cancel else "finished"
            try:
                size, messages = await run_in_thread(folder_stats, self.out)
                try:
                    stamp = int((self.out / "archivist_state.json").stat().st_mtime)
                except OSError:
                    stamp = None
                note_folder(self.out, size=size, messages=messages, stamp=stamp)
            except Exception:
                dlog("folder stats failed\n%s" % traceback.format_exc())
            if (self.out / WEBPAGE).exists():
                try:
                    await ask_threads(self.out)
                    await ask_members(self.out)
                    await run_in_thread(build_webpage, self.out)
                except Exception:
                    dlog("web page update failed\n%s" % traceback.format_exc())

            if self.gov.requests >= 50:
                learned = self.gov.ceiling if self.gov.ceiling < self.gov.base_rps else 0.0
                if self.gov.throttled or learned < float(cfg.get("learned_rps") or 0.0) or not learned:
                    cfg["learned_rps"] = round(learned, 1)
                    save_config()
            if failure is None:
                if self.scanned > 2000 and not self.cancel:
                    seen = float(cfg.get("observed_rate") or 0.0)
                    weight = min(0.7, self.scanned / (self.scanned + 20000.0))
                    fresh = self.average()
                    cfg["observed_rate"] = round(
                        fresh if seen <= 0 else seen * (1.0 - weight) + fresh * weight, 1)
                    observed = dict(cfg.get("observed_files") or {})
                    if self.options["download_files"]:
                        saved_files = sum(self.kind_files.get(k, 0)
                                          for k in ("attachments", "emojis", "stickers"))
                        observed["files_per_message"] = round(saved_files / float(self.scanned), 4)
                    if self.options["download_avatars"]:
                        observed["avatars_per_message"] = round(
                            self.kind_files.get("avatars", 0) / float(self.scanned), 5)
                    if self.files >= 50:
                        observed["files_per_second"] = round(self.files / max(
                            1.0, self.finished_at - (self.read_started or self.started)), 2)
                    cfg["observed_files"] = observed
                    save_config()
                elapsed = self.finished_at - self.started
                line, trouble = self.report(elapsed)
                if trouble:
                    log(line, type_="ERROR")
                dlog(line)
                notify(SCRIPT, line, "ERROR" if trouble
                       else ("INFO" if self.cancel else "SUCCESS"))
                if cfg.get("finish_sound"):
                    chime(trouble)
            refresh_progress(self)
            put(status_line, "content",
                line if failure is None else "Failed: %s" % failure)
            refresh_controls()
            spawn(refresh_archive_line())

        def report(self, elapsed):
            tally = {}
            for info in self.per_channel.values():
                tally[info["state"]] = tally.get(info["state"], 0) + 1
            lost = sum(1 for row in self.failure_rows if row[0] == "message")
            lists = sum(1 for row in self.failure_rows if row[0] == "threads")
            trouble = bool(tally.get("error") or lost or lists
                           or (self.files_left and not self.cancel))
            notes = []
            if lists:
                notes.append("%s incomplete, run it again" % count_of(lists, "thread list"))
            if tally.get("error"):
                notes.append("%s failed" % count_of(tally["error"], "channel"))
            if tally.get("no access"):
                notes.append("%s not readable" % count_of(tally["no access"], "channel"))
            if tally.get("gone"):
                notes.append("%s gone" % count_of(tally["gone"], "channel"))
            if lost:
                notes.append("%s not saved" % count_of(lost, "message"))
            if self.file_gone:
                notes.append("%s no longer available" % count_of(len(self.file_gone), "file"))
            if self.files_left:
                notes.append("%s left for the next run" % count_of(self.files_left, "file"))
            if self.live_saved:
                notes.append("%s saved live" % count_of(self.live_saved, "message"))
            if self.carried:
                notes.append("includes %s from an earlier run"
                             % count_of(self.carried, "file"))
            if self.gov.throttled:
                notes.append("%s throttled" % fmt_int(self.gov.throttled))
            line = "%s. %s and %s in %s." % (
                self.status.title(), count_of(self.messages, "message"),
                count_of(self.files, "file"), fmt_duration(elapsed))
            if notes:
                line += " %s." % ", ".join(notes).capitalize()
            if tally.get("error") or tally.get("no access") or tally.get("gone") \
                    or lost or lists or self.file_gone:
                line += " Details are in failures.txt."
            return line, trouble

        async def _execute(self):
            readers = max(1, min(int(self.options["readers"]), 64))
            fetchers = max(CRAWL_FETCHERS, min(MAX_FETCHERS, max(
                readers * 2, int(float(self.options["rps"]) * 1.2))))
            await run_in_thread(ensure_out, self.out)
            if self.options.get("start_over"):
                moved = await run_in_thread(set_aside_archive, self.out)
                log("moved the old archive to %s" % moved)
            self.store = await run_in_thread(
                lambda: Store(self.out, self.options["raw"]).open())
            await run_in_thread(self.store.claim_people, self.options["people"])
            self.store.local_times = bool(self.options.get("local_times"))
            await run_in_thread(self.store.note_content, self.options["content_key"])
            note_folder(self.out, ran=True)

            if self.options["download_any"] and aiohttp is not None:
                try:
                    self.session = aiohttp.ClientSession(
                        timeout=aiohttp.ClientTimeout(total=None, sock_connect=30,
                                                      sock_read=60))
                    self.downloads = asyncio.Queue()
                    self.download_tasks = [
                        asyncio.ensure_future(self._download_worker(index))
                        for index in range(fetchers)]
                except Exception:
                    self.session = None
                    self.downloads = None

            if self.downloads is not None:
                for item in await run_in_thread(self.store.pending_downloads):
                    self.download_seen.add((item[1], item[2]))
                    self.downloads.put_nowait(tuple(item))
                    self.carried += 1

            await self._add_archived_threads()
            await run_in_thread(self.store.fill_tops)
            self.live_seen = await run_in_thread(self.store.live_ids)
            with self.store.lock:
                self.crawl_top = dict((int(k), int(v or 0)) for k, v in self.store.state["tops"].items()
                                      if str(k).isdigit())
            self.live_task = asyncio.ensure_future(self._live_loop())

            for channel in self.targets:
                cid = int(getattr(channel, "id", 0) or 0)
                self.per_channel[cid] = {
                    "name": channel_label(channel), "saved": 0,
                    "state": "queued", "open": 0, "done": 0, "total": 0}
                self.labels[cid] = channel_label(channel)
                self.watch_ids.add(cid)

            limit = int(self.options["per_channel_limit"] or 0)
            per_channel_slices = slice_plan(readers, len(self.targets), limit)
            queue = asyncio.Queue()
            work = 0
            self.prep_started = time.monotonic()
            for index, channel in enumerate(self.targets):
                if index % 10 == 0:
                    self._prep("Preparing channels", index, len(self.targets))
                for item in spread(await self._plan(channel, per_channel_slices)):
                    queue.put_nowait(item)
                    work += 1
            self.slices_total = work
            self.read_started = time.monotonic()
            self.reporter = asyncio.ensure_future(self._reporter())

            if work:
                dlog("job started, %d targets, %d slices, %d readers, %d file workers"
                     % (len(self.targets), work, readers,
                        fetchers if self.downloads is not None else 0))

                tasks = [asyncio.ensure_future(self._worker(queue))
                         for _ in range(min(readers, work))]

                try:
                    await queue.join()
                finally:
                    for task in tasks:
                        task.cancel()
            self.fetch_done_at = time.monotonic()
            self.crawling.set()
            dlog("message crawl done in %.1fs, %s messages, %s files still queued"
                 % (self.fetch_done_at - self.started, fmt_int(self.messages),
                    fmt_int(self.pending_downloads())))

            if self.downloads is not None and not self.cancel:
                await self.downloads.join()

            if self.live_on and not self.cancel:
                self.watching = True
                dlog("live capture watching %d channels" % len(self.watch_ids))
                refresh_progress(self)
                refresh_controls()
                while self.live_on and not self.cancel and not stale():
                    await asyncio.sleep(0.5)
                self.watching = False

        def take_live(self, message):
            channel = getattr(message, "channel", None)
            cid = int(getattr(channel, "id", 0) or 0)
            mid = int(getattr(message, "id", 0) or 0)
            if not cid or not mid or cid not in self.watch_ids:
                return False
            if mid <= self.crawl_top.get(cid, 0):
                return False
            seen = self.live_seen.setdefault(cid, set())
            if mid in seen:
                return False
            people = set(self.options["people"])
            if people and not from_people(message, people):
                return False
            guild = getattr(channel, "guild", None)
            gid = int(getattr(guild, "id", 0) or 0) if guild is not None else 0
            self._ingest(message, self.live_buf, cid, gid,
                         self.labels.get(cid) or channel_label(channel), None)
            seen.add(mid)
            self.live_new.append((cid, mid))
            self.live_saved += 1
            self.messages += 1
            return True

        async def _live_flush(self):
            if self.store is None or (self.live_buf.empty() and not self.live_new):
                return
            pairs, self.live_new = self.live_new, []
            if await self._flush(self.live_buf):
                try:
                    await run_in_thread(self.store.note_live, pairs)
                except Exception:
                    dlog("live ids not saved\n%s" % traceback.format_exc())
                return
            for cid, mid in pairs:
                self.live_seen.get(cid, set()).discard(mid)
            self.live_saved -= len(pairs)
            self.messages -= len(pairs)

        async def _live_loop(self):
            while True:
                try:
                    await asyncio.sleep(LIVE_FLUSH)
                    await self._live_flush()
                except asyncio.CancelledError:
                    return
                except Exception:
                    dlog("live flush failed\n%s" % traceback.format_exc())

        async def _close_down(self):
            self.crawling.set()
            self.watching = False
            for task in self.download_tasks:
                task.cancel()
            if self.reporter is not None:
                self.reporter.cancel()
            if self.live_task is not None:
                self.live_task.cancel()
            if self.store is not None:
                try:
                    await self._live_flush()
                except Exception:
                    dlog("live messages lost at close\n%s" % traceback.format_exc())
                try:
                    await self._flush_files(force=True)
                except Exception:
                    dlog("file rows lost at close\n%s" % traceback.format_exc())
                try:
                    await self._record_failures()
                    if self.downloads is not None:
                        self.files_left = await run_in_thread(
                            self.store.compact_downloads, self.file_gone)
                except Exception:
                    dlog("failure list not written\n%s" % traceback.format_exc())
            if self.session is not None:
                try:
                    await self.session.close()
                except Exception:
                    pass
            if self.store is not None:
                try:
                    await run_in_thread(self.store.close)
                except Exception:
                    dlog("store close failed\n%s" % traceback.format_exc())

        async def _record_failures(self):
            rows = list(self.failure_rows)
            for cid, info in self.per_channel.items():
                if info["state"] in PROBLEM_STATES:
                    rows.append(("channel", "%s %d" % (info["name"], cid),
                                 info["state"], now_iso()))
                elif info["state"] in ("done", "already done"):
                    self.resolved.add("channel:%d" % cid)
            if rows or self.resolved:
                payload = dict(EMPTY_ROWS)
                payload["failures"] = rows
                payload["resolved"] = sorted(self.resolved)
                await run_in_thread(self.store.flush, payload)

        def _prep(self, what, done, total):
            elapsed = time.monotonic() - self.prep_started
            left = (elapsed / done * (total - done) if done
                    else total / max(self.gov.rps, 1.0))
            put(status_line, "content", "%s, %d of %d, about %s left."
                % (what, done, total, fmt_duration(left)))
            put(detail_line, "content", "Reading starts after this.")

        async def _add_archived_threads(self):
            guilds = self.options.get("whole_guilds") or []
            if not guilds:
                return
            seen = set(int(getattr(c, "id", 0) or 0) for c in self.targets)
            skip = set(self.options.get("skip") or [])
            pending = []
            for guild in guilds:
                for parent in thread_parents(guild):
                    if str(getattr(parent, "id", "")) in skip:
                        continue
                    pending.append((parent, {}))
                    if can_list_private_threads(parent, guild):
                        pending.append((parent, {"private": True}))
            self.prep_started = time.monotonic()
            put(start_button, "loading", True)
            failed = len(self.failure_rows)
            try:
                for index, (parent, mode) in enumerate(pending):
                    if self.cancel:
                        return
                    self._prep("Listing archived threads", index, len(pending))
                    await self._list_threads(parent, mode, seen)
            finally:
                put(start_button, "loading", False)
            whole = not any(str(getattr(parent, "id", "")) in skip
                            for guild in guilds for parent in thread_parents(guild))
            if whole and len(self.failure_rows) == failed:
                for guild in guilds:
                    gid = str(getattr(guild, "id", ""))
                    archived_cache[gid] = list((self.listed.get(gid) or {}).values())

        def _back_off(self, exc):
            wait = retry_after_of(exc)
            lowered = str(exc).lower()
            if "cloudflare" in lowered or "1015" in lowered:
                wait = max(wait, CLOUDFLARE_WAIT)
            self.gov.penalise(wait)

        async def _list_threads(self, parent, mode, seen):
            for attempt in range(LIST_TRIES):
                if self.cancel:
                    return
                listed = 0
                try:
                    await self.gov.acquire()
                    if self.cancel:
                        return
                    async for thread in parent.archived_threads(limit=None, **mode):
                        await self.hold()
                        if self.cancel:
                            return
                        listed += 1
                        if listed % 100 == 0:
                            await self.gov.acquire()
                        tid = int(getattr(thread, "id", 0) or 0)
                        if tid and hasattr(thread, "history"):
                            gid = str(getattr(getattr(parent, "guild", None), "id", ""))
                            self.listed.setdefault(gid, {})[tid] = thread
                        if (tid and tid not in seen and hasattr(thread, "history")
                                and str(tid) not in (self.options.get("skip") or ())):
                            seen.add(tid)
                            self.targets.append(thread)
                    self.gov.reward()
                    self.resolved.add("threads:%s" % getattr(parent, "id", "?"))
                    return
                except Exception as exc:
                    dlog("archived threads of %s unavailable: %s"
                         % (getattr(parent, "id", "?"), exc))
                    if is_rate_limit(exc):
                        self._back_off(exc)
                    elif status_of(exc) in (401, 403, 404):
                        return
                    if attempt == LIST_TRIES - 1:
                        self.failure_rows.append((
                            "threads", "%s %s" % (channel_label(parent),
                                                  getattr(parent, "id", "?")),
                            str(exc), now_iso()))
                        return
                    await self._wait(2 ** attempt)

        async def _plan(self, channel, parts):
            cid = int(getattr(channel, "id", 0) or 0)
            entry = self.per_channel[cid]
            finished = None
            stored = []
            if self.options["resume"]:
                state = await run_in_thread(self.store.channel_state, cid)
                if state and state[2]:
                    finished = state[1] or 0
                stored = await run_in_thread(self.store.slices_of, cid)

            gaps = self._gaps(cid, stored) if stored else []
            if finished is not None and not gaps and all(row[6] for row in stored):
                limit = int(self.options["per_channel_limit"] or 0)
                if limit and finished >= limit:
                    entry["state"] = "already done"
                    entry["saved"] = finished
                    return []
                stored = await run_in_thread(self.store.open_update, cid)
                entry["saved"] = sum(row[5] or 0 for row in stored)
            elif stored:
                if gaps:
                    await run_in_thread(self.store.mark_slices, gaps)
                    stored = stored + gaps
                entry["saved"] = sum(row[5] or 0 for row in stored)
            else:
                ranges = await self._ranges(channel, cid, parts, entry)
                if ranges is None:
                    return []
                stored = [[cid, index, low, high, high, 0, 0]
                          for index, (low, high) in enumerate(ranges)]
                await run_in_thread(self.store.mark_slices, stored)

            entry["open"] = len(stored)
            entry["total"] = len(stored)
            entry["spans"] = dict((row[1], {"low": max(int(row[2] or 0), cid), "start": row[4] or row[3],
                                            "cursor": row[4] or row[3], "read": 0, "done": bool(row[6])})
                                  for row in stored)
            return [(channel, row[1], row[2], row[3]) for row in stored]

        @staticmethod
        def _gaps(cid, rows):
            next_index = max(row[1] for row in rows) + 1
            edge = None
            gaps = []
            for row in sorted(rows, key=lambda r: r[2] or 0):
                low, high = row[2] or 0, row[3]
                if edge is not None and low > edge:
                    gaps.append([cid, next_index, edge, low, low, 0, 0])
                    next_index += 1
                if high is None:
                    return gaps
                edge = high if edge is None else max(edge, high)
            return gaps

        async def _ranges(self, channel, cid, parts, entry):
            if parts <= 1:
                return [(0, None)]

            newest = 0
            try:
                await self.gov.acquire()
                async for message in channel.history(limit=1):
                    newest = int(getattr(message, "id", 0) or 0)
                self.gov.reward()
            except Exception as exc:
                if status_of(exc) in (401, 403):
                    entry["state"] = "no access"
                    return None
                dlog("slice planning failed for %d: %s" % (cid, exc))
                return [(0, None)]

            if not newest:
                entry["state"] = "done"
                await self._mark_channel(channel, cid, None, 0, 1, now_iso())
                return None

            self.crawl_top[cid] = max(self.crawl_top.get(cid, 0), newest)
            await run_in_thread(self.store.note_top, cid, newest)
            low_ms = millis_of(cid)
            high_ms = millis_of(newest) + 1
            if high_ms - low_ms < 60000:
                return [(0, None)]

            step = (high_ms - low_ms) / float(parts)
            edges = [max(cid, snowflake_at(low_ms + step * i)) for i in range(parts)]
            edges.append(newest + 1)
            return [(edges[i], edges[i + 1]) for i in range(parts)
                    if edges[i + 1] > edges[i]]

        def _stats(self):
            now = time.monotonic()
            stat = self.stat
            span = now - stat["at"]
            if span < STATS_EVERY:
                return
            pages = stat["pages"]
            if pages:
                dlog("speed: %.1f pages/sec, request %.2fs avg, %.2fs avg wait for the limiter, "
                     "limiter %.1f requests/sec, %d readers busy, %d splits so far"
                     % (pages / span, stat["net"] / pages, stat["wait"] / pages,
                        self.gov.rps, len(self.running), self.splits))
            self.stat = {"pages": 0, "net": 0.0, "wait": 0.0, "at": now}

        def _split(self, queue):
            if self.cancel or self.options["per_channel_limit"]:
                return False
            best, most = None, 0.0
            busy = {}
            for run in self.running.values():
                busy[run["cid"]] = busy.get(run["cid"], 0) + 1
            for run in self.running.values():
                cursor, start = run["cursor"], run["start"]
                if busy[run["cid"]] >= CHANNEL_READERS:
                    continue
                if run["closing"] or not cursor or not start or run["read"] < PER_REQUEST * 2:
                    continue
                low = max(int(run["low"] or 0), run["cid"])
                if cursor - low < SPLIT_SPAN or start <= cursor:
                    continue
                left = run["read"] * float(cursor - low) / (start - cursor)
                if left > most:
                    best, most = run, left
            if best is None or most < SPLIT_LEFT:
                return False
            cid, index = best["cid"], best["index"]
            old = best["low"]
            mid = (max(int(old or 0), cid) + best["cursor"]) // 2
            try:
                new = self.store.split_slice(cid, index, mid)
            except Exception:
                dlog("split failed\n%s" % traceback.format_exc())
                return False
            if new is None:
                return False
            best["low"] = mid
            entry = best["entry"]
            spans = entry.setdefault("spans", {})
            if best["span"] is not None:
                best["span"]["low"] = mid
            spans[new] = {"low": max(int(old or 0), cid), "start": mid, "cursor": mid,
                          "read": 0, "done": False}
            entry["open"] = entry.get("open", 0) + 1
            entry["total"] = entry.get("total", 0) + 1
            self.slices_total += 1
            self.splits += 1
            queue.put_nowait((best["channel"], new, old, mid))
            asyncio.ensure_future(run_in_thread(self.store.mark_slices, []))
            dlog("split %s: a free reader took the older half, about %d messages left"
                 % (entry.get("name", cid), int(most)))
            return True

        async def _reporter(self):
            while True:
                try:
                    await asyncio.sleep(1.0)
                    refresh_progress(self)
                    self._stats()
                except asyncio.CancelledError:
                    return
                except Exception:
                    pass

        async def _worker(self, queue):
            while True:
                try:
                    if queue.empty():
                        self._split(queue)
                    try:
                        item = await asyncio.wait_for(queue.get(), 1.0)
                    except asyncio.TimeoutError:
                        continue
                    cid = int(getattr(item[0], "id", 0) or 0)
                    taken = self.__dict__.setdefault("taken", {})
                    if taken.get(cid, 0) >= CHANNEL_READERS:
                        queue.put_nowait(item)
                        queue.task_done()
                        await asyncio.sleep(0.2)
                        continue
                    taken[cid] = taken.get(cid, 0) + 1
                except asyncio.CancelledError:
                    return
                try:
                    if not self.cancel:
                        await self._crawl(item)
                except asyncio.CancelledError:
                    queue.task_done()
                    return
                except Exception as exc:
                    self.errors += 1
                    cid = int(getattr(item[0], "id", 0) or 0)
                    entry = self.per_channel.get(cid)
                    if entry is not None:
                        entry["state"] = "error"
                    log("%s: %s" % (channel_label(item[0]), exc), type_="ERROR")
                    dlog("slice failed\n%s" % traceback.format_exc())
                finally:
                    self._close_slice(item)
                    try:
                        queue.task_done()
                    except Exception:
                        pass

        def _close_slice(self, item):
            cid = int(getattr(item[0], "id", 0) or 0)
            taken = self.__dict__.setdefault("taken", {})
            taken[cid] = max(0, taken.get(cid, 0) - 1)
            self.running.pop((cid, item[1]), None)
            entry = self.per_channel.get(cid)
            if entry is None:
                return
            entry["open"] = max(0, entry.get("open", 1) - 1)
            if entry["open"] == 0 and entry["state"] in ("reading", "queued"):
                entry["state"] = "stopped" if self.cancel else "done"

        async def _crawl(self, item):
            channel, index, low, high = item
            cid = int(getattr(channel, "id", 0) or 0)
            guild = getattr(channel, "guild", None)
            gid = int(getattr(guild, "id", 0) or 0) if guild is not None else 0
            entry = self.per_channel.setdefault(
                cid, {"name": channel_label(channel), "saved": 0,
                      "state": "queued", "open": 1})
            if entry["state"] in ("queued",):
                entry["state"] = "reading"
            self.current = entry["name"]
            span = (entry.get("spans") or {}).get(index)

            buf = Buffer()
            cursor = high
            saved = 0
            complete = 0
            started = now_iso()
            if self.options["resume"]:
                state = await run_in_thread(self.store.slice_state, cid, index)
                if state:
                    stored_cursor, stored_saved, stored_complete = state
                    saved = stored_saved or 0
                    if stored_complete:
                        entry["done"] += 1
                        if entry["done"] >= max(1, entry.get("total", 1)):
                            await self._mark_channel(channel, cid, cursor,
                                                     entry["saved"], 1, started)
                        return
                    if stored_cursor:
                        cursor = stored_cursor

            limit = int(self.options["per_channel_limit"] or 0)
            capped = bool(limit) and entry["saved"] >= limit
            people = set(self.options["people"])
            failures = 0
            run = {"cid": cid, "index": index, "channel": channel, "entry": entry, "span": span,
                   "low": low, "cursor": cursor, "start": cursor, "read": 0, "closing": False}
            self.running[(cid, index)] = run

            while not self.cancel and not capped:
                await self.hold()
                if self.cancel:
                    break
                asked = time.monotonic()
                await self.gov.acquire()
                if self.cancel:
                    break
                try:
                    sent = time.monotonic()
                    batch = await self._page(channel, cursor)
                    self.stat["pages"] += 1
                    self.stat["wait"] += sent - asked
                    self.stat["net"] += time.monotonic() - sent
                    self.gov.reward()
                    failures = 0
                except asyncio.CancelledError:
                    raise
                except Exception as exc:
                    if is_rate_limit(exc):
                        self._back_off(exc)
                        if self.gov.consecutive >= 8:
                            await asyncio.sleep(5.0)
                        continue
                    status = status_of(exc)
                    if status in (401, 403):
                        entry["state"] = "no access"
                        break
                    if status == 404:
                        entry["state"] = "gone"
                        break
                    self.errors += 1
                    failures += 1
                    log("%s: %s" % (entry["name"], exc), type_="ERROR")
                    if ((status is not None and status < 500)
                            or failures >= MAX_READ_FAILURES):
                        entry["state"] = "error"
                        break
                    await self._wait(min(2 ** failures, 30))
                    continue

                if not batch:
                    complete = 1
                    break

                if high is None and cursor is None:
                    self.crawl_top[cid] = max(self.crawl_top.get(cid, 0),
                                              int(getattr(batch[0][0], "id", 0) or 0))
                    await run_in_thread(self.store.note_top, cid,
                                        int(getattr(batch[0][0], "id", 0) or 0))

                oldest = int(getattr(batch[-1][0], "id", 0) or 0)
                last_kept = 0
                exhausted = False
                read_here = 0
                for message, raw in batch:
                    mid = int(getattr(message, "id", 0) or 0)
                    if mid < (run["low"] or 0):
                        exhausted = True
                        break
                    if limit and entry["saved"] >= limit:
                        capped = True
                        break
                    self.scanned += 1
                    read_here += 1
                    if mid in self.live_seen.get(cid, ()):
                        continue
                    if people and not from_people(message, people):
                        continue
                    try:
                        self._ingest(message, buf, cid, gid, entry["name"], raw)
                    except Exception as exc:
                        self.errors += 1
                        self.failure_rows.append(
                            ("message", str(mid), str(exc), now_iso()))
                        dlog("message %d not saved\n%s" % (mid, traceback.format_exc()))
                        continue
                    saved += 1
                    entry["saved"] += 1
                    self.messages += 1
                    last_kept = mid

                if span is not None:
                    if span["start"] is None:
                        span["start"] = int(getattr(batch[0][0], "id", 0) or 0) + 1
                    span["read"] += read_here
                    span["cursor"] = oldest or span["cursor"]

                if run["start"] is None:
                    run["start"] = int(getattr(batch[0][0], "id", 0) or 0) + 1
                run["read"] += read_here

                if capped:
                    cursor = last_kept or cursor
                    break
                if exhausted:
                    complete = 1
                    break
                if oldest and oldest == cursor:
                    complete = 1
                    break
                if oldest:
                    cursor = oldest
                    run["cursor"] = cursor

                if buf.n >= BATCH:
                    if not await self._flush(buf):
                        run["closing"] = True
                        entry["state"] = "error"
                        return
                    await self._mark_slice(cid, index, run["low"], high, cursor, saved, 0)

                if len(batch) < PER_REQUEST:
                    complete = 1
                    break

            run["closing"] = True
            if not await self._flush(buf):
                entry["state"] = "error"
                return
            await self._mark_slice(cid, index, run["low"], high, cursor, saved, complete)
            if complete:
                entry["done"] += 1
                if span is not None:
                    span["done"] = True
            finished = entry["done"] >= max(1, entry.get("total", 1))
            await self._mark_channel(channel, cid, cursor, entry["saved"],
                                     1 if finished else 0, started)

        async def _wait(self, seconds):
            end = time.monotonic() + seconds
            while not self.cancel and time.monotonic() < end:
                await asyncio.sleep(0.2)

        async def _page(self, channel, cursor):
            state = getattr(channel, "_state", None)
            http = getattr(state, "http", None)
            if http is None or not hasattr(http, "logs_from") \
                    or not hasattr(state, "create_message"):
                return [(message, None) async for message in channel.history(
                    limit=PER_REQUEST, before=snowflake_ref(cursor))]
            target = channel
            if hasattr(channel, "_get_channel"):
                target = await channel._get_channel()
            data = await http.logs_from(target.id, PER_REQUEST,
                                        before=int(cursor) if cursor else None)
            rows = []
            for raw in data or []:
                try:
                    rows.append((state.create_message(channel=target, data=raw), raw))
                except Exception as exc:
                    dlog("message %s kept from raw data: %s" % (raw.get("id"), exc))
                    rows.append((bare_message(raw), raw))
            return rows

        async def _mark_slice(self, cid, index, low, high, cursor, saved, complete):
            try:
                await run_in_thread(self.store.mark_slices,
                                    [(cid, index, low, high, cursor, saved, complete)])
            except Exception:
                dlog("slice commit failed\n%s" % traceback.format_exc())

        async def _mark_channel(self, channel, cid, cursor, saved, complete, started):
            guild = getattr(channel, "guild", None)
            row = (channel_label(channel), str(getattr(guild, "name", "") or ""),
                   channel_kind(channel), saved, complete, cid, cursor, started,
                   now_iso())
            try:
                await run_in_thread(self.store.mark_channel, row, channel_home(channel))
            except Exception:
                dlog("channel commit failed\n%s" % traceback.format_exc())

        async def _flush(self, buf):
            if buf.empty():
                buf.n = 0
                return True
            rows = buf.rows()
            buf.reset()
            try:
                await run_in_thread(self.store.flush, rows)
                return True
            except Exception as exc:
                self.errors += 1
                log("write failed: %s" % exc, type_="ERROR")
                dlog("flush failed\n%s" % traceback.format_exc())
                return False

        def _queue_download(self, url, kind, filename, buf, cid, mid):
            if self.downloads is None or not url:
                return None
            safe = UNSAFE_NAME_RE.sub("_", filename)[:180] or "file"
            local = str(self.out / kind / safe)
            with self.download_lock:
                if (kind, safe) in self.download_seen:
                    return local
                self.download_seen.add((kind, safe))
            item = (url, kind, safe, cid, mid)
            buf.queued.append(item)
            self.downloads.put_nowait(item)
            return local

        async def _download_worker(self, index):
            if index >= CRAWL_FETCHERS:
                while not self.crawling.is_set():
                    try:
                        await asyncio.sleep(0.25)
                    except asyncio.CancelledError:
                        return
                    if self.cancel:
                        return
            while True:
                try:
                    item = await self.downloads.get()
                except asyncio.CancelledError:
                    return
                try:
                    await self._fetch(item)
                except asyncio.CancelledError:
                    self.downloads.task_done()
                    return
                except Exception:
                    pass
                finally:
                    try:
                        self.downloads.task_done()
                    except Exception:
                        pass

        async def _fetch(self, item):
            url, kind, safe, cid, mid = item
            if self.cancel or self.session is None:
                return
            await self.hold()
            if self.cancel:
                return
            destination = self.out / kind / safe
            try:
                destination.parent.mkdir(parents=True, exist_ok=True)
            except Exception:
                return
            if destination.exists():
                return
            refreshed = False
            for attempt in range(DOWNLOAD_TRIES):
                status = await self._fetch_once(url, kind, safe, destination)
                if status == 200 or self.cancel:
                    return
                if status in (400, 403, 404, 410, 415):
                    fresh = None if refreshed else await self._fresh_url(url, kind, cid, mid)
                    refreshed = True
                    if fresh is False:
                        return
                    if not fresh:
                        self.file_gone.add((kind, safe))
                        self.failure_rows.append(
                            ("file", safe, "HTTP %s" % status, now_iso()))
                        return
                    url = fresh
                    continue
                await self._wait(min(2 ** attempt, 30))

        async def _fetch_once(self, url, kind, safe, destination):
            partial = destination.with_name(destination.name + ".part")
            digest = hashlib.sha256()
            written = 0
            handle = None
            complete = False
            try:
                async with self.session.get(url) as response:
                    if response.status != 200:
                        return response.status
                    handle = await run_in_thread(open, str(partial), "wb")
                    async for chunk in response.content.iter_chunked(DOWNLOAD_CHUNK):
                        if self.cancel:
                            return 0
                        await run_in_thread(handle.write, chunk)
                        digest.update(chunk)
                        written += len(chunk)
                complete = True
            except asyncio.CancelledError:
                raise
            except Exception as exc:
                dlog("download failed, %s: %s" % (safe, exc))
                return 0
            finally:
                if handle is not None:
                    handle.close()
                if not complete:
                    try:
                        os.remove(str(partial))
                    except OSError:
                        pass
            try:
                await run_in_thread(retry_locked, lambda: os.replace(str(partial),
                                                                     str(destination)))
            except OSError as exc:
                dlog("download not moved into place, %s: %s" % (safe, exc))
                return 0
            self.files += 1
            self.bytes += written
            self.kind_files[kind] = self.kind_files.get(kind, 0) + 1
            async with self.file_lock:
                self.file_rows.append((safe, kind, written, str(destination), url,
                                       digest.hexdigest(), now_iso()))
                pending = len(self.file_rows)
            self.resolved.add("file:%s" % safe)
            if pending >= 200:
                await self._flush_files()
            return 200

        async def _fresh_url(self, url, kind, cid, mid):
            http = getattr(bot, "http", None)
            if kind != "attachments" or not cid or not mid or http is None:
                return None
            await self.gov.acquire()
            try:
                data = await http.logs_from(cid, 1, around=mid)
            except Exception as exc:
                return None if status_of(exc) in (401, 403, 404) else False
            base = url.split("?", 1)[0]
            for raw in data or []:
                files = list(raw.get("attachments") or [])
                for forward in forwards_of(raw):
                    files.extend(forward.get("attachments") or [])
                for found in files:
                    if str(found.get("url") or "").split("?", 1)[0] == base:
                        return found["url"]
            return None

        async def _flush_files(self, force=False):
            async with self.file_lock:
                if not self.file_rows or (not force and len(self.file_rows) < 200):
                    return
                rows = self.file_rows
                self.file_rows = []
            payload = dict(EMPTY_ROWS)
            payload["files"] = rows
            try:
                await run_in_thread(self.store.flush, payload)
            except Exception:
                dlog("file row flush failed\n%s" % traceback.format_exc())

        def _ingest(self, message, buf, cid, gid, label, raw=None):
            want = self.options["content"]
            mid = int(getattr(message, "id", 0) or 0)
            parts = raw.get("components") if isinstance(raw, dict) else None
            if parts is None:
                parts = []
                for component in getattr(message, "components", None) or []:
                    try:
                        parts.append(component.to_dict())
                    except Exception:
                        parts.append({"repr": str(component)})
            layout_text, layout_media = [], []
            walk_components(parts, layout_text, layout_media)
            forwards = forwards_of(raw)
            stored_parts = list(parts)
            extras = []
            for forward in forwards:
                inner_text = []
                walk_components(forward.get("components"), inner_text, layout_media)
                stored_parts.extend(forward.get("components") or [])
                body = forward.get("content") or "\n".join(inner_text)
                extras.append(("[forwarded] %s" % body).rstrip())
            question = poll_text(raw)
            if question:
                extras.append("[poll] %s" % question)
            content = (getattr(message, "content", "") or ""
                       or "\n".join(layout_text))
            content = "\n".join(([content] if content else []) + extras)
            if not content:
                content = placeholder_text(message)
            attachments = list(getattr(message, "attachments", None) or [])
            embeds = list(getattr(message, "embeds", None) or [])
            for forward in forwards:
                attachments.extend(Bare(item) for item in forward.get("attachments") or [])
                embeds.extend(Bare(item) for item in forward.get("embeds") or [])
            if self.options["raw"] and isinstance(raw, dict):
                buf.payloads.append(json.dumps(raw, ensure_ascii=False))
            author = getattr(message, "author", None)
            aid = int(getattr(author, "id", 0) or 0) if author is not None else 0
            who = str(getattr(author, "name", "") or "")

            if want.get("messages"):
                reference = getattr(message, "reference", None)
                reply_to = int(getattr(reference, "message_id", 0) or 0) \
                    if reference is not None and not forwards else 0
                buf.messages.append((
                    iso(getattr(message, "created_at", None)), label, who,
                    reply_to or "", iso(getattr(message, "edited_at", None)) or "",
                    content, mid, cid, gid, aid,
                    1 if getattr(message, "pinned", False) else 0,
                    len(attachments), len(embeds)))

            if want.get("authors") and author is not None and aid:
                row = buf.authors.get(aid)
                if row is None:
                    avatar = getattr(author, "avatar", None)
                    avatar_url = str(getattr(avatar, "url", "") or "") if avatar else ""
                    local = None
                    if self.options["download_avatars"] and avatar_url:
                        local = self._queue_download(
                            small_avatar(avatar_url), "avatars",
                            "%d.%s" % (aid, media_ext(avatar_url, "png")),
                            buf, cid, mid)
                    buf.authors[aid] = [
                        who, str(getattr(author, "display_name", "") or ""),
                        1 if getattr(author, "bot", False) else 0, 1, aid,
                        avatar_url, local]
                else:
                    row[3] += 1

            if want.get("attachments"):
                for attachment in attachments:
                    url = str(getattr(attachment, "url", "") or "")
                    att_id = int(getattr(attachment, "id", 0) or 0) or mid
                    name = str(getattr(attachment, "filename", "") or "")
                    local = None
                    if self.options["download_files"] and url:
                        local = self._queue_download(
                            url, "attachments",
                            "%d_%s" % (att_id, name or "file"), buf, cid, mid)
                    buf.attachments.append((
                        name, int(getattr(attachment, "size", 0) or 0),
                        str(getattr(attachment, "content_type", "") or ""),
                        local, url, mid, att_id, cid,
                        int(getattr(attachment, "width", 0) or 0),
                        int(getattr(attachment, "height", 0) or 0), None))

            if want.get("embeds"):
                for index, embed in enumerate(embeds):
                    try:
                        payload = json.dumps(embed.to_dict())
                    except Exception:
                        try:
                            payload = json.dumps(vars(embed), default=str)
                        except Exception:
                            payload = json.dumps({"repr": str(embed)})
                    buf.embeds.append((mid, payload, cid, index))

            if want.get("components"):
                if stored_parts:
                    webhook = int(getattr(message, "webhook_id", 0) or 0)
                    buf.components.append((
                        mid, webhook or None,
                        json.dumps(stored_parts, ensure_ascii=False, default=str), cid))

            if want.get("reactions"):
                for reaction in getattr(message, "reactions", None) or []:
                    emoji = getattr(reaction, "emoji", None)
                    buf.reactions.append((
                        str(emoji), int(getattr(reaction, "count", 0) or 0), mid,
                        int(getattr(emoji, "id", 0) or 0)))

            if want.get("links") and (content or layout_media):
                for url in set(URL_RE.findall(content) + layout_media):
                    domain = ""
                    try:
                        domain = url.split("//", 1)[1].split("/", 1)[0].lower()
                    except Exception:
                        pass
                    buf.links.append((domain, url, mid, cid))

            if want.get("emojis") and content:
                for animated, name, digits in EMOJI_RE.findall(content):
                    emoji_id = int(digits)
                    extension = "gif" if animated else "png"
                    url = "https://cdn.discordapp.com/emojis/%d.%s" % (emoji_id,
                                                                      extension)
                    row = buf.emojis.get(emoji_id)
                    if row is None:
                        local = None
                        if self.options["download_files"]:
                            local = self._queue_download(
                                url, "emojis",
                                "%s_%d.%s" % (name, emoji_id, extension),
                                buf, cid, mid)
                        buf.emojis[emoji_id] = [
                            name, 1 if animated else 0, 1, local, emoji_id, gid,
                            url]
                    else:
                        row[2] += 1

            if want.get("stickers"):
                for sticker in getattr(message, "stickers", None) or []:
                    sticker_id = int(getattr(sticker, "id", 0) or 0)
                    url = str(getattr(sticker, "url", "") or "")
                    name = str(getattr(sticker, "name", "") or "sticker")
                    extension = sticker_ext(sticker, url)
                    local = None
                    if self.options["download_files"] and url:
                        local = self._queue_download(
                            url, "stickers",
                            "%d_%s.%s" % (sticker_id, name, extension),
                            buf, cid, mid)
                    buf.stickers.append((name, extension, local, sticker_id, url))

            buf.n += 1

    async def archivist_live(message):
        try:
            job = runtime.get("job")
            if stale() or job is None or job.status not in ACTIVE or job.cancel \
                    or not job.live_on or job.store is None:
                return
            job.take_live(message)
        except Exception:
            dlog("live message not saved\n%s" % traceback.format_exc())

    if previous_runtime.get("live_listener") is not None:
        try:
            bot.remove_listener(previous_runtime["live_listener"], "on_message")
        except Exception:
            pass
    runtime["live_listener"] = archivist_live
    try:
        bot.add_listener(archivist_live, "on_message")
    except Exception:
        dlog("could not listen for new messages\n%s" % traceback.format_exc())

    # NightyKit 1 by rzxu. Paste inside your main function, above your tab code.
    import asyncio as nk_asyncio
    import html as nk_html
    import inspect as nk_inspect
    import json as nk_json

    NK_V = 3
    NK = getattr(UI, "_nk", None)
    if not isinstance(NK, dict) or not isinstance(NK.get("views"), dict):
        NK = {"views": {}, "on": {}, "sid": [None]}
        UI._nk = NK

    NK_JS = r'''(function(){
var V=3,MARK='⁣nk:';
if(window.NK&&window.NK.v>=V)return;
var old=window.NK,NK={v:V,specs:(old&&old.specs)||{},hosts:new Map(),pops:{}};
if(old){try{old.obs&&old.obs.disconnect();old.hosts&&old.hosts.forEach(function(h,p){h.remove();p.removeAttribute('data-nk-p')})}catch(e){}}
window.NK=NK;
var st=document.getElementById('nk-style')||document.createElement('style');st.id='nk-style';
st.textContent='[data-nk-p]{display:none!important}[data-nk-host]{display:block;width:100%;min-width:0;flex:1 1 100%;align-self:stretch}'+
'[data-nk-bare]{background:transparent!important;border-color:transparent!important;box-shadow:none!important;outline:none!important;backdrop-filter:none!important;-webkit-backdrop-filter:none!important;padding:0!important}'+
'[data-nk-bare]::before,[data-nk-bare]::after{display:none!important}';
(document.head||document.documentElement).appendChild(st);
function val(t){if(!t)return null;if(t.type==='checkbox'||t.type==='radio')return !!t.checked;if('value' in t&&t.tagName!=='BUTTON'&&t.tagName!=='LI')return t.value;var d=t.getAttribute('data-nk-value');return d==null?null:d}
NK.call=function(k,n,v){
 try{return Promise.resolve(window.pywebview.api.customCallback('_nk_cb',String(k),String(n),JSON.stringify(v===undefined?null:v))).then(function(r){if(typeof r==='string'){try{return JSON.parse(r)}catch(e){}}return r==null?null:r})}
 catch(e){console.error('NightyKit call failed',e);return Promise.resolve(null)}
};
function unit(k,root,host){
 var u={key:k,root:root,host:host,on:[],clean:[]};
 u.api={key:k,root:root,host:host,call:function(n,v){return NK.call(k,n,v)},on:function(f){u.on.push(f)},cleanup:function(f){u.clean.push(f)},close:function(){NK.close(k)},
  $:function(s){return root.querySelector(s)},$$:function(s){return Array.prototype.slice.call(root.querySelectorAll(s))}};
 return u;
}
function wire(u){
 var r=u.root;
 r.addEventListener('click',function(e){var t=e.target&&e.target.closest?e.target.closest('[data-nk-click]'):null;if(t&&r.contains(t))NK.call(u.key,t.getAttribute('data-nk-click'),val(t))});
 r.addEventListener('change',function(e){var t=e.target,n=t&&t.getAttribute&&t.getAttribute('data-nk-change');if(n)NK.call(u.key,n,val(t))});
 r.addEventListener('input',function(e){var t=e.target,n=t&&t.getAttribute&&t.getAttribute('data-nk-input');if(n)NK.call(u.key,n,val(t))});
}
function clean(u){if(!u)return;var c=u.clean.splice(0);for(var i=0;i<c.length;i++)try{c[i]()}catch(e){console.error(e)}u.on.length=0}
function run(u,js){if(!js)return;try{new Function('nk',js)(u.api)}catch(e){console.error('NightyKit script error ('+u.key+')',e)}}
function scroller(h){for(var e=h.parentElement;e&&e!==document.body;e=e.parentElement){var mh=getComputedStyle(e).maxHeight;if(mh&&mh!=='none'&&parseFloat(mh)>0)return e}return null}
function fit(h){
 var s=NK.specs[h.__nk]||{},el=s.mode==='frame'?h.__nkFrame:h;if(!el)return;
 if(s.height){el.style.height=typeof s.height==='number'?s.height+'px':s.height;return}
 if(!s.fill||!h.isConnected)return;
 var v=scroller(h),m=h.closest('main'),b;
 if(v)b=v.getBoundingClientRect().top+parseFloat(getComputedStyle(v).maxHeight)-(parseFloat(getComputedStyle(v).paddingBottom)||0);
 else b=m?m.getBoundingClientRect().bottom-(parseFloat(getComputedStyle(m).paddingBottom)||0):innerHeight;
 b=Math.min(innerHeight,b);
 el.style.height=Math.max(s.min||240,Math.floor(b-h.getBoundingClientRect().top-(s.gap==null?16:s.gap)))+'px';
}
NK.fit=function(){NK.hosts.forEach(function(h){fit(h)})};
var PRE='<script>(function(){var P=parent,H=[],nk=window.nk={busy:null,onpending:null,'+
 'call:function(n,v){try{return P.NK.callFrom(window,n,v)}catch(e){return Promise.resolve(null)}},'+
 'on:function(f){H.push(f)},swap:function(){try{P.NK.swapFrom(window)}catch(e){}}};'+
 'addEventListener("message",function(e){if(e.source!==P)return;var d=e.data;if(d&&d.__nk==="pending"){nk.onpending&&nk.onpending();return}'+
 'for(var i=0;i<H.length;i++)try{H[i](d)}catch(x){console.error(x)}})})()<\/script>';
function pre(html){
 html=String(html||'');
 var m=/<head[^>]*>/i.exec(html);if(m)return html.slice(0,m.index+m[0].length)+PRE+html.slice(m.index+m[0].length);
 m=/<!doctype[^>]*>/i.exec(html);if(m)return html.slice(0,m.index+m[0].length)+PRE+html.slice(m.index+m[0].length);
 return PRE+html;
}
function frameOf(w){var f=null;NK.hosts.forEach(function(h){if(h.__nkFrame&&h.__nkFrame.contentWindow===w)f=h});return f}
NK.callFrom=function(w,n,v){var h=frameOf(w);return h?NK.call(h.__nk,n,v):Promise.resolve(null)};
NK.swapFrom=function(w){var h=frameOf(w);if(h&&h.__nkPending){var s=h.__nkPending;h.__nkPending=null;h.__nkSig=JSON.stringify(s);h.__nkFrame.srcdoc=pre(s.html)}};
function busy(f){try{var w=f.contentWindow;return !!(w&&w.nk&&typeof w.nk.busy==='function'&&w.nk.busy())}catch(e){return false}}
function render(h,s,soft,force){
 var sig=JSON.stringify(s);if(h.__nkSig===sig&&!force)return;h.__nkSig=sig;
 if(s.mode==='frame'){
  var f=h.__nkFrame;
  if(!f){
   f=document.createElement('iframe');f.title=s.title||'';if(s.cls)f.className=s.cls;f.setAttribute('allow','clipboard-write; autoplay');
   f.style.cssText='display:block;width:100%;height:100%;border:0;outline:0;background:transparent;color-scheme:light;overflow:hidden'+(s.style?';'+s.style:'');
   h.__nkFrame=f;f.addEventListener('load',function(){fit(h)});h.appendChild(f);
  }else if(soft&&busy(f)){h.__nkSig=null;h.__nkPending=s;try{f.contentWindow.postMessage({__nk:'pending'},'*')}catch(e){}return}
  h.__nkPending=null;f.srcdoc=pre(s.html);fit(h);return;
 }
 clean(h.__nkU);
 var root=s.mode==='plain'?h:(h.shadowRoot||h.attachShadow({mode:'open'}));
 if(!h.__nkU||h.__nkU.root!==root){h.__nkU=unit(h.__nk,root,h);wire(h.__nkU)}
 root.innerHTML=(s.mode==='plain'?'':'<style>:host{display:block}</style>')+(s.css?'<style>'+s.css+'</style>':'')+(s.html||'');
 run(h.__nkU,s.js);fit(h);
}
function keyOf(p){var t=p.textContent;return t&&t.charCodeAt(0)===0x2063&&t.lastIndexOf(MARK,0)===0?t.slice(MARK.length).trim():null}
function drop(p){
 var h=NK.hosts.get(p);if(!h)return;NK.hosts.delete(p);clean(h.__nkU);h.remove();
 if(p.isConnected)p.removeAttribute('data-nk-p');
 var c=h.__nkCard;if(c){var still=false;NK.hosts.forEach(function(x){if(x.__nkCard===c)still=true});if(!still)c.removeAttribute('data-nk-bare')}
}
function mount(p,k){
 var s=NK.specs[k];if(!s||!p.parentNode)return;
 p.setAttribute('data-nk-p','');
 var h=document.createElement('div');h.setAttribute('data-nk-host',k);h.__nk=k;
 p.parentNode.insertBefore(h,p.nextSibling);NK.hosts.set(p,h);
 if(s.bare){var c=p.closest('.card');if(c){c.setAttribute('data-nk-bare','');h.__nkCard=c}}
 render(h,s,false);
 [60,250,700,1500].forEach(function(t){setTimeout(function(){fit(h)},t)});
}
function check(p){
 var k=keyOf(p),h=NK.hosts.get(p);
 if(k===null){if(h)drop(p);return}
 if(h&&h.__nk===k&&h.parentNode===p.parentNode)return;
 if(h)drop(p);
 mount(p,k);
}
function scan(n){if(n.nodeType!==1)return;if(n.tagName==='P'){check(n);return}if(!n.firstElementChild)return;var ps=n.getElementsByTagName('p');for(var i=0;i<ps.length;i++)check(ps[i])}
NK.scan=function(){scan(document.body)};
NK.put=function(k,s,soft){
 NK.specs[k]=s;var hit=false;
 NK.hosts.forEach(function(h){if(h.__nk===k){hit=true;render(h,s,!!soft)}});
 if(!hit)NK.scan();
};
NK.load=function(all){for(var k in all)NK.specs[k]=all[k];NK.hosts.forEach(function(h){var s=NK.specs[h.__nk];if(s)render(h,s,true)});NK.scan()};
NK.send=function(k,d){
 NK.hosts.forEach(function(h){if(h.__nk!==k)return;if(h.__nkFrame){try{h.__nkFrame.contentWindow.postMessage(d,'*')}catch(e){}}else if(h.__nkU)h.__nkU.on.forEach(function(f){try{f(d)}catch(e){console.error(e)}})});
 var o=NK.pops[k];if(o&&o.__nkU)o.__nkU.on.forEach(function(f){try{f(d)}catch(e){console.error(e)}});
};
NK.popup=function(k,s){
 NK.close(k,true);
 var o=document.createElement('div');o.setAttribute('data-nk-pop',k);
 o.style.cssText='position:fixed;inset:0;z-index:2147483000;display:grid;place-items:center;background:'+(s.dim===false?'transparent':'rgba(0,0,0,.45)')+';opacity:0;transition:opacity .16s ease';
 var box=document.createElement('div');o.appendChild(box);
 var root=box.attachShadow({mode:'open'});
 root.innerHTML='<style>:host{display:block;transform:translateY(6px) scale(.98);transition:transform .2s cubic-bezier(.2,.8,.2,1)}:host(.on){transform:none}</style>'+(s.css?'<style>'+s.css+'</style>':'')+(s.html||'');
 document.body.appendChild(o);o.__nkU=unit(k,root,box);o.__nkOut=s.outside!==false;wire(o.__nkU);NK.pops[k]=o;
 run(o.__nkU,s.js);
 requestAnimationFrame(function(){o.style.opacity='1';box.classList.add('on')});
 var down=false;
 o.addEventListener('mousedown',function(e){down=e.target===o});
 o.addEventListener('mouseup',function(e){if(down&&e.target===o&&o.__nkOut)NK.close(k);down=false});
};
NK.close=function(k,now){
 var o=NK.pops[k];if(!o)return;delete NK.pops[k];clean(o.__nkU);
 if(now){o.remove();return}
 o.style.opacity='0';o.style.pointerEvents='none';setTimeout(function(){o.remove()},170);
};
addEventListener('keydown',function(e){if(e.key!=='Escape')return;var ks=Object.keys(NK.pops);for(var i=ks.length-1;i>=0;i--){if(NK.pops[ks[i]].__nkOut){NK.close(ks[i]);break}}});
addEventListener('resize',function(){NK.fit()});
NK.obs=new MutationObserver(function(ms){
 var gone=false;
 for(var i=0;i<ms.length;i++){
  var m=ms[i];
  if(m.type==='characterData'){var p=m.target.parentNode;if(p&&p.tagName==='P')check(p);continue}
  if(m.target.tagName==='P')check(m.target);
  var a=m.addedNodes;for(var j=0;j<a.length;j++)scan(a[j]);
  if(m.removedNodes.length)gone=true;
 }
 if(gone)NK.hosts.forEach(function(h,p){if(!p.isConnected||!h.isConnected)drop(p)});
});
NK.obs.observe(document.body||document.documentElement,{childList:true,subtree:true,characterData:true});
NK.scan();
})();'''

    NK_SENT = [False]

    def nk_esc(v):
        return nk_html.escape("" if v is None else str(v), quote=True)

    def nk_js(code):
        try:
            evaluate_js(code)
            return True
        except Exception:
            return False

    def nk_log(msg):
        try:
            print(msg, type_="ERROR")
        except TypeError:
            print(msg)

    def nk_route(key, name, value=None):
        fn = (UI._nk["on"].get(str(key)) or {}).get(str(name))
        if fn is None:
            return None
        try:
            v = nk_json.loads(value) if isinstance(value, str) else value
        except Exception:
            v = value
        try:
            try:
                ps = list(nk_inspect.signature(fn).parameters.values())
                takes = any(p.kind in (p.POSITIONAL_ONLY, p.POSITIONAL_OR_KEYWORD, p.VAR_POSITIONAL) for p in ps)
            except (TypeError, ValueError):
                takes = True
            out = fn(v) if takes else fn()
            if nk_inspect.isawaitable(out):
                loop = getattr(bot, "loop", None)
                try:
                    here = nk_asyncio.get_running_loop()
                except RuntimeError:
                    here = None
                if loop is not None and here is loop:
                    loop.create_task(out)
                elif loop is not None:
                    nk_asyncio.run_coroutine_threadsafe(out, loop)
                return None
            return None if out is None else nk_json.dumps(out)
        except Exception as e:
            nk_log(f"NightyKit: {key}.{name} failed: {e}")
            return None

    nk_route.__name__ = "_nk_cb"
    nk_route.__qualname__ = "_nk_cb"

    def nk_boot():
        try:
            callback_store.register(nk_route)
        except Exception:
            pass
        NK_SENT[0] = nk_js(NK_JS + ";window.NK&&NK.load(%s)" % nk_json.dumps(UI._nk["views"]))

    def nk_push(key, soft=False):
        if not NK_SENT[0]:
            nk_boot()
            return
        nk_js("window.NK&&NK.put(%s,%s,%s)" % (nk_json.dumps(key), nk_json.dumps(UI._nk["views"][key]), "true" if soft else "false"))

    def nk_view(parent, key, html="", css="", js="", mode="shadow", on=None, bare=False, fill=False, height=None, **extra):
        key = str(key)
        spec = {"mode": mode, "html": html, "css": css, "js": js, "bare": bool(bare), "fill": bool(fill), "height": height}
        spec.update(extra)
        UI._nk["views"][key] = spec
        UI._nk["on"][key] = dict(on or {})
        el = parent.create_ui_element(UI.Text, content="⁣nk:" + key)
        nk_push(key)
        return el

    def nk_set(key, soft=False, on=None, **changes):
        key = str(key)
        if key not in UI._nk["views"]:
            return
        UI._nk["views"][key].update(changes)
        if on is not None:
            UI._nk["on"][key] = dict(on)
        nk_push(key, soft)

    def nk_send(key, data):
        nk_js("window.NK&&NK.send(%s,%s)" % (nk_json.dumps(str(key)), nk_json.dumps(data)))

    def nk_popup(key, html, css="", js="", on=None, outside=True, dim=True):
        key = str(key)
        UI._nk["on"][key] = dict(on or {})
        if not NK_SENT[0]:
            nk_boot()
        nk_js("window.NK&&NK.popup(%s,%s)" % (nk_json.dumps(key), nk_json.dumps({"html": html, "css": css, "js": js, "outside": bool(outside), "dim": bool(dim)})))

    def nk_close(key):
        nk_js("window.NK&&NK.close(%s)" % nk_json.dumps(str(key)))

    def nk_listen():
        if not getattr(socketio, "_is_multi_listener_patched", False):
            plain_on = socketio.on
            socketio._event_registry = {}
            socketio._is_multi_listener_patched = True

            def nk_patched_on(message, namespace=None):
                def deco(func):
                    k = (message, namespace)
                    if k not in socketio._event_registry:
                        socketio._event_registry[k] = []

                        def nk_dispatch(*args, **kwargs):
                            for h in list(socketio._event_registry[k]):
                                try:
                                    ps = nk_inspect.signature(h).parameters.values()
                                    va = any(p.kind == p.VAR_POSITIONAL for p in ps)
                                    vk = any(p.kind == p.VAR_KEYWORD for p in ps)
                                    n = sum(1 for p in ps if p.kind in (p.POSITIONAL_ONLY, p.POSITIONAL_OR_KEYWORD))
                                    names = {p.name for p in ps}
                                    h(*(args if va else args[:n]), **(kwargs if vk else {a: b for a, b in kwargs.items() if a in names}))
                                except Exception as e:
                                    print(f"SIO Registry: Error running listener for '{message}': {e}")
                        if namespace:
                            plain_on(message, namespace=namespace)(nk_dispatch)
                        else:
                            plain_on(message)(nk_dispatch)
                    if getattr(func, "_is_cui_con", False):
                        socketio._event_registry[k] = [h for h in socketio._event_registry[k] if not getattr(h, "_is_cui_con", False)]
                    if func not in socketio._event_registry[k]:
                        socketio._event_registry[k].append(func)
                    return func
                return deco
            socketio.on = nk_patched_on

        def nk_con(*_):
            try:
                sid = request.sid
            except Exception:
                sid = None
            if sid is None or sid != UI._nk["sid"][0]:
                UI._nk["sid"][0] = sid
                nk_boot()
        nk_con._nk_con = True
        reg = getattr(socketio, "_event_registry", None)
        if isinstance(reg, dict):
            for k in list(reg):
                if k[0] == "connect":
                    reg[k] = [h for h in reg[k] if not getattr(h, "_nk_con", False)]
        socketio.on("connect")(nk_con)

    try:
        nk_listen()
    except Exception as e:
        nk_log(f"NightyKit: reconnect hook failed: {e}")
    nk_boot()

    def register_route():
        try:
            callback_store.register(nk_route)
        except Exception:
            dlog("callback route failed\n%s" % traceback.format_exc())

    register_route()

    PANEL_JS = r"""
var host = element.parentElement;
var previous = null;
document.body.appendChild(element);
try { (function () {
var raw = atob(payload);
var bytes = new Uint8Array(raw.length);
for (var i = 0; i < raw.length; i++) bytes[i] = raw.charCodeAt(i);
var data = JSON.parse(new TextDecoder('utf-8').decode(bytes));
var registry = window.ArchivistPanels = window.ArchivistPanels || {};
if (!document.getElementById('archivist-panel-style')) {
    var sheet = document.createElement('style');
    sheet.id = 'archivist-panel-style';
    sheet.textContent = '.archivist-scroll{scrollbar-width:thin;scrollbar-color:hsl(var(--heroui-default-300)) transparent;}' +
        '.archivist-scroll::-webkit-scrollbar{width:8px;}' +
        '.archivist-scroll::-webkit-scrollbar-track{background:transparent;}' +
        '.archivist-scroll::-webkit-scrollbar-thumb{background:hsl(var(--heroui-default-300));border-radius:8px;}' +
        '.archivist-scroll::-webkit-scrollbar-thumb:hover{background:hsl(var(--heroui-default-400));}';
    document.head.appendChild(sheet);
}
var swapping = !!(data.replace && registry[data.replace]);
if (swapping) registry[data.replace]();
if (data.kind === 'history') {
    Object.keys(registry).forEach(function (key) {
        if (key !== hook && registry[key] && registry[key].kind === 'history') registry[key]();
    });
}
previous = host ? host.style.overflow : '';
if (host) host.style.overflow = 'hidden';
var opener = document.activeElement;
function fit() {
    var box = host ? host.getBoundingClientRect() : null;
    if (!box || box.width <= 0 || box.height <= 0) return;
    element.style.inset = 'auto';
    element.style.left = box.left + 'px';
    element.style.top = box.top + 'px';
    element.style.width = box.width + 'px';
    element.style.height = box.height + 'px';
}
fit();
element.style.zIndex = '9990';
element.style.display = 'flex';
element.style.alignItems = 'center';
element.style.justifyContent = 'center';
window.addEventListener('resize', fit);
var TEXT = 'hsl(var(--heroui-foreground) / 0.9)';
var SOFT = 'hsl(var(--heroui-foreground) / 0.58)';
var LINE_COLOR = 'hsl(var(--heroui-default-200) / 0.5)';
var LINE = '1px solid ' + LINE_COLOR;
var RING = 'hsl(var(--heroui-foreground) / 0.4)';
var HOVER = 'hsl(var(--heroui-default-100))';
var RAISED = 'hsl(var(--heroui-default-100) / 0.7)';
var SURFACE = 'hsl(var(--heroui-background) / 0.96)';
var ACCENT = 'hsl(var(--heroui-primary))';
var SMALL = 'var(--heroui-font-size-small, 14px)';
var TINY = 'var(--heroui-font-size-tiny, 12px)';
var TRUNC = 'flex:1;min-width:0;overflow:hidden;text-overflow:ellipsis;white-space:nowrap;';
var BODY = 'flex:1;min-height:0;overflow-y:auto;overscroll-behavior:contain;margin:0 -8px;padding:12px 8px 4px;';
var FOOT = 'display:flex;align-items:center;gap:8px;min-height:56px;padding-top:12px;border-top:' + LINE + ';';
var FIELD = 'box-sizing:border-box;height:36px;padding:0 12px;border-radius:8px;border:' + LINE + ';background:transparent;color:inherit;font:inherit;outline:none;';
var finished = false;
var finish = function () { return null; };

function el(tag, css, text) {
    var node = document.createElement(tag);
    if (css) node.style.cssText = css;
    if (text !== undefined && text !== null) node.textContent = text;
    return node;
}

function send(value) {
    value.hook = hook;
    try { NK.call('archivist_source', 'result', [hook, JSON.stringify(value)]); } catch (e) {}
}

function teardown() {
    finished = true;
    document.removeEventListener('keydown', onKey, true);
    window.removeEventListener('resize', fit);
    if (host) host.style.overflow = previous;
    element.remove();
    delete registry[hook];
}

function close() {
    if (finished) return;
    var value = finish();
    if (value) send(value);
    teardown();
    try { if (opener && opener.focus) opener.focus(); } catch (e) {}
}
registry[hook] = teardown;
teardown.kind = data.kind;
window.ArchivistOpening = 0;

function hover(node, rest) {
    var calm = rest || 'transparent';
    node.addEventListener('mouseenter', function () { node.style.background = HOVER; });
    node.addEventListener('mouseleave', function () { if (document.activeElement !== node) node.style.background = calm; });
    node.addEventListener('focus', function () { node.style.background = HOVER; });
    node.addEventListener('blur', function () { node.style.background = calm; });
}

function button(label, action, tip, bordered) {
    var node = el('button', 'flex:none;min-width:32px;height:32px;padding:0 ' + (bordered ? '14px' : '8px') +
        ';border-radius:8px;background:transparent;color:inherit;font:inherit;cursor:pointer;white-space:nowrap;border:' +
        (bordered ? LINE : '1px solid transparent') + ';', label);
    if (tip) { node.title = tip; node.setAttribute('aria-label', tip); }
    hover(node);
    node.addEventListener('click', function (event) { event.stopPropagation(); action(); });
    return node;
}

function header(title, subtitle, back) {
    var bar = el('div', 'display:flex;align-items:center;gap:8px;min-height:44px;padding-bottom:12px;border-bottom:' + LINE + ';');
    if (back) {
        var arrow = button('‹', back, 'Back');
        arrow.style.cssText += 'font-size:24px;line-height:1;min-width:40px;height:40px;';
        bar.appendChild(arrow);
    }
    var titles = el('div', 'flex:1;min-width:0;');
    var name = el('div', TRUNC + 'display:block;font-size:var(--heroui-font-size-medium, 16px);font-weight:500;color:' + TEXT + ';', title);
    name.title = title;
    titles.appendChild(name);
    if (subtitle) titles.appendChild(el('div', TRUNC + 'display:block;margin-top:2px;color:' + SOFT + ';', subtitle));
    bar.appendChild(titles);
    var shut = button('×', close, 'Close');
    shut.style.cssText += 'font-size:28px;line-height:1;min-width:40px;height:40px;';
    bar.appendChild(shut);
    return bar;
}

function search(placeholder, onType) {
    var wrap = el('div', 'position:relative;flex:1;min-width:0;');
    var input = el('input', FIELD + 'width:100%;padding-right:36px;');
    input.placeholder = placeholder;
    var clear = el('button', 'position:absolute;right:4px;top:4px;width:28px;height:28px;border:none;border-radius:6px;background:transparent;color:' +
        SOFT + ';cursor:pointer;display:none;font:inherit;font-size:18px;line-height:1;', '×');
    clear.title = 'Clear';
    input.addEventListener('input', function () {
        clear.style.display = input.value ? 'block' : 'none';
        onType(input.value.trim().toLowerCase());
    });
    clear.addEventListener('click', function () {
        input.value = '';
        clear.style.display = 'none';
        onType('');
        input.focus();
    });
    wrap.appendChild(input);
    wrap.appendChild(clear);
    wrap.input = input;
    return wrap;
}

function scrollBox(extra) {
    var box = el('div', BODY + (extra || ''));
    box.className = 'archivist-scroll';
    return box;
}

function toolbar() {
    return el('div', 'display:flex;gap:8px;align-items:center;padding:12px 0;border-bottom:' + LINE + ';');
}

function makeRow(height, id) {
    var node = el('div', 'display:flex;align-items:center;gap:10px;min-height:' + height + 'px;padding:0 12px;border-radius:8px;cursor:pointer;outline:none;');
    node.tabIndex = 0;
    node.setAttribute('data-row', '1');
    if (id) node.setAttribute('data-id', id);
    hover(node);
    return node;
}

function check(state) {
    var ring = el('span', 'flex:none;width:14px;height:14px;border-radius:50%;box-sizing:border-box;display:grid;place-items:center;border:1.5px solid ' +
        (state ? ACCENT : RING) + ';');
    if (state) ring.appendChild(el('span', 'display:block;border-radius:50%;background:' + ACCENT + ';' +
        (state === true ? 'width:8px;height:8px;' : 'width:6px;height:2px;border-radius:1px;')));
    return ring;
}

function note(text) {
    return el('div', 'display:grid;place-items:center;min-height:120px;padding:0 12px;text-align:center;color:' + SOFT + ';', text);
}

function banner(notice) {
    var good = notice.kind === 'ok';
    var box = el('div', 'display:flex;align-items:center;gap:8px;margin-top:12px;padding:8px 12px;border-radius:8px;border:' + LINE +
        ';background:' + RAISED + ';');
    box.appendChild(el('span', 'flex:none;font-weight:700;color:hsl(var(--heroui-' + (good ? 'success' : 'danger') + '));', good ? '✓' : '!'));
    box.appendChild(el('span', TRUNC, notice.text));
    setTimeout(function () { box.remove(); }, 4000);
    return box;
}

function rows() {
    return Array.prototype.filter.call(panel.querySelectorAll('[data-row]'), function (n) { return n.tabIndex >= 0 && n.offsetParent !== null; });
}

var overlay = null;
function dismiss() {
    if (overlay) { overlay.remove(); overlay = null; }
}

function menu(x, y, items) {
    dismiss();
    var box = panel.getBoundingClientRect();
    overlay = el('div', 'position:absolute;inset:0;z-index:5;');
    var list = el('div', 'position:absolute;min-width:150px;padding:4px;border-radius:10px;border:' + LINE + ';background:' + SURFACE +
        ';box-shadow:0 8px 24px rgba(0,0,0,.35);');
    list.style.left = Math.max(4, Math.min(x - box.left, box.width - 160)) + 'px';
    list.style.top = Math.max(4, Math.min(y - box.top, box.height - 12 - 36 * items.length)) + 'px';
    items.forEach(function (item) {
        var entry = el('div', 'padding:8px 12px;border-radius:6px;cursor:' + (item.off ? 'default' : 'pointer') + ';' + (item.off ? 'opacity:.4;' : ''), item.label);
        if (item.off) entry.title = item.off;
        else {
            hover(entry);
            entry.addEventListener('click', function (event) { event.stopPropagation(); dismiss(); item.run(); });
        }
        list.appendChild(entry);
    });
    overlay.appendChild(list);
    overlay.addEventListener('mousedown', function (event) { if (event.target === overlay) dismiss(); });
    overlay.addEventListener('contextmenu', function (event) { event.preventDefault(); if (event.target === overlay) dismiss(); });
    panel.appendChild(overlay);
}

function shake(node) {
    try {
        node.animate([{ transform: 'translateX(0)' }, { transform: 'translateX(-6px)' }, { transform: 'translateX(6px)' },
                      { transform: 'translateX(-4px)' }, { transform: 'translateX(4px)' }, { transform: 'translateX(0)' }],
                     { duration: 320, easing: 'ease-out' });
    } catch (e) {}
}

function dialog(title, text, value, confirm, onConfirm, validate, problem) {
    dismiss();
    overlay = el('div', 'position:absolute;inset:0;z-index:5;display:flex;align-items:center;justify-content:center;border-radius:inherit;background:hsl(var(--heroui-background) / 0.5);');
    var box = el('div', 'width:calc(100% - 48px);max-width:340px;padding:16px;border-radius:10px;border:' + LINE + ';background:' + SURFACE +
        ';box-shadow:0 8px 24px rgba(0,0,0,.35);display:flex;flex-direction:column;gap:12px;');
    box.appendChild(el('div', 'font-weight:500;', title));
    if (text) box.appendChild(el('div', 'color:' + SOFT + ';', text));
    var input = null;
    var warn = el('div', 'display:none;align-items:center;gap:8px;font-size:' + SMALL + ';font-weight:500;color:hsl(var(--heroui-danger));');
    var warnIcon = el('span', 'flex:none;width:20px;height:20px;border-radius:50%;display:grid;place-items:center;font-size:13px;font-weight:700;' +
        'color:hsl(var(--heroui-background));background:hsl(var(--heroui-danger));', '!');
    var warnText = el('span', '', '');
    warn.appendChild(warnIcon);
    warn.appendChild(warnText);
    function complain(message) {
        warnText.textContent = message;
        warn.style.display = 'flex';
        if (input) input.style.borderColor = 'hsl(var(--heroui-danger))';
        shake(box);
        if (input) input.focus();
    }
    if (value !== null) {
        input = el('input', FIELD + 'width:100%;');
        input.value = value;
        input.addEventListener('input', function () { warn.style.display = 'none'; input.style.borderColor = LINE_COLOR; });
        box.appendChild(input);
    }
    box.appendChild(warn);
    var actions = el('div', 'display:flex;gap:8px;justify-content:flex-end;');
    var go = function () {
        var result = input ? input.value.trim() : true;
        var trouble = validate ? validate(result) : null;
        if (trouble) { complain(trouble); return; }
        dismiss();
        onConfirm(result);
    };
    actions.appendChild(button('Cancel', dismiss, null, true));
    actions.appendChild(button(confirm, go, null, true));
    box.appendChild(actions);
    overlay.appendChild(box);
    overlay.addEventListener('mousedown', function (event) { if (event.target === overlay) dismiss(); });
    panel.appendChild(overlay);
    if (input) {
        input.addEventListener('keydown', function (event) { if (event.key === 'Enter') { event.preventDefault(); go(); } });
        input.focus();
        input.setSelectionRange(input.value.length, input.value.length);
    }
    if (problem) setTimeout(function () { complain(problem); }, 30);
}

function nameProblem(name, current) {
    if (!name) return 'Type a name.';
    if (name === current) return 'That is already its name.';
    if (/[\\\/:*?"<>|]/.test(name)) return 'Names can’t contain \\ / : * ? " < > or |.';
    if (name === '.' || name === '..' || /[ .]$/.test(name)) return 'Names can’t end with a space or a dot.';
    return null;
}

function onKey(event) {
    if (event.key === 'Escape') {
        event.preventDefault();
        event.stopPropagation();
        if (overlay && overlay.busy) overlay.busy();
        else if (overlay) dismiss();
        else close();
        return;
    }
    if (overlay) return;
    var list = rows();
    var at = list.indexOf(document.activeElement);
    if (event.key === 'ArrowDown' || event.key === 'ArrowUp') {
        if (!list.length) return;
        event.preventDefault();
        var next = at < 0 ? 0 : Math.max(0, Math.min(list.length - 1, at + (event.key === 'ArrowDown' ? 1 : -1)));
        list[next].focus();
        list[next].scrollIntoView({ block: 'nearest' });
        return;
    }
    if ((event.key === ' ' || event.key === 'Enter') && at >= 0) { event.preventDefault(); list[at].click(); return; }
    if (event.key === 'Tab') {
        var all = Array.prototype.filter.call(panel.querySelectorAll('button, input, [data-row]'), function (n) { return n.tabIndex >= 0 && n.offsetParent !== null; });
        if (!all.length) return;
        var spot = all.indexOf(document.activeElement);
        if (event.shiftKey && spot <= 0) { event.preventDefault(); all[all.length - 1].focus(); }
        else if (!event.shiftKey && (spot < 0 || spot === all.length - 1)) { event.preventDefault(); all[0].focus(); }
    }
}

function dur(seconds) {
    var s = Math.max(0, Math.round(seconds));
    if (s < 60) return s + 's';
    if (s < 3600) return Math.floor(s / 60) + 'm ' + (s % 60) + 's';
    var h = Math.floor(s / 3600), m = Math.floor((s % 3600) / 60);
    if (h < 48) return h + 'h ' + m + 'm';
    return Math.floor(h / 24) + 'd ' + (h % 24) + 'h';
}

function num(n) { return Math.round(n).toLocaleString('en-US'); }

var listView = data.kind === 'picker' || data.kind === 'history' || data.kind === 'guide' || data.kind === 'settings';
var panel = el('section', 'position:relative;box-sizing:border-box;display:flex;flex-direction:column;width:min(' + (listView ? 440 : 380) +
    'px, calc(100% - 32px));max-height:calc(100% - 32px);' + (listView ? 'height:min(480px, calc(100% - 32px));' : '') +
    'font-size:' + SMALL + ';font-variant-numeric:tabular-nums;color:' + TEXT + ';');
panel.className = 'bg-slate-700/[0.3] card backdrop-blur-md rounded-lg p-4 shadow-2xl border-1 border-slate-700/[0.6]';
panel.style.borderColor = 'rgba(51, 65, 85, 0.4)';
panel.setAttribute('role', 'dialog');
panel.setAttribute('aria-modal', 'true');
element.textContent = '';
element.appendChild(panel);
if (!swapping) {
    element.style.opacity = '0';
    element.style.transition = 'opacity 120ms';
    setTimeout(function () { element.style.opacity = '1'; }, 0);
}
var pressed = false;
var quiet = false;
var lastPress = Date.now();
element.addEventListener('mousedown', function (event) {
    var now = Date.now();
    quiet = now - lastPress > 800;
    lastPress = now;
    pressed = event.target === element;
});
element.addEventListener('mouseup', function (event) {
    if (pressed && event.target === element && quiet) close();
    pressed = false;
});
document.addEventListener('keydown', onKey, true);

function picker() {
    var picked = {};
    var all = [];
    var query = '';
    var info = data.archived || {};
    var single = !!data.single;
    var chosen = data.chosen ? String(data.chosen) : '';
    data.groups.forEach(function (group) { group.rows.forEach(function (r) { picked[r.id] = !!r.on; all.push(r); }); });
    panel.appendChild(header(data.title, data.subtitle));
    if (data.notice) panel.appendChild(banner(data.notice));
    var bar = toolbar();
    var box = search('Search channels', function (q) { query = q; draw(); });
    bar.appendChild(box);
    if (!single) {
        bar.appendChild(button('Include all', function () { shown().forEach(function (r) { picked[r.id] = true; }); draw(); }, null, true));
        bar.appendChild(button('Skip all', function () { shown().forEach(function (r) { picked[r.id] = false; }); draw(); }, null, true));
    }
    panel.appendChild(bar);
    panel.appendChild(archivedRow());
    var body = scrollBox();
    panel.appendChild(body);
    var foot = el('div', FOOT + 'justify-content:space-between;');
    var count = el('span', TRUNC + 'color:' + SOFT + ';');
    foot.appendChild(count);
    var initial = chosen;
    function accept() {
        if (chosen && chosen !== initial) {
            finish = function () { var value = picks(); value.action = 'pick'; value.id = chosen; return value; };
        }
        close();
    }
    foot.appendChild(button('Done', single ? accept : close, null, true));
    panel.appendChild(foot);
    var parentOf = {}, threadCount = {}, closedGroup = {}, closedThreads = {};
    data.groups.forEach(function (group) {
        var top = null;
        group.rows.forEach(function (r) {
            if (r.indent) { parentOf[r.id] = top; if (top) threadCount[top] = (threadCount[top] || 0) + 1; }
            else top = r.id;
        });
        closedGroup[group.name] = group.folded === true || (group.name === 'Other threads and posts' && group.rows.length > 10);
    });
    Object.keys(threadCount).forEach(function (id) { closedThreads[id] = threadCount[id] > 5; });
    closedGroup.__locked = true;
    var saved = data.folds || {};
    Object.keys(saved.groups || {}).forEach(function (name) { if (name in closedGroup) closedGroup[name] = !!saved.groups[name]; });
    Object.keys(saved.threads || {}).forEach(function (id) { if (id in closedThreads) closedThreads[id] = !!saved.threads[id]; });

    function matches(r) { return !query || r.name.toLowerCase().indexOf(query) >= 0 || (r.kind && r.kind.indexOf(query) >= 0); }
    function shown() { return all.filter(matches); }
    function groupHead(name, list, total, locked, folded) {
        var head = el('div', 'display:flex;align-items:center;gap:8px;min-height:34px;margin:8px 0 4px;padding:0 10px;border-radius:8px;border:' +
            LINE + ';background:' + RAISED + ';cursor:pointer;user-select:none;font-weight:500;');
        hover(head, RAISED);
        var arrow = el('span', 'flex:none;width:18px;text-align:center;font-size:18px;line-height:1;color:' + SOFT + ';', folded ? '▸' : '▾');
        head.appendChild(arrow);
        if (!locked && !single) {
            var on = list.filter(function (r) { return picked[r.id]; }).length;
            var mark = check(on === list.length ? true : (on ? 'some' : false));
            mark.title = on === list.length ? 'Skip this whole group' : 'Include this whole group';
            mark.addEventListener('click', function (event) {
                event.stopPropagation();
                var value = on !== list.length;
                list.forEach(function (r) { picked[r.id] = value; });
                draw();
            });
            head.appendChild(mark);
        }
        head.appendChild(el('span', TRUNC, name));
        head.appendChild(el('span', 'flex:none;font-weight:400;font-size:' + TINY + ';color:' + SOFT + ';',
            locked || single ? String(locked ? total : list.length) : list.filter(function (r) { return picked[r.id]; }).length + ' of ' + list.length));
        return head;
    }
    function draw(keep) {
        body.textContent = '';
        var total = 0;
        data.groups.forEach(function (group) {
            var list = group.rows.filter(matches);
            if (!list.length) return;
            var folded = !query && closedGroup[group.name];
            total++;
            var head = groupHead(group.name, list, group.rows.length, false, folded);
            head.addEventListener('click', function () { closedGroup[group.name] = !closedGroup[group.name]; draw(); });
            body.appendChild(head);
            if (folded) return;
            list.forEach(function (r) {
                if (r.indent && !query && parentOf[r.id] && closedThreads[parentOf[r.id]]) return;
                var line = makeRow(34, r.id);
                line.style.paddingLeft = (12 + 20 * r.indent) + 'px';
                var marked = single ? chosen === r.id : picked[r.id];
                line.style.opacity = single || marked ? '1' : '0.5';
                line.setAttribute('role', single ? 'radio' : 'checkbox');
                line.setAttribute('aria-checked', marked ? 'true' : 'false');
                line.appendChild(check(marked));
                var name = el('span', 'flex:1;min-width:0;display:-webkit-box;-webkit-line-clamp:2;-webkit-box-orient:vertical;overflow:hidden;' +
                    'white-space:normal;word-break:break-word;line-height:1.3;padding:5px 0;', r.name);
                name.title = r.name;
                line.appendChild(name);
                if (r.kind) line.appendChild(el('span', 'flex:none;font-size:' + TINY + ';color:' + SOFT + ';', r.kind));
                if (threadCount[r.id] && !query) {
                    var fold = el('button', 'flex:none;display:flex;align-items:center;gap:4px;border:' + LINE + ';background:transparent;color:' + SOFT +
                        ';font:inherit;font-size:' + TINY + ';cursor:pointer;padding:2px 8px;border-radius:6px;');
                    fold.appendChild(el('span', 'font-size:16px;line-height:1;', closedThreads[r.id] ? '▸' : '▾'));
                    fold.appendChild(el('span', '', threadCount[r.id] + (threadCount[r.id] === 1 ? ' thread' : ' threads')));
                    fold.title = closedThreads[r.id] ? 'Show its threads' : 'Hide its threads';
                    fold.addEventListener('click', function (event) { event.stopPropagation(); closedThreads[r.id] = !closedThreads[r.id]; draw(r.id); });
                    line.appendChild(fold);
                }
                line.addEventListener('click', function () {
                    if (single) {
                        chosen = r.id;
                        draw(r.id);
                        return;
                    }
                    picked[r.id] = !picked[r.id];
                    draw(r.id);
                });
                body.appendChild(line);
            });
        });
        var locked = (data.locked || []).filter(matches);
        if (locked.length) {
            total++;
            var folded = !query && closedGroup.__locked;
            var head = groupHead("Can't be archived", locked, locked.length, true, folded);
            head.addEventListener('click', function () { closedGroup.__locked = !closedGroup.__locked; draw(); });
            body.appendChild(head);
            if (!folded) {
                body.appendChild(el('div', 'padding:4px 12px 6px;font-size:' + TINY + ';color:' + SOFT + ';',
                    "You don't have access to read these, so they're left out."));
                locked.forEach(function (r) {
                    var line = makeRow(30);
                    line.style.cursor = 'default';
                    line.style.opacity = '0.5';
                    line.tabIndex = -1;
                    line.appendChild(el('span', TRUNC, r.name));
                    if (r.kind) line.appendChild(el('span', 'flex:none;font-size:' + TINY + ';color:' + SOFT + ';', r.kind));
                    body.appendChild(line);
                });
            }
        }
        if (!total) body.appendChild(note(query ? 'No channels match "' + query + '".' : 'This server has no readable channels.'));
        var current = all.filter(function (r) { return r.id === chosen; })[0];
        count.textContent = single ? (current ? 'Chosen: ' + current.name : 'Pick the channel to archive.')
            : all.filter(function (r) { return picked[r.id]; }).length + ' of ' + all.length + ' included.';
        if (keep) {
            var again = body.querySelector('[data-id="' + keep + '"]');
            if (again) again.focus();
        }
    }
    function picks() {
        if (single) return { folds: { groups: closedGroup, threads: closedThreads } };
        return { skip: all.filter(function (r) { return !picked[r.id]; }).map(function (r) { return r.id; }),
                 folds: { groups: closedGroup, threads: closedThreads } };
    }
    function archivedRow() {
        var wrap = el('div', 'display:flex;align-items:center;gap:10px;padding:10px 2px;border-bottom:' + LINE + ';font-size:' + TINY + ';color:' + SOFT + ';');
        if (info.listed) {
            wrap.appendChild(el('span', 'flex:1;min-width:0;', (info.count
                ? info.count + (info.count === 1 ? ' archived thread is listed.' : ' archived threads are listed.')
                : 'No archived threads you can read.') + ' Newer ones are added when the run starts.'));
            return wrap;
        }
        wrap.appendChild(el('span', 'flex:1;min-width:0;', "Discord only sends open threads, so archived ones aren't listed yet. A run still adds them."));
        var go = button('Find them', find, 'List the archived threads now', true);
        go.style.cssText += 'font-size:' + TINY + ';height:28px;padding:0 10px;';
        wrap.appendChild(go);
        return wrap;
    }
    function find() {
        var value = picks();
        value.action = 'find';
        send(value);
        finish = function () { var later = picks(); later.action = 'stop_find'; return later; };
        dismiss();
        overlay = el('div', 'position:absolute;inset:0;z-index:5;display:flex;align-items:center;justify-content:center;border-radius:inherit;background:hsl(var(--heroui-background) / 0.5);');
        var card = el('div', 'width:calc(100% - 48px);max-width:320px;padding:16px;border-radius:10px;border:' + LINE + ';background:' + SURFACE +
            ';box-shadow:0 8px 24px rgba(0,0,0,.35);display:flex;flex-direction:column;gap:10px;');
        card.appendChild(el('div', 'font-weight:500;', 'Finding archived threads'));
        var words = el('div', 'color:' + SOFT + ';', '');
        card.appendChild(words);
        var track = el('div', 'height:6px;border-radius:999px;overflow:hidden;border:' + LINE + ';background:' + RAISED + ';');
        var fillBar = el('div', 'height:100%;width:0;border-radius:999px;background:' + ACCENT + ';transition:width .3s;');
        track.appendChild(fillBar);
        card.appendChild(track);
        var started = Date.now();
        var timer = null;
        var step = { done: 0, total: info.parents || 0 };
        var eta = null;
        var aged = started;
        function age() {
            var now = Date.now();
            if (eta !== null) eta = Math.max(0, eta - (now - aged) / 1000);
            aged = now;
        }
        function tick() {
            if (finished) { clearInterval(timer); delete window.ArchivistFindProgress; return; }
            age();
            var spent = (Date.now() - started) / 1000;
            if (step.done > 0 && step.total && eta !== null) {
                words.textContent = 'Channel ' + Math.min(step.done + 1, step.total) + ' of ' + step.total +
                    (step.done < step.total ? ', about ' + dur(Math.max(5, Math.round(eta / 5) * 5)) + ' left.' : ', finishing up.');
            } else {
                words.textContent = 'Checking ' + (step.total || 'every') + ' channels, ' + Math.round(spent) + 's so far.';
            }
            fillBar.style.width = (step.total ? Math.round(100 * step.done / step.total) : 0) + '%';
        }
        window.ArchivistFindProgress = function (done, total) {
            age();
            step.done = done;
            step.total = total;
            if (done > 0 && total) {
                var fresh = (Date.now() - started) / 1000 / done * (total - done);
                eta = eta === null ? fresh : eta * 0.7 + fresh * 0.3;
            }
            tick();
        };
        tick();
        timer = setInterval(tick, 1000);
        var actions = el('div', 'display:flex;justify-content:flex-end;');
        actions.appendChild(button('Cancel', close, null, true));
        card.appendChild(actions);
        overlay.appendChild(card);
        overlay.busy = close;
        panel.appendChild(overlay);
    }
    finish = picks;
    draw();
    box.input.focus();
}

function history() {
    var query = '';
    function find(path) { return data.folders.filter(function (f) { return f.path === path; })[0]; }
    function renameBox(f, value, problem) {
        dialog('Rename folder', null, value, 'Rename', function (name) {
            send({ action: 'rename', path: f.path, name: name });
        }, function (name) { return nameProblem(name, f.name); }, problem);
    }
    function actionsFor(f, event) {
        menu(event.clientX, event.clientY, [
            { label: 'Open folder', run: function () { send({ action: 'open', path: f.path }); } },
            { label: 'Download HTML',
              run: function () { send({ action: 'html', path: f.path }); } },
            { label: 'Rename', off: f['default'] ? "The default folder can't be renamed." : (f.status === 'Active' ? 'Wait for the archive to finish first.' : null),
              run: function () { renameBox(f, f.name); } },
            { label: 'Delete', off: f['default'] ? "The default folder can't be deleted." : (f.status === 'Active' ? 'Wait for the archive to finish first.' : null),
              run: function () {
                  dialog('Delete ' + f.name + '?', 'Everything Archivist saved here goes to the Recycle Bin. Other files in the folder stay where they are.',
                      null, 'Move to Recycle Bin', function () { send({ action: 'delete', path: f.path }); });
              } }
        ]);
    }
    function list() {
        panel.textContent = '';
        overlay = null;
        query = '';
        panel.appendChild(header('Archive history', 'Every folder Archivist has saved to.'));
        var bar = toolbar();
        var box = search('Search folders', function (q) { query = q; draw(); });
        bar.appendChild(box);
        panel.appendChild(bar);
        var notice = data.notice && (data.notice.kind === 'ok' || !data.notice.path) ? data.notice : null;
        data.notice = data.notice && data.notice.kind === 'error' && data.notice.path ? data.notice : null;
        if (notice) {
            var good = notice.kind === 'ok';
            var banner = el('div', 'display:flex;align-items:center;gap:8px;margin-top:12px;padding:8px 12px;border-radius:8px;border:' + LINE +
                ';background:' + RAISED + ';', '');
            banner.appendChild(el('span', 'flex:none;font-weight:700;color:hsl(var(--heroui-' + (good ? 'success' : 'danger') + '));', good ? '✓' : '!'));
            banner.appendChild(el('span', TRUNC, notice.text));
            panel.appendChild(banner);
            setTimeout(function () { banner.remove(); }, 4000);
        }
        var body = scrollBox();
        panel.appendChild(body);
        function draw() {
            body.textContent = '';
            if (!data.folders.length) { body.appendChild(note('Nothing archived yet. Folders appear here after the first run.')); return; }
            var hits = data.folders.filter(function (f) { return !query || (f.name + ' ' + f.path).toLowerCase().indexOf(query) >= 0; });
            if (!hits.length) { body.appendChild(note('No folders match "' + query + '".')); return; }
            hits.forEach(function (f) {
                var line = makeRow(52);
                line.style.cssText += 'flex-direction:column;align-items:stretch;justify-content:center;gap:3px;padding:8px 12px;box-sizing:border-box;';
                var top = el('div', 'display:flex;align-items:center;gap:10px;min-width:0;');
                var name = el('span', TRUNC + 'font-weight:500;', f.name);
                name.title = f.path;
                top.appendChild(name);
                top.appendChild(el('span', 'flex:none;' + (f.status === 'Active' ? 'font-weight:500;color:' + ACCENT + ';' : 'color:' + SOFT + ';'), f.status));
                line.appendChild(top);
                var sub = el('div', TRUNC + 'display:block;color:' + SOFT + ';', f.line);
                sub.title = f.path;
                line.appendChild(sub);
                if (f.missing) {
                    line.style.opacity = '0.5';
                    line.style.cursor = 'default';
                    line.tabIndex = -1;
                } else {
                    var timer = null;
                    line.title = 'Click to see what it holds. Double-click to open it. Right-click for more.';
                    line.addEventListener('click', function () {
                        if (timer) { clearTimeout(timer); timer = null; send({ action: 'open', path: f.path }); return; }
                        timer = setTimeout(function () { timer = null; detail(f, 'channels'); }, 250);
                    });
                    line.addEventListener('contextmenu', function (event) {
                        event.preventDefault();
                        if (timer) { clearTimeout(timer); timer = null; }
                        actionsFor(f, event);
                    });
                }
                body.appendChild(line);
            });
        }
        draw();
        box.input.focus();
        var pending = data.notice;
        data.notice = null;
        if (pending && pending.path) {
            var target = find(pending.path);
            if (target) renameBox(target, pending.value || target.name, pending.text);
        }
    }
    var KINDS = [['channels', 'Channels'], ['authors', 'People'], ['attachments', 'Attachments'], ['emojis', 'Emojis'],
                 ['links', 'Links'], ['stickers', 'Stickers']];
    function detail(f, kind) {
        panel.textContent = '';
        overlay = null;
        query = '';
        panel.appendChild(header('Archive history / ' + f.name, null, list));
        panel.appendChild(el('div', 'padding-top:12px;color:' + SOFT + ';', f.summary));
        var chips = el('div', 'display:flex;flex-wrap:wrap;gap:6px;padding-top:12px;');
        KINDS.forEach(function (pair) {
            var total = pair[0] === 'channels' ? f.channels.length : ((f.totals || {})[pair[0]] || 0);
            if (!total && pair[0] !== 'channels') return;
            var chip = el('button', 'height:28px;padding:0 10px;border-radius:999px;cursor:pointer;font:inherit;font-size:' + TINY + ';color:inherit;border:' +
                LINE + ';background:' + (pair[0] === kind ? RAISED : 'transparent') + ';' + (pair[0] === kind ? 'font-weight:500;' : ''),
                pair[1] + ' ' + num(total));
            chip.addEventListener('click', function () {
                if (pair[0] === kind) return;
                if (pair[0] === 'channels' || (f.lists && f.lists[pair[0]])) detail(f, pair[0]);
                else { chip.textContent = 'Loading...'; send({ action: 'lists', path: f.path, kind: pair[0] }); }
            });
            chips.appendChild(chip);
        });
        panel.appendChild(chips);
        var bar = toolbar();
        var box = search(kind === 'channels' ? 'Search channels' : 'Search this list', function (q) { query = q; draw(); });
        bar.appendChild(box);
        panel.appendChild(bar);
        var body = scrollBox();
        panel.appendChild(body);
        var foot = el('div', FOOT);
        var count = el('span', TRUNC + 'color:' + SOFT + ';');
        foot.appendChild(count);
        foot.appendChild(button('Open folder', function () { send({ action: 'open', path: f.path }); }, null, true));
        foot.appendChild(button('Download HTML', function () { send({ action: 'html', path: f.path }); }, null, true));
        foot.appendChild(button('Use this folder', function () { finish = function () { return { action: 'use', path: f.path }; }; close(); }, null, true));
        panel.appendChild(foot);
        var items = kind === 'channels'
            ? f.channels.map(function (c) { return { name: c.name, value: c.messages, tip: c.server ? c.name + ' in ' + c.server : c.name }; })
            : (f.lists[kind] || []);
        function draw() {
            body.textContent = '';
            var hits = items.filter(function (c) { return !query || (c.search || c.name).toLowerCase().indexOf(query) >= 0; });
            if (!hits.length) { body.appendChild(note(query ? 'Nothing matches "' + query + '".' : 'Nothing saved yet.')); }
            hits.forEach(function (c) {
                var line = makeRow(34);
                line.style.cursor = 'default';
                var name = el('span', TRUNC, c.name);
                name.title = c.tip || c.name;
                line.appendChild(name);
                if (c.value) line.appendChild(el('span', 'flex:none;max-width:45%;overflow:hidden;text-overflow:ellipsis;white-space:nowrap;text-align:right;color:' + SOFT + ';', c.value));
                body.appendChild(line);
            });
            var shownCount = kind === 'channels' ? f.channels.length : ((f.totals || {})[kind] || items.length);
            count.textContent = items.length < shownCount ? 'Showing ' + num(items.length) + ' of ' + num(shownCount) + '.' : num(items.length) + ' shown.';
        }
        draw();
        box.input.focus();
    }
    var opened = data.open ? find(data.open) : null;
    if (opened && data.view) detail(opened, data.view);
    else list();
}

function guide() {
    panel.appendChild(header('How to use Archivist', 'A quick tour of the tab.'));
    var body = scrollBox('padding-top:16px;');
    data.sections.forEach(function (section, index) {
        var block = el('div', 'margin-bottom:14px;padding:12px 14px;border-radius:8px;border:' + LINE + ';background:' + RAISED + ';');
        var title = el('div', 'display:flex;align-items:center;gap:10px;font-weight:500;margin-bottom:6px;');
        title.appendChild(el('span', 'flex:none;width:22px;height:22px;border-radius:50%;display:grid;place-items:center;font-size:' + TINY +
            ';border:1.5px solid ' + ACCENT + ';color:' + ACCENT + ';', String(index + 1)));
        title.appendChild(el('span', '', section.title));
        block.appendChild(title);
        var list = el('ul', 'margin:0;padding-left:20px;display:flex;flex-direction:column;gap:4px;color:' + SOFT + ';');
        section.points.forEach(function (point) { list.appendChild(el('li', '', point)); });
        block.appendChild(list);
        body.appendChild(block);
    });
    panel.appendChild(body);
    var foot = el('div', FOOT + 'justify-content:flex-end;');
    var done = button('Got it', close, null, true);
    foot.appendChild(done);
    panel.appendChild(foot);
    done.focus();
}

function settings() {
    panel.appendChild(header('Settings', 'Things you set once and rarely change.'));
    if (data.notice) {
        var good = data.notice.kind === 'ok';
        var banner = el('div', 'display:flex;align-items:center;gap:8px;margin-top:12px;padding:8px 12px;border-radius:8px;border:' + LINE +
            ';background:' + RAISED + ';');
        banner.appendChild(el('span', 'flex:none;font-weight:700;color:hsl(var(--heroui-' + (good ? 'success' : 'danger') + '));', good ? '✓' : '!'));
        banner.appendChild(el('span', TRUNC, data.notice.text));
        panel.appendChild(banner);
        setTimeout(function () { banner.remove(); }, 4000);
    }
    var body = scrollBox('padding-top:12px;');
    data.sections.forEach(function (section) {
        body.appendChild(el('div', 'margin:6px 2px 8px;font-size:' + TINY + ';font-weight:500;letter-spacing:.04em;text-transform:uppercase;color:' + SOFT + ';', section.title));
        var group = el('div', 'margin-bottom:14px;border-radius:8px;border:' + LINE + ';background:' + RAISED + ';overflow:hidden;');
        section.items.forEach(function (item, index) {
            var line = el('div', 'display:flex;align-items:center;gap:12px;padding:10px 12px;' + (index ? 'border-top:' + LINE + ';' : ''));
            var words = el('div', 'flex:1;min-width:0;');
            words.appendChild(el('div', 'font-weight:500;', item.title));
            if (item.text) words.appendChild(el('div', 'margin-top:2px;font-size:' + TINY + ';color:' + SOFT + ';', item.text));
            if (item.type === 'toggle') {
                var on = !!item.value;
                var mark = check(on);
                line.style.cursor = 'pointer';
                line.setAttribute('role', 'switch');
                line.setAttribute('aria-checked', on ? 'true' : 'false');
                line.tabIndex = 0;
                line.setAttribute('data-row', '1');
                hover(line);
                line.appendChild(mark);
                line.appendChild(words);
                line.addEventListener('click', function () {
                    on = !on;
                    var fresh = check(on);
                    line.replaceChild(fresh, mark);
                    mark = fresh;
                    line.setAttribute('aria-checked', on ? 'true' : 'false');
                    send({ action: 'set', key: item.key, value: on });
                });
            } else {
                line.appendChild(words);
                var act = button(item.button || 'Open', function () {
                    send({ action: item.type === 'open' ? 'open' : 'run', key: item.key });
                }, null, true);
                if (item.ready === false) {
                    act.disabled = true;
                    act.style.opacity = '0.4';
                    act.style.cursor = 'default';
                    act.title = item.missing || '';
                }
                line.appendChild(act);
            }
            group.appendChild(line);
        });
        body.appendChild(group);
    });
    panel.appendChild(body);
    var foot = el('div', FOOT + 'justify-content:flex-end;');
    foot.appendChild(button('Done', close, null, true));
    panel.appendChild(foot);
}
function confirmView() {
    panel.appendChild(header(data.title, null));
    panel.appendChild(el('div', 'padding:16px 0;color:' + TEXT + ';', data.text));
    var foot = el('div', FOOT + 'justify-content:flex-end;');
    foot.appendChild(button('Cancel', close, null, true));
    var go = button(data.confirm, function () { finish = function () { return { action: 'confirm' }; }; close(); }, null, true);
    if (data.danger) go.style.cssText += 'color:hsl(var(--heroui-danger));border-color:hsl(var(--heroui-danger) / 0.6);';
    foot.appendChild(go);
    panel.appendChild(foot);
    go.focus();
}

function estimate() {
    panel.appendChild(header('Estimate time', 'Starts from your current settings.'));
    var form = el('div', 'display:flex;flex-direction:column;gap:12px;padding-top:16px;');
    var label = el('label', 'display:flex;flex-direction:column;gap:6px;');
    label.appendChild(el('span', 'font-weight:500;', 'Messages'));
    var input = el('input', FIELD + 'width:100%;');
    input.placeholder = '200,000';
    input.inputMode = 'numeric';
    label.appendChild(input);
    var error = el('span', 'display:none;font-weight:500;color:' + ACCENT + ';', 'Enter a number, like 200,000.');
    label.appendChild(error);
    form.appendChild(label);
    var switches = { files: !!data.files_on, avatars: !!data.avatars_on };
    function toggle(key, text) {
        var line = makeRow(40);
        line.style.padding = '0 4px';
        line.setAttribute('role', 'checkbox');
        function paint() {
            line.textContent = '';
            line.appendChild(check(switches[key]));
            line.appendChild(el('span', TRUNC, text));
            line.setAttribute('aria-checked', switches[key] ? 'true' : 'false');
        }
        line.addEventListener('click', function () { switches[key] = !switches[key]; paint(); update(); });
        paint();
        return line;
    }
    form.appendChild(toggle('files', 'Download attachments, emojis and stickers'));
    form.appendChild(toggle('avatars', 'Download profile pictures'));
    var result = el('div', 'display:flex;flex-direction:column;gap:4px;padding-top:12px;border-top:' + LINE + ';');
    var first = el('div', 'font-size:var(--heroui-font-size-large, 18px);font-weight:500;');
    var second = el('div', 'color:' + SOFT + ';');
    var third = el('div', 'font-size:' + TINY + ';color:' + SOFT + ';');
    result.appendChild(first);
    result.appendChild(second);
    result.appendChild(third);
    form.appendChild(result);
    panel.appendChild(form);
    function update() {
        var text = input.value.replace(/[,\s_]/g, '');
        error.style.display = 'none';
        input.style.borderColor = LINE_COLOR;
        third.textContent = data.measured
            ? 'Based on your last run, ' + num(data.speed) + ' messages a second.'
            : 'No runs yet, so this assumes ' + num(data.speed) + ' messages a second.';
        if (!text) { first.textContent = 'Type a message count.'; second.textContent = ''; return; }
        if (!/^\d+$/.test(text)) {
            error.style.display = 'block';
            input.style.borderColor = ACCENT;
            first.textContent = 'Type a message count.';
            second.textContent = '';
            return;
        }
        var messages = parseInt(text, 10);
        var reading = messages / Math.max(1, data.speed);
        var files = messages * ((switches.files ? data.files_ratio : 0) + (switches.avatars ? data.avatars_ratio : 0));
        var saving = files / Math.max(0.1, data.fps);
        first.textContent = 'About ' + dur(reading + saving) + '.';
        second.textContent = files >= 1
            ? 'Messages ' + dur(reading) + '. Files about ' + dur(saving) + ', depending on file sizes.'
            : 'Messages ' + dur(reading) + '.';
    }
    input.addEventListener('input', update);
    update();
    input.focus();
}

if (data.kind === 'picker') picker();
else if (data.kind === 'history') history();
else if (data.kind === 'confirm') confirmView();
else if (data.kind === 'guide') guide();
else if (data.kind === 'settings') settings();
else estimate();
})(); } catch (error) {
    if (host && previous !== null) host.style.overflow = previous;
    try {
        NK.call('archivist_source', 'result',
            [hook, JSON.stringify({ action: 'error', message: String((error && error.stack) || error) })]);
    } catch (e) {}
    element.remove();
}
"""

    SOURCE_JS = r"""
var A = window.ArchivistSource;
if (!A || A.gen !== state.gen) {
    if (A && A.stop) A.stop();
    A = window.ArchivistSource = { gen: state.gen, state: { gen: state.gen, hook: state.hook, forms: {} }, pop: null };
    var older = document.getElementById('archivist-layout');
    if (older) older.remove();
    var sheet = document.getElementById('archivist-source-style');
    if (!sheet) {
        sheet = document.createElement('style');
        sheet.id = 'archivist-source-style';
        document.head.appendChild(sheet);
    }
    sheet.textContent = [
        '.archivist-source{display:flex;flex-direction:column;gap:10px;width:100%;align-self:stretch;box-sizing:border-box}',
        '.archivist-source[data-form="contents"]{display:grid;grid-template-columns:repeat(auto-fit,minmax(max(150px,calc(50% - 4px)),1fr));gap:8px}',
        '.card:has(.archivist-source) .flex:not(.flex-col):not(.items-center):has(> button){flex-wrap:wrap}',
        '.flex:not(.flex-col):has(> .flex-col > [data-nk-host] > .archivist-source[data-form="rate"]){flex-wrap:wrap}',
        '.flex:not(.flex-col):has(> .flex-col > [data-nk-host] > .archivist-source[data-form="rate"]) > *{flex:1 1 240px;min-width:0}',
        '.archivist-source .as-box.as-tog{height:auto;min-height:40px}',
        '.archivist-source .as-row{flex-wrap:wrap;row-gap:6px}',
        '.archivist-source .as-summary .as-tile-value{white-space:normal;overflow-wrap:anywhere}',
        '.archivist-source .as-row > .as-box{flex:1 1 140px}',
        '.card:has(.archivist-source) > button.z-0{max-width:100%;white-space:normal;line-height:1.15;flex-shrink:0}',
        '.archivist-source .as-tog .as-value{white-space:normal;overflow-wrap:anywhere;line-height:1.25}',
        '[data-nk-host]:has(> .archivist-source){display:flex;flex-direction:column;flex:none}',
        '[data-nk-host]:has(> .archivist-source[data-form="source"]){flex:1 1 auto}',
        '[data-nk-host]:has(> .archivist-source[data-form="run"]){display:none}',
        '.archivist-source[data-form="source"]{flex:1 1 auto}',
        '.archivist-source[data-form="run"]{display:none}',
        '.archivist-source .as-summary{flex:1 1 auto;min-height:132px;display:grid;grid-template-columns:1fr 1fr;' +
            'grid-template-rows:minmax(52px,1fr) minmax(52px,1fr) auto;gap:8px}',
        '.archivist-source .as-summary[data-tiles="0"]{display:flex;align-items:center;justify-content:center;padding:12px;box-sizing:border-box;' +
            'border-radius:var(--heroui-radius-medium,12px);border:1px solid #4556812e;background:#1b25398f}',
        '.archivist-source .as-tile{display:flex;flex-direction:column;justify-content:center;gap:3px;min-width:0;padding:8px 12px;box-sizing:border-box;' +
            'border-radius:var(--heroui-radius-medium,12px);border:1px solid #4556812e;background:#1b25398f}',
        '.archivist-source .as-tile-label{font-size:12px;line-height:1.2;color:hsl(var(--heroui-foreground) / .55);overflow:hidden;text-overflow:ellipsis;white-space:nowrap}',
        '.archivist-source .as-tile-value{font-size:var(--heroui-font-size-small,14px);font-weight:500;line-height:1.3;color:hsl(var(--heroui-foreground) / .92);' +
            'overflow:hidden;text-overflow:ellipsis;white-space:nowrap}',
        '.archivist-source .as-note{grid-column:1 / -1;padding:0 2px;font-size:12px;line-height:1.35;color:hsl(var(--heroui-foreground) / .55)}',
        '.archivist-source .as-summary[data-tiles="0"] .as-note{font-size:var(--heroui-font-size-small,14px);text-align:center}',
        '.archivist-source .as-row{display:flex;align-items:center;gap:12px;min-width:0}',
        '.archivist-source [hidden]{display:none!important}',
        '.archivist-source .as-label{flex:0 0 96px;font-size:var(--heroui-font-size-small,14px);line-height:1.25;color:hsl(var(--heroui-foreground) / .72)}',
        '.archivist-source .as-box{flex:1;min-width:0;display:flex;align-items:center;gap:8px;height:40px;box-sizing:border-box;padding:0 10px 0 12px;' +
            'border-radius:var(--heroui-radius-medium,12px);border:1px solid #4556812e;background:#1b25398f;color:hsl(var(--heroui-foreground) / .92);' +
            'font-size:var(--heroui-font-size-small,14px);outline:none;transition:background-color .15s,border-color .15s}',
        '.archivist-source .as-box:hover{background:#22304ab3;border-color:#45568166}',
        '.archivist-source .as-box:focus-within,.archivist-source .as-box:focus-visible,.archivist-source .as-box[data-open="1"]{border-color:hsl(var(--heroui-primary) / .7);background:#1b2539cc}',
        '.archivist-source .as-select,.archivist-source .as-tog{cursor:pointer;user-select:none}',
        '.archivist-source .as-value{flex:1;min-width:0;overflow:hidden;text-overflow:ellipsis;white-space:nowrap}',
        '.archivist-source .as-chev{flex:none;width:16px;height:16px;color:hsl(var(--heroui-foreground) / .5);transition:transform .15s}',
        '.archivist-source .as-box[data-open="1"] .as-chev{transform:rotate(180deg)}',
        '.archivist-source .as-input{flex:1;min-width:0;height:100%;padding:0;border:0;outline:0;background:none;color:inherit;font:inherit}',
        '.archivist-source .as-input::placeholder{color:hsl(var(--heroui-foreground) / .38)}',
        '.archivist-source .as-clear{flex:none;width:26px;height:26px;padding:0;border:0;border-radius:8px;background:none;cursor:pointer;' +
            'color:hsl(var(--heroui-foreground) / .5);font:inherit;font-size:18px;line-height:1}',
        '.archivist-source .as-clear:hover{background:#45568144;color:hsl(var(--heroui-foreground))}',
        '.archivist-source .as-wide,.archivist-source .as-head{grid-column:1 / -1}',
        '.archivist-source .as-head{margin-top:6px;font-size:var(--heroui-font-size-small,14px);font-weight:500;color:hsl(var(--heroui-foreground) / .85)}',
        '.archivist-source .as-switch{flex:none;position:relative;width:34px;height:20px;border-radius:999px;background:#45568155;transition:background-color .15s}',
        '.archivist-source .as-switch::after{content:"";position:absolute;top:3px;left:3px;width:14px;height:14px;border-radius:50%;' +
            'background:hsl(var(--heroui-foreground) / .85);transition:transform .15s}',
        '.archivist-source .as-tog[aria-checked="true"] .as-switch{background:hsl(var(--heroui-primary))}',
        '.archivist-source .as-tog[aria-checked="true"] .as-switch::after{transform:translateX(14px);background:#fff}',
        '.archivist-source .as-tog[aria-checked="false"] .as-value{color:hsl(var(--heroui-foreground) / .6)}',
        '.archivist-source .as-tog[aria-disabled="true"]{opacity:.5;cursor:default}',
        '.archivist-source .as-progress{height:7px;border-radius:999px;background:#1b25398f;border:1px solid #4556812e;overflow:hidden}',
        '.archivist-source .as-fill{height:100%;width:0;border-radius:999px;background:hsl(var(--heroui-primary));transition:width .4s}',
        '.archivist-source .as-progress[data-busy="1"] .as-fill{min-width:6%;animation:as-pulse 1.6s ease-in-out infinite}',
        '@keyframes as-pulse{0%,100%{opacity:1}50%{opacity:.55}}',
        '.archivist-pop{position:fixed;z-index:9980;box-sizing:border-box;display:flex;flex-direction:column;gap:6px;max-height:320px;padding:6px;' +
            'border-radius:var(--heroui-radius-medium,12px);border:1px solid #2e3b54ca;background:#0f1622f2;box-shadow:0 12px 32px rgba(0,0,0,.45);' +
            '-webkit-backdrop-filter:blur(12px);backdrop-filter:blur(12px);font-size:var(--heroui-font-size-small,14px);color:hsl(var(--heroui-foreground) / .92)}',
        '.archivist-pop .as-search{flex:none;height:34px;box-sizing:border-box;padding:0 10px;border-radius:8px;border:1px solid #4556812e;' +
            'background:#1b25398f;color:inherit;font:inherit;outline:none}',
        '.archivist-pop .as-search::placeholder{color:hsl(var(--heroui-foreground) / .38)}',
        '.archivist-pop .as-search:focus{border-color:hsl(var(--heroui-primary) / .7)}',
        '.archivist-pop .as-list{flex:1;min-height:0;overflow-y:auto;overscroll-behavior:contain;scrollbar-width:thin;scrollbar-color:#45568188 transparent}',
        '.archivist-pop .as-list::-webkit-scrollbar{width:8px}',
        '.archivist-pop .as-list::-webkit-scrollbar-thumb{background:#45568188;border-radius:8px}',
        '.archivist-pop .as-item{display:flex;align-items:center;gap:8px;padding:8px 10px;border-radius:8px;cursor:pointer}',
        '.archivist-pop .as-item[data-on="1"]{background:#1b2539}',
        '.archivist-pop .as-item[data-picked="1"]{color:hsl(var(--heroui-primary))}',
        '.archivist-pop .as-tick{flex:none;width:14px;text-align:center}',
        '.archivist-pop .as-name{flex:1;min-width:0;overflow:hidden;text-overflow:ellipsis;white-space:nowrap}',
        '.archivist-pop .as-none{padding:10px;text-align:center;color:hsl(var(--heroui-foreground) / .5)}'
    ].join('\n');

    A.el = function (tag, cls, text) {
        var node = document.createElement(tag);
        if (cls) node.className = cls;
        if (text !== undefined && text !== null) node.textContent = text;
        return node;
    };
    A.words = function (value) {
        return String(value || '').toLowerCase().replace(/[^\p{L}\p{N}]+/gu, ' ').trim();
    };
    A.fields = function (node) {
        return A.state.forms[(node && node.dataset.form) || 'source'] || [];
    };
    A.field = function (key) {
        var found = null;
        Object.keys(A.state.forms).forEach(function (name) {
            A.state.forms[name].forEach(function (f) { if (f.key === key) found = f; });
        });
        return found;
    };
    A.send = function (key, value) {
        try {
            NK.call(A.state.hook, 'change', JSON.stringify({ key: key, value: value }));
        } catch (e) {}
    };
    A.name = function (node, text) {
        if (node && node.title !== text) node.title = text;
    };
    A.titleOf = function (f) {
        var hit = (f.items || []).filter(function (item) { return item.id === f.selected; })[0];
        return hit ? hit.title : '';
    };

    A.mount = function (node) {
        node.dataset.gen = String(A.gen);
        node.textContent = '';
        node.refs = {};
        A.fields(node).forEach(function (f) {
            var ref = {};
            if (f.kind === 'heading') {
                ref.row = ref.label = A.el('div', 'as-head', f.label);
            } else if (f.kind === 'summary') {
                ref.row = A.el('div', 'as-summary');
            } else if (f.kind === 'progress') {
                ref.row = A.el('div', 'as-progress');
                ref.fill = A.el('div', 'as-fill');
                ref.row.appendChild(ref.fill);
            } else if (f.kind === 'toggle') {
                ref.row = ref.box = A.el('div', 'as-box as-tog' + (f.wide ? ' as-wide' : ''));
                ref.box.tabIndex = 0;
                ref.box.setAttribute('role', 'switch');
                ref.value = A.el('span', 'as-value', f.label);
                ref.box.appendChild(ref.value);
                ref.box.appendChild(A.el('span', 'as-switch'));
                var flip = function () {
                    var current = A.field(f.key);
                    if (!current || current.disabled) return;
                    current.checked = !current.checked;
                    A.paint(node);
                    A.send(f.key, current.checked);
                };
                ref.box.addEventListener('click', flip);
                ref.box.addEventListener('keydown', function (event) {
                    if (event.key === ' ' || event.key === 'Enter') { event.preventDefault(); flip(); }
                });
            } else {
                ref.row = A.el('div', 'as-row');
                ref.label = A.el('span', 'as-label', f.label);
                ref.box = A.el('div', 'as-box');
                ref.row.appendChild(ref.label);
                ref.row.appendChild(ref.box);
                var box = ref.box;
                if (f.kind === 'select') {
                    box.classList.add('as-select');
                    box.tabIndex = 0;
                    box.setAttribute('role', 'combobox');
                    box.setAttribute('aria-haspopup', 'listbox');
                    ref.value = A.el('span', 'as-value');
                    box.appendChild(ref.value);
                    box.insertAdjacentHTML('beforeend', '<svg class="as-chev" viewBox="0 0 16 16" fill="none" stroke="currentColor" ' +
                        'stroke-width="1.6" stroke-linecap="round" stroke-linejoin="round"><path d="M4 6l4 4 4-4"/></svg>');
                    box.addEventListener('click', function () {
                        if (A.pop && A.pop.box === box) A.close(true);
                        else A.open(node, f.key);
                    });
                    box.addEventListener('keydown', function (event) {
                        if (event.key === 'Enter' || event.key === ' ' || event.key === 'ArrowDown') {
                            event.preventDefault();
                            A.open(node, f.key);
                        }
                    });
                } else {
                    ref.input = A.el('input', 'as-input');
                    ref.input.spellcheck = false;
                    ref.input.autocomplete = 'off';
                    ref.clear = A.el('button', 'as-clear', '×');
                    ref.clear.type = 'button';
                    ref.clear.title = 'Clear';
                    box.appendChild(ref.input);
                    box.appendChild(ref.clear);
                    var timer = null;
                    var flush = function () {
                        if (timer) { clearTimeout(timer); timer = null; }
                        var value = ref.input.value;
                        var current = A.field(f.key);
                        if (current) {
                            if (current.value === value) return;
                            current.value = value;
                        }
                        A.send(f.key, value);
                    };
                    ref.input.addEventListener('input', function () {
                        ref.clear.hidden = !ref.input.value;
                        if (timer) clearTimeout(timer);
                        timer = setTimeout(flush, 150);
                    });
                    ref.input.addEventListener('change', flush);
                    ref.input.addEventListener('keydown', function (event) { if (event.key === 'Enter') ref.input.blur(); });
                    ref.clear.addEventListener('click', function () {
                        ref.input.value = '';
                        ref.clear.hidden = true;
                        flush();
                        ref.input.focus();
                    });
                }
            }
            node.appendChild(ref.row);
            node.refs[f.key] = ref;
        });
    };

    A.paint = function (node) {
        var fields = A.fields(node);
        if (!node.refs || Object.keys(node.refs).length !== fields.length ||
            fields.some(function (f) { return !node.refs[f.key]; })) A.mount(node);
        fields.forEach(function (f) {
            var ref = node.refs[f.key];
            ref.row.hidden = !f.visible;
            if (ref.label) ref.label.textContent = f.label;
            if (ref.box) A.name(ref.box, f.tip || '');
            if (f.kind === 'select') {
                var title = A.titleOf(f);
                ref.value.textContent = title || 'Choose';
                ref.box.setAttribute('aria-label', f.label + ': ' + title);
            } else if (f.kind === 'text') {
                ref.input.placeholder = f.placeholder || '';
                ref.input.setAttribute('aria-label', f.label);
                if (document.activeElement !== ref.input) ref.input.value = f.value || '';
                ref.clear.hidden = !ref.input.value;
            } else if (f.kind === 'toggle') {
                ref.value.textContent = f.label;
                ref.box.setAttribute('aria-checked', f.checked ? 'true' : 'false');
                ref.box.setAttribute('aria-disabled', f.disabled ? 'true' : 'false');
            } else if (f.kind === 'summary') {
                var lines = String(f.value || '').split('\n').filter(function (line) { return line; });
                if (ref.row.dataset.text !== lines.join('\n')) {
                    ref.row.dataset.text = lines.join('\n');
                    ref.row.textContent = '';
                    var tiles = 0;
                    lines.forEach(function (line) {
                        var cut = line.indexOf('\t');
                        if (cut < 0) { ref.row.appendChild(A.el('div', 'as-note', line)); return; }
                        tiles++;
                        var tile = A.el('div', 'as-tile');
                        tile.appendChild(A.el('div', 'as-tile-label', line.slice(0, cut)));
                        tile.appendChild(A.el('div', 'as-tile-value', line.slice(cut + 1)));
                        ref.row.appendChild(tile);
                    });
                    ref.row.dataset.tiles = tiles ? '1' : '0';
                }
                A.name(ref.row, f.tip || '');
            } else if (f.kind === 'progress') {
                ref.fill.style.width = Math.max(0, Math.min(1, Number(f.value) || 0)) * 100 + '%';
                ref.row.dataset.busy = f.busy ? '1' : '0';
                A.name(ref.row, f.tip || '');
            }
        });
    };

    A.gap = function () {
        var node = document.querySelector('.archivist-source');
        var scroller = node && node.parentElement;
        while (scroller && scroller !== document.body &&
               !(scroller.classList.contains('overflow-auto') && !scroller.classList.contains('card'))) scroller = scroller.parentElement;
        if (!scroller || scroller === document.body) return null;
        var main = scroller.closest('main');
        var pad = main ? parseFloat(getComputedStyle(main).paddingLeft) || 0 : 0;
        if (!pad) pad = 32;
        scroller.style.setProperty('box-sizing', 'border-box', 'important');
        scroller.style.setProperty('width', 'calc(100% + ' + pad + 'px)', 'important');
        var bar = Math.max(0, scroller.offsetWidth - scroller.clientWidth);
        scroller.style.setProperty('padding-right', Math.max(8, pad - bar) + 'px', 'important');
        var upper = scroller.firstElementChild && scroller.firstElementChild.firstElementChild;
        if (upper) upper.style.removeProperty('align-items');
        var box = scroller.getBoundingClientRect();
        var cards = scroller.querySelectorAll('.card');
        var right = 0, left = 99999;
        Array.prototype.forEach.call(cards, function (card) {
            var r = card.getBoundingClientRect();
            if (r.width) { right = Math.max(right, r.right); left = Math.min(left, r.left); }
        });
        var side = main ? main.getBoundingClientRect().left : 0;
        return { window: window.innerWidth, pad: pad, bar: bar, scroller: [Math.round(box.left), Math.round(box.right)],
                 cards: [Math.round(left), Math.round(right)], leftGap: Math.round(left - side),
                 rightGap: Math.round(box.right - bar - right) };
    };

    A.WIDE = ['Save to this folder', 'Use the default', 'Archive history', 'Clear this archive'];
    A.DIM = ['Pause', 'Resume', 'Stop and keep what is saved'];
    A.tune = function () {
        document.querySelectorAll('.archivist-source').forEach(function (node) {
            var card = node.closest('.card');
            if (!card) return;
            Array.prototype.forEach.call(card.querySelectorAll('button'), function (button) {
                var label = (button.textContent || '').trim();
                if (A.WIDE.indexOf(label) >= 0) {
                    button.style.setProperty('flex', '1 1 140px', 'important');
                    button.style.setProperty('min-width', '0', 'important');
                    if (button.parentElement) button.parentElement.style.setProperty('width', '100%', 'important');
                } else if (A.DIM.indexOf(label) >= 0) {
                    button.style.setProperty('--heroui-disabled-opacity', '.78');
                }
            });
        });
    };
    A.later = function () {
        if (A.waiting) return;
        A.waiting = setTimeout(function () { A.waiting = 0; A.tune(); }, 60);
    };
    A.press = function (event) {
        var hit = null;
        Array.prototype.forEach.call(document.querySelectorAll('button'), function (button) {
            if ((button.textContent || '').trim() !== 'Archive history') return;
            var r = button.getBoundingClientRect();
            if (event.clientX >= r.left && event.clientX <= r.right && event.clientY >= r.top && event.clientY <= r.bottom) hit = button;
        });
        if (!hit) return;
        var top = document.elementFromPoint(event.clientX, event.clientY);
        var landed = hit.contains(event.target);
        A.send('__click', JSON.stringify({
            button: 'Archive history', landed: landed, trusted: event.isTrusted, disabled: !!hit.disabled,
            target: event.target && event.target.tagName,
            top: top ? top.tagName + '.' + String(top.className).slice(0, 48) : null
        }));
        if (landed) setTimeout(function () { A.send('__history', ''); }, 400);
    };

    A.POPUPS = ['Archive history', 'Estimate time', 'Choose channel', 'Choose channels', 'How to use', 'Settings'];
    A.gate = function (event) {
        var button = event.target && event.target.closest ? event.target.closest('button') : null;
        var card = button && button.closest('.card');
        if (!card || !card.querySelector('.archivist-source')) return;
        if (A.POPUPS.indexOf((button.textContent || '').trim()) < 0) return;
        var shown = Object.keys(window.ArchivistPanels || {}).length > 0;
        var opening = window.ArchivistOpening && Date.now() - window.ArchivistOpening < 1200;
        if (shown || opening) {
            event.stopImmediatePropagation();
            event.preventDefault();
            return;
        }
        window.ArchivistOpening = Date.now();
    };

    A.scan = function () {
        if (A.pop && !document.body.contains(A.pop.box)) A.close(false);
        var fresh = false;
        document.querySelectorAll('.archivist-source').forEach(function (node) {
            if (node.dataset.gen !== String(A.gen)) {
                A.mount(node);
                if ((node.dataset.form || 'source') === 'source') fresh = true;
            }
            A.paint(node);
        });
        var probe = A.gap();
        A.tune();
        if (fresh) A.send('__shown', JSON.stringify(probe));
        if (A.pop) A.fill(false);
    };

    A.close = function (refocus) {
        var p = A.pop;
        if (!p) return;
        A.pop = null;
        p.el.remove();
        delete p.box.dataset.open;
        if (refocus) { try { p.box.focus(); } catch (e) {} }
    };

    A.mark = function () {
        var p = A.pop;
        if (!p) return;
        Array.prototype.forEach.call(p.list.children, function (child, n) { child.dataset.on = n === p.index ? '1' : '0'; });
    };

    A.fill = function (initial) {
        var p = A.pop;
        if (!p) return;
        var f = A.field(p.key);
        if (!f) { A.close(false); return; }
        var query = p.search ? A.words(p.search.value) : '';
        p.shown = (f.items || []).filter(function (item) { return !query || A.words(item.title).indexOf(query) >= 0; });
        p.list.textContent = '';
        if (!p.shown.length) {
            p.list.appendChild(A.el('div', 'as-none', query ? 'Nothing matches "' + p.search.value.trim() + '".' : 'Nothing to choose yet.'));
            return;
        }
        if (p.index < 0 || p.index >= p.shown.length) {
            var at = p.shown.map(function (item) { return item.id; }).indexOf(f.selected);
            p.index = query ? 0 : Math.max(0, at);
        }
        p.shown.forEach(function (item, n) {
            var line = A.el('div', 'as-item');
            line.setAttribute('role', 'option');
            line.dataset.picked = item.id === f.selected ? '1' : '0';
            line.dataset.on = n === p.index ? '1' : '0';
            line.appendChild(A.el('span', 'as-tick', item.id === f.selected ? '✓' : ''));
            var name = A.el('span', 'as-name', item.title);
            name.title = item.title;
            line.appendChild(name);
            line.addEventListener('mousedown', function (event) { event.preventDefault(); });
            line.addEventListener('click', function () { A.choose(item.id); });
            line.addEventListener('mousemove', function () { if (A.pop && A.pop.index !== n) { A.pop.index = n; A.mark(); } });
            p.list.appendChild(line);
        });
        if (initial) {
            var on = p.list.children[p.index];
            if (on) on.scrollIntoView({ block: 'nearest' });
        }
    };

    A.place = function () {
        var p = A.pop;
        if (!p) return;
        var r = p.box.getBoundingClientRect();
        var below = window.innerHeight - r.bottom - 12;
        var above = r.top - 12;
        p.el.style.left = r.left + 'px';
        p.el.style.width = r.width + 'px';
        if (below < 220 && above > below) {
            p.el.style.top = 'auto';
            p.el.style.bottom = (window.innerHeight - r.top + 4) + 'px';
            p.el.style.maxHeight = Math.min(320, above) + 'px';
        } else {
            p.el.style.bottom = 'auto';
            p.el.style.top = (r.bottom + 4) + 'px';
            p.el.style.maxHeight = Math.min(320, below) + 'px';
        }
    };

    A.keys = function (event) {
        var p = A.pop;
        if (!p) return;
        if (event.key === 'ArrowDown' || event.key === 'ArrowUp') {
            event.preventDefault();
            if (!p.shown.length) return;
            p.index = Math.max(0, Math.min(p.shown.length - 1, p.index + (event.key === 'ArrowDown' ? 1 : -1)));
            A.mark();
            var on = p.list.children[p.index];
            if (on) on.scrollIntoView({ block: 'nearest' });
        } else if (event.key === 'Enter') {
            event.preventDefault();
            var item = p.shown[p.index];
            if (item) A.choose(item.id);
        } else if (event.key === 'Escape') {
            event.preventDefault();
            event.stopPropagation();
            A.close(true);
        } else if (event.key === 'Tab') {
            A.close(false);
        }
    };

    A.open = function (node, key) {
        A.close(false);
        var f = A.field(key);
        var ref = node.refs && node.refs[key];
        if (!f || !ref) return;
        var pop = A.el('div', 'archivist-pop');
        pop.setAttribute('role', 'listbox');
        var search = null;
        if ((f.items || []).length > 7) {
            search = A.el('input', 'as-search');
            search.placeholder = 'Search';
            search.spellcheck = false;
            search.autocomplete = 'off';
            pop.appendChild(search);
        }
        var list = A.el('div', 'as-list');
        pop.appendChild(list);
        document.body.appendChild(pop);
        A.pop = { node: node, key: key, box: ref.box, el: pop, list: list, search: search, index: -1, shown: [] };
        ref.box.dataset.open = '1';
        A.fill(true);
        A.place();
        if (search) {
            search.addEventListener('input', function () { if (A.pop) { A.pop.index = -1; A.fill(false); } });
            search.addEventListener('keydown', A.keys);
            search.focus();
        } else {
            pop.tabIndex = -1;
            pop.addEventListener('keydown', A.keys);
            pop.focus();
        }
    };

    A.choose = function (id) {
        var p = A.pop;
        if (!p) return;
        var f = A.field(p.key);
        var key = p.key;
        A.close(true);
        if (!f || f.selected === id) return;
        f.selected = id;
        A.scan();
        A.send(key, id);
    };

    A.down = function (event) {
        var p = A.pop;
        if (!p || p.el.contains(event.target) || p.box.contains(event.target)) return;
        A.close(false);
    };
    A.scroll = function (event) {
        var p = A.pop;
        if (!p || (event.target && event.target.nodeType === 1 && p.el.contains(event.target))) return;
        A.close(false);
    };
    A.resize = function () { A.close(false); };
    document.addEventListener('mousedown', A.down, true);
    document.addEventListener('scroll', A.scroll, true);
    document.addEventListener('click', A.gate, true);
    document.addEventListener('click', A.press, true);
    window.addEventListener('resize', A.resize);
    A.observer = new MutationObserver(function () {
        if (document.querySelector('.archivist-source:not([data-gen="' + A.gen + '"])') || (A.pop && !document.body.contains(A.pop.box))) A.scan();
        A.later();
    });
    A.observer.observe(document.body, { childList: true, subtree: true });
    A.stop = function () {
        A.observer.disconnect();
        if (A.waiting) clearTimeout(A.waiting);
        document.removeEventListener('mousedown', A.down, true);
        document.removeEventListener('scroll', A.scroll, true);
        document.removeEventListener('click', A.gate, true);
        document.removeEventListener('click', A.press, true);
        window.removeEventListener('resize', A.resize);
        A.close(false);
    };
}
A.state.hook = state.hook;
Object.keys(state.forms || {}).forEach(function (name) { A.state.forms[name] = state.forms[name]; });
A.scan();
"""

    WEBPAGE_HTML = r"""<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>__ARCHIVIST_TITLE__</title>
<style>
@font-face{font-family:"gg sans";src:url("https://nighty.one/fonts/ggsans-Normal.woff2") format("woff2");font-weight:400;font-display:swap}
@font-face{font-family:"gg sans";src:url("https://nighty.one/fonts/ggsans-Medium.woff2") format("woff2");font-weight:500;font-display:swap}
@font-face{font-family:"gg sans";src:url("https://nighty.one/fonts/ggsans-Semibold.woff2") format("woff2");font-weight:600;font-display:swap}
@font-face{font-family:"gg sans";src:url("https://nighty.one/fonts/ggsans-Bold.woff2") format("woff2");font-weight:700;font-display:swap}
:root{--bg:#1a1a1e;--side:#121214;--deep:#0b0b0d;--line:rgba(255,255,255,.06);--text:#efeff2;--muted:#94959c;--bright:#fbfbfb;--link:#00a8fc;--accent:#5865f2;--hover:rgba(255,255,255,.06);--on:rgba(255,255,255,.1);--chip:#29292d;--code:#0f0f11;--page:var(--bg);--scroll:#2a2a2f}
/*ARCHIVIST_THEME*/
:root{--railw:80px;--sidew:248px;--panel:color-mix(in srgb,var(--bg),var(--bright) 5%);--field:color-mix(in srgb,var(--bg),var(--bright) 3.5%);--well:color-mix(in srgb,var(--side),var(--bg) 55%);--edge:color-mix(in srgb,var(--bg),var(--bright) 10%);--tint:color-mix(in srgb,var(--bg),#8587b3 20%);--tintedge:color-mix(in srgb,var(--bg),#8587b3 34%);--dim:color-mix(in srgb,var(--muted) 84%,var(--side))}
*{box-sizing:border-box}
html,body{margin:0;height:100%;color:var(--text);font:16px/1.375 "gg sans","Noto Sans","Segoe UI",Helvetica,Arial,sans-serif}
body{display:flex;flex-direction:column;overflow:hidden;background:var(--page)}
button{font:inherit;color:inherit;cursor:pointer}
a{color:var(--link);text-decoration:none}a:hover{text-decoration:underline}
svg{flex:none}
[hidden]{display:none!important}
#bar{height:32px;min-height:32px;display:flex;align-items:center;justify-content:center;gap:8px;background:var(--side);color:var(--bright);font-size:14px;font-weight:500;user-select:none}
#bar img,#bar .bi{width:16px;height:16px;border-radius:4px;object-fit:cover;flex:none}
#bar .bi{display:inline-flex;align-items:center;justify-content:center;color:var(--muted)}
#bar .bi svg{width:16px;height:16px}
#bar span{white-space:nowrap;overflow:hidden;text-overflow:ellipsis;max-width:60vw}
#app{flex:1;min-height:0;display:flex}
#rail{width:var(--railw);min-width:var(--railw);background:var(--side);overflow-y:auto;padding:4px 0 96px;display:flex;flex-direction:column;align-items:center;gap:8px;scrollbar-width:none}
#rail::-webkit-scrollbar{display:none}
.srv{position:relative;width:40px;height:40px;flex:none;border-radius:12px;background:var(--chip);color:var(--text);display:flex;align-items:center;justify-content:center;cursor:pointer;transition:background-color .15s;font-size:13px;font-weight:600;letter-spacing:-.02em}
.srv img{width:40px;height:40px;border-radius:inherit;object-fit:cover;display:block}
.srv svg{width:24px;height:24px}
.srv:not(.pic):hover,.srv:not(.pic).on{background:var(--accent);color:#fff}
.srv:before{content:"";position:absolute;left:calc((40px - var(--railw)) / 2);top:50%;width:4px;height:0;border-radius:0 4px 4px 0;background:var(--bright);transform:translateY(-50%);transition:height .15s}
.srv:hover:before{height:20px}
.srv.on:before{height:36px}
.sep{width:32px;height:1px;background:var(--on);flex:none}
#tip{position:fixed;z-index:60;padding:6px 10px;border-radius:8px;background:var(--panel);border:1px solid var(--edge);color:var(--bright);font-size:14px;font-weight:600;pointer-events:none;box-shadow:0 4px 12px rgba(0,0,0,.3);max-width:260px}
#frame{flex:1;min-width:0;display:flex;border-left:1px solid var(--line);border-top:1px solid var(--line);border-top-left-radius:12px;overflow:hidden}
#side{width:var(--sidew);min-width:var(--sidew);background:var(--side);display:flex;flex-direction:column;border-right:1px solid var(--line)}
#guild{height:48px;min-height:48px;display:flex;align-items:center;gap:6px;padding:0 16px;border-bottom:1px solid var(--line);color:var(--bright);font-weight:600}
#guild span{white-space:nowrap;overflow:hidden;text-overflow:ellipsis}
#guild svg{width:14px;height:14px;opacity:.7}
#list{flex:1;overflow-y:auto;padding:6px 0 96px;scrollbar-width:thin;scrollbar-color:transparent transparent}
#list:hover{scrollbar-color:var(--scroll) transparent}
.cat{display:flex;align-items:center;gap:4px;height:24px;margin:16px 8px 0 0;padding:0 8px 0 20px;font-size:14px;font-weight:500;color:var(--dim);cursor:pointer;user-select:none;white-space:nowrap}
.cat:first-child{margin-top:6px}
.cat:hover{color:var(--text)}
.cat svg{width:12px;height:12px;transition:transform .1s}
.cat.shut svg{transform:rotate(-90deg)}
.cat span{overflow:hidden;text-overflow:ellipsis}
.chan{position:relative;display:flex;align-items:center;gap:8px;height:36px;margin:2px 8px 0;padding:0 8px 0 12px;border-radius:8px;color:var(--dim);cursor:pointer;font-weight:500}
.chan svg{width:20px;height:20px}
.chan:hover{background:var(--hover);color:var(--text)}
.chan.on{background:var(--on);color:var(--bright)}
.chan.ghost{cursor:default}
.chan.ghost:hover{background:none;color:var(--dim)}
.chan .n{flex:1;min-width:0;white-space:nowrap;overflow:hidden;text-overflow:ellipsis}
.chan .ct{font-size:12px;font-weight:600;color:var(--muted)}
.chan.sub{margin-left:38px;padding-left:10px;font-size:14px}
.chan.sub:before{content:"";position:absolute;left:-10px;top:-2px;height:38px;border-left:2px solid var(--on)}
.chan.sub:after{content:"";position:absolute;left:-10px;top:17px;width:7px;border-top:2px solid var(--on)}
.chan.sub.last:before{height:21px;width:7px;border-bottom:2px solid var(--on);border-bottom-left-radius:8px}
.chan.sub.last:after{display:none}
.chan.sub.all{font-weight:400;font-style:italic}
.chan.dm{height:44px}
.dmava{width:32px;height:32px;border-radius:50%;object-fit:cover;flex:none;background:var(--accent);color:#fff;display:flex;align-items:center;justify-content:center;font-size:14px;font-weight:600}
#foot{position:fixed;left:8px;bottom:8px;width:calc(var(--railw) + var(--sidew) - 16px);z-index:6;display:flex;align-items:center;gap:10px;padding:10px 12px;border-radius:12px;background:var(--panel);border:1px solid var(--edge);box-shadow:0 4px 16px rgba(0,0,0,.25);font-size:12px;line-height:16px;color:var(--muted)}
#foot .fa{width:40px;height:40px;border-radius:50%;flex:none;background:var(--accent);color:#fff;display:flex;align-items:center;justify-content:center}
#foot .fa svg{width:22px;height:22px}
#foot .ft{min-width:0}
#foot b{display:block;color:var(--bright);font-size:14px;line-height:18px;font-weight:600;white-space:nowrap;overflow:hidden;text-overflow:ellipsis}
#foot span{display:block;white-space:nowrap;overflow:hidden;text-overflow:ellipsis}
#main{flex:1;min-width:0;display:flex;flex-direction:column;background:var(--bg)}
#top{height:48px;min-height:48px;display:flex;align-items:center;gap:8px;padding:0 12px 0 16px;border-bottom:1px solid var(--line)}
#top .ico{display:flex;color:var(--muted)}
#top .ico svg{width:20px;height:20px}
#crumb{display:flex;align-items:center;gap:8px;color:var(--text);font-weight:500;white-space:nowrap;cursor:pointer}
#crumb:hover span{text-decoration:underline}
#crumb svg{width:12px;height:12px;color:var(--muted)}
#title{color:var(--bright);font-weight:600;white-space:nowrap;overflow:hidden;text-overflow:ellipsis}
#sub{flex:0 1 auto;min-width:0;color:var(--muted);font-size:14px;white-space:nowrap;overflow:hidden;text-overflow:ellipsis;padding-left:12px;margin-left:4px;border-left:1px solid var(--on)}
#sbox{position:relative;margin-left:auto;flex:none}
#search{width:244px;height:32px;border:1px solid var(--edge);border-radius:8px;background:var(--well);color:var(--text);font:inherit;font-size:14px;padding:0 32px 0 10px;outline:0;transition:width .2s}
#search::placeholder{color:var(--muted)}
#search:focus,#search.full{width:320px;border-color:var(--accent)}
#sicon{position:absolute;right:8px;top:8px;width:16px;height:16px;color:var(--muted);display:flex;cursor:pointer}
#sicon svg{width:16px;height:16px}
#pop{position:absolute;right:0;top:40px;width:320px;max-height:440px;overflow-y:auto;background:var(--panel);border:1px solid var(--edge);border-radius:8px;box-shadow:0 8px 24px rgba(0,0,0,.35);padding:8px;z-index:30}
.ph{padding:8px 8px 4px;font-size:12px;font-weight:600;color:var(--muted)}
.opt{display:flex;align-items:center;gap:8px;padding:4px 8px;border-radius:4px;cursor:pointer;color:var(--text);font-size:14px;min-height:34px}
.opt.on,.opt:hover{background:var(--on)}
.opt b{color:var(--bright);font-weight:600}
.opt .m{color:var(--muted);white-space:nowrap;overflow:hidden;text-overflow:ellipsis}
.opt img,.opt .mini{width:24px;height:24px;border-radius:50%;object-fit:cover;flex:none}
.opt svg{width:18px;height:18px;color:var(--muted)}
.hint{padding:6px 8px;color:var(--muted);font-size:13px}
#wrap{flex:1;min-height:0;display:flex;position:relative}
#chat{flex:1;min-width:0;display:flex;flex-direction:column;position:relative}
#log{flex:1;overflow-y:auto;padding:0 0 24px}
#lock{display:flex;align-items:center;gap:12px;min-height:52px;margin:0 8px 8px;padding:0 16px;border-radius:8px;background:var(--field);border:1px solid var(--edge);color:var(--muted);font-size:15px;cursor:not-allowed;user-select:none}
#lock svg{width:20px;height:20px}
#lock span{white-space:nowrap;overflow:hidden;text-overflow:ellipsis}
#present{position:absolute;left:16px;right:16px;bottom:72px;display:flex;align-items:center;justify-content:space-between;padding:8px 14px;border-radius:8px;background:var(--accent);color:#fff;font-size:14px;font-weight:500;box-shadow:0 4px 12px rgba(0,0,0,.25)}
#present button{border:0;background:none;color:#fff;font-weight:600}
.more{display:block;margin:12px auto 16px;padding:6px 14px;border-radius:8px;border:0;background:var(--chip);color:var(--text);font-size:13px}
.more:hover{background:var(--on)}
.start{margin:16px 16px 4px}
.start .big{width:68px;height:68px;border-radius:50%;background:var(--chip);display:flex;align-items:center;justify-content:center;color:var(--bright);margin-bottom:8px;overflow:hidden;font-size:30px;font-weight:600}
.start .big svg{width:42px;height:42px}
.start .big img{width:100%;height:100%;object-fit:cover}
.start h1{margin:8px 0 4px;color:var(--bright);font-size:32px;line-height:40px;font-weight:700;overflow-wrap:anywhere}
.start p{margin:0;color:var(--muted)}
.start.fp{margin-top:52px}
.start.fp .big{width:auto;height:36px;border-radius:0;background:none;justify-content:flex-start;color:var(--muted);margin-bottom:4px}
.start.fp .big svg{width:36px;height:36px}
.start.fp h1{font-weight:600;margin:20px 0 12px}
.start.fp .tags{margin-bottom:16px}
.tags{display:flex;flex-wrap:wrap;gap:6px;margin:0 0 4px}
.tag{display:inline-flex;align-items:center;gap:6px;height:26px;padding:0 10px;border-radius:13px;background:var(--chip);color:var(--bright);font-size:12px;font-weight:600;white-space:nowrap}
.tag img,.tag img.emoji{width:14px;height:14px;object-fit:contain;vertical-align:middle}
.day{display:flex;align-items:center;gap:8px;margin:24px 16px 8px;color:var(--muted);font-size:12px;font-weight:600;line-height:13px}
.day:before,.day:after{content:"";flex:1;height:1px;background:var(--edge)}
.msg{position:relative;padding:2px 48px 2px 72px;min-height:22px}
.msg:hover{background:var(--hover)}
.msg.head{margin-top:17px;min-height:44px}
.day+.msg.head,.start+.msg.head{margin-top:8px}
.msg.flash{animation:flash 2.4s ease-out}
@keyframes flash{0%,35%{background:rgba(240,178,50,.2)}100%{background:transparent}}
.ava{position:absolute;left:16px;top:4px;width:40px;height:40px;border-radius:50%;object-fit:cover;background:var(--accent);color:#fff;display:flex;align-items:center;justify-content:center;font-weight:600;cursor:pointer}
.msg.head.has-reply .ava{top:26px}
.hd{display:flex;align-items:center;flex-wrap:wrap;gap:0 4px;line-height:22px}
.who{color:var(--bright);font-weight:500;cursor:pointer}
.who:hover{text-decoration:underline}
.ricon{width:20px;height:20px;vertical-align:-4px;object-fit:contain}
.bot,.op{display:inline-flex;align-items:center;height:16px;padding:0 5px;border-radius:4px;background:var(--accent);color:#fff;font-size:11px;font-weight:700;line-height:16px}
.op{background:#c9d2ff;color:#2f3bc4}
.when{color:var(--muted);font-size:12px;margin-left:4px}
.side{position:absolute;left:0;width:72px;text-align:center;color:transparent;font-size:11px;top:2px;line-height:22px;user-select:none}
.msg:hover .side{color:var(--muted)}
.body{white-space:pre-wrap;word-wrap:break-word;overflow-wrap:anywhere;color:var(--text)}
.body .ln{min-height:22px}
.body .h{font-weight:700;color:var(--bright);margin:16px 0 8px;line-height:1.375}
.body>.h:first-child,.quote>.h:first-child{margin-top:8px}
.body .h1{font-size:24px}.body .h2{font-size:20px}.body .h3{font-size:16px}
.body .li{position:relative;padding-left:16px;margin:0 0 4px}
.body .li:before{content:"\2022";position:absolute;left:1px;top:0;font-weight:700}
.body .li.in:before{content:"\25E6"}
.body .li.num{padding-left:26px}
.body .li.num:before{content:attr(data-n);font-weight:400;left:0;width:22px;text-align:right}
.body.jumbo img.emoji{width:48px;height:48px;vertical-align:bottom}
.edited{color:var(--muted);font-size:10px;margin-left:4px;user-select:none}
.reply{position:relative;display:flex;align-items:center;gap:4px;color:var(--muted);font-size:14px;line-height:18px;margin:0 0 4px;white-space:nowrap;cursor:pointer}
.reply:before{content:"";position:absolute;left:-36px;top:9px;width:30px;height:10px;border-left:2px solid var(--on);border-top:2px solid var(--on);border-top-left-radius:6px}
.reply .rt{overflow:hidden;text-overflow:ellipsis;min-width:0}
.reply .who{font-size:14px}
.reply.gone{cursor:default;font-style:italic}
.reply img.mini,.reply .mini{width:16px;height:16px;border-radius:50%;object-fit:cover;flex:none;font-size:9px}
.mini{background:var(--accent);color:#fff;display:inline-flex;align-items:center;justify-content:center;font-weight:600}
.reply:hover .rt{color:var(--text)}
img.emoji{width:22px;height:22px;vertical-align:bottom;object-fit:contain}
code{background:var(--tint);border:1px solid var(--tintedge);padding:0 .2em;border-radius:4px;font-family:Consolas,"Andale Mono","Courier New",monospace;font-size:85%;white-space:pre-wrap}
pre{background:var(--tint);border:1px solid var(--tintedge);border-radius:4px;padding:8px;margin:6px 0 0;max-width:720px;white-space:pre-wrap;font-family:Consolas,"Andale Mono","Courier New",monospace;font-size:14px;line-height:18px;color:var(--text)}
.quote{display:block;border-left:4px solid var(--edge);border-radius:2px;padding-left:12px;max-width:720px}
.subtext{font-size:13px;line-height:18px;color:var(--muted)}
.mention{background:color-mix(in srgb,var(--accent) 30%,transparent);color:var(--bright);border-radius:3px;padding:0 2px;font-weight:500;cursor:pointer}
.mention:hover{background:var(--accent);color:#fff}
.mention.plain{cursor:default}
.spoiler{background:var(--edge);color:transparent;border-radius:4px;cursor:pointer}
.spoiler *{visibility:hidden}
.spoiler.shown{color:inherit;background:var(--on);cursor:text}
.spoiler.shown *{visibility:visible}
.media{display:flex;flex-wrap:wrap;gap:4px;margin:4px 0;max-width:550px}
.media img,.media video{max-width:550px;max-height:350px;border-radius:8px;display:block;background:var(--chip)}
.mos{display:flex;flex-direction:column;gap:4px;width:min(550px,100%);margin:4px 0;border-radius:8px;overflow:hidden}
.mos .mr{display:flex;gap:4px}
.mos .mc{flex:1 1 0;min-width:0;aspect-ratio:1/1;position:relative;overflow:hidden;background:var(--chip);display:flex}
.mos .mr.one .mc{aspect-ratio:2/1}
.mos .mcol{flex:1 1 0;min-width:0;display:flex;flex-direction:column;gap:4px}
.mos .mcol .mc{aspect-ratio:auto;flex:1 1 0}
.mos .mc.wide{flex:2 1 0}
.mos img,.mos video{width:100%;height:100%;object-fit:cover;display:block}
.pic{cursor:pointer}
.blur{filter:blur(44px);clip-path:inset(0 round 8px)}
.lost{display:flex;flex-direction:column;align-items:center;justify-content:center;gap:4px;width:300px;max-width:100%;min-height:140px;padding:16px;border-radius:8px;background:var(--chip);color:var(--muted);font-size:13px;line-height:17px;text-align:center}
.lost svg{width:40px;height:40px;opacity:.7}
.lost b{color:var(--text);font-weight:500;max-width:100%;overflow:hidden;text-overflow:ellipsis;white-space:nowrap}
.mos .lost{width:100%;height:100%;min-height:0;border-radius:0}
.file{display:flex;align-items:center;gap:10px;width:min(432px,100%);margin:4px 0;padding:14px 16px;border-radius:8px;background:var(--panel);border:1px solid var(--edge)}
.file .fn{flex:1;min-width:0}
.file .fn a{display:block;white-space:nowrap;overflow:hidden;text-overflow:ellipsis}
.file .sz{color:var(--muted);font-size:12px;line-height:16px}
.file svg{width:30px;height:40px;color:var(--muted)}
.file audio{display:block;margin-top:6px;max-width:100%}
.cfile{width:min(432px,100%);margin:4px 0;border-radius:8px;border:1px solid var(--edge);overflow:hidden;background:var(--bg)}
.cfile pre{margin:0;border:0;border-radius:0;background:none;padding:12px 14px;max-width:none;max-height:106px;overflow:hidden;white-space:pre;font-size:13px;line-height:16px}
.cfile.open pre{max-height:420px;overflow:auto}
.cfile .cf{display:flex;align-items:center;gap:10px;padding:8px 12px;background:var(--panel);border-top:1px solid var(--edge)}
.cfile .tg{width:32px;height:32px;flex:none;border:0;border-radius:8px;background:var(--edge);color:var(--bright);display:flex;align-items:center;justify-content:center}
.cfile .tg svg{width:16px;height:16px;transition:transform .1s}
.cfile.open .tg svg{transform:rotate(180deg)}
.cfile .fn{flex:1;min-width:0;font-size:14px;line-height:18px}
.cfile .fn a{display:block;color:var(--bright);white-space:nowrap;overflow:hidden;text-overflow:ellipsis}
.cfile .sz{color:var(--muted);font-size:12px;line-height:16px}
.embed{display:grid;max-width:520px;margin:4px 0;padding:8px 16px 16px 12px;border-radius:4px;background:var(--panel);border:1px solid var(--edge);border-left:4px solid var(--edge)}
.embed .prov{color:var(--muted);font-size:12px;margin-top:8px}
.embed .eauth{display:flex;align-items:center;gap:8px;font-size:14px;font-weight:600;color:var(--bright);margin-top:8px}
.embed .eauth img{width:24px;height:24px;border-radius:50%}
.embed .etitle{font-weight:600;color:var(--bright);margin-top:8px}
.embed .edesc{font-size:14px;line-height:18px;margin-top:8px;white-space:pre-wrap}
.embed .edesc .ln{min-height:18px}
.embed .fields{display:flex;flex-wrap:wrap;gap:8px 16px;margin-top:8px}
.embed .field{min-width:150px;flex:1 1 100%;font-size:14px;line-height:18px}
.embed .field.inline{flex:1 1 150px}
.embed .field b{display:block;color:var(--bright);font-size:14px}
.embed .eimg{margin-top:16px;max-width:100%;max-height:300px;border-radius:4px}
.embed .ethumb{float:right;max-width:80px;max-height:80px;border-radius:4px;margin:8px 0 0 16px}
.embed .efoot{display:flex;align-items:center;gap:8px;color:var(--muted);font-size:12px;margin-top:8px}
.embed .efoot img{width:20px;height:20px;border-radius:50%}
.stickers{display:flex;gap:8px;margin:4px 0}
.sticker{width:160px;height:160px;object-fit:contain}
.stk{display:inline-flex;align-items:center;gap:8px;padding:10px 14px;border-radius:8px;background:var(--chip);border:1px solid var(--line);color:var(--muted);font-size:14px}
.stk svg{width:20px;height:20px}
.reacts{display:flex;flex-wrap:wrap;gap:4px;margin:4px 0 2px}
.react{display:flex;align-items:center;gap:6px;height:26px;padding:0 8px 0 6px;border-radius:8px;background:var(--chip);border:1px solid transparent;font-size:16px;line-height:1}
.react img{width:16px;height:16px;object-fit:contain}
.react span{color:var(--text);font-size:14px;font-weight:600;min-width:9px;text-align:center}
.srow{display:flex;align-items:center;gap:8px;padding:12px 16px 0}
.srow .reacts{margin:0;gap:6px}
.srow .react{height:32px;padding:0 10px 0 8px;font-size:20px}
.srow .react img{width:20px;height:20px}
.srow .cnt{margin-left:auto;color:var(--muted);font-size:12px}
.band{height:8px;margin:12px 0 0;background:var(--chip)}
.posts{display:flex;flex-direction:column;gap:8px;padding:12px 16px 8px;max-width:1100px}
.post{display:flex;gap:16px;padding:12px 16px;border-radius:8px;background:var(--panel);border:1px solid var(--line);cursor:pointer}
.post:hover{border-color:var(--edge);background:color-mix(in srgb,var(--panel),var(--bright) 3%)}
.post .pb{flex:1;min-width:0}
.post .pt{color:var(--bright);font-weight:600;white-space:nowrap;overflow:hidden;text-overflow:ellipsis}
.post .pp{color:var(--muted);font-size:14px;line-height:18px;margin-top:2px;display:-webkit-box;-webkit-box-orient:vertical;-webkit-line-clamp:2;overflow:hidden}
.post .pp b{color:var(--text);font-weight:500}
.post .pm{display:flex;align-items:center;gap:6px;color:var(--muted);font-size:12px;margin-top:8px}
.post .pm svg{width:14px;height:14px}
.post .pm i{width:3px;height:3px;border-radius:50%;background:var(--muted)}
.post .tags{margin:6px 0 0}
.post .tag{height:22px;padding:0 8px;font-size:11px;background:var(--on)}
.post .thumb{width:72px;height:72px;border-radius:8px;object-fit:cover;flex:none;align-self:center;background:var(--chip)}
.empty{color:var(--muted);text-align:center;margin-top:80px;padding:0 16px}
#results{width:420px;min-width:420px;background:var(--side);border-left:1px solid var(--line);display:flex;flex-direction:column}
.rhead{display:flex;align-items:center;gap:8px;height:56px;min-height:56px;padding:0 12px 0 16px;border-bottom:1px solid var(--line)}
.rhead b{color:var(--bright);font-size:16px;flex:1;white-space:nowrap}
.tabs{display:flex;gap:4px}
.tabs button,.scope{border:0;border-radius:4px;background:none;color:var(--muted);font-size:14px;font-weight:500;padding:2px 8px}
.tabs button:hover,.scope:hover{background:var(--hover);color:var(--text)}
.tabs button.on,.scope.on{background:var(--on);color:var(--bright)}
.rx{border:0;background:none;color:var(--muted);display:flex;padding:4px;border-radius:4px}
.rx:hover{color:var(--bright);background:var(--hover)}
.rx svg{width:18px;height:18px}
.rbar{display:flex;align-items:center;gap:8px;padding:8px 16px 0;color:var(--muted);font-size:12px}
.rlist{flex:1;overflow-y:auto;padding:8px 12px 16px}
.rch{display:flex;align-items:center;gap:4px;margin:12px 4px 6px;color:var(--text);font-size:14px;font-weight:600}
.rch svg{width:16px;height:16px;color:var(--muted)}
.rch .m{color:var(--muted);font-weight:400;font-size:12px;margin-left:4px}
.res{position:relative;margin:0 0 8px;padding:8px 0 10px;border-radius:8px;background:var(--bg);border:1px solid var(--line);cursor:pointer}
.res:hover{border-color:var(--edge)}
.res .msg{padding-right:16px}
.res .msg:hover{background:none}
.res .msg.head{margin-top:0}
.res .media img,.res .media video{max-width:300px;max-height:200px}
.res .mos,.res .cfile,.res .file{width:min(300px,100%)}
.res .jump{position:absolute;top:8px;right:8px;display:none;border:0;border-radius:4px;padding:2px 8px;background:var(--chip);color:var(--text);font-size:12px;font-weight:600;z-index:2}
.res:hover .jump{display:block}
mark{background:rgba(240,178,50,.35);color:inherit;border-radius:2px}
.pager{display:flex;align-items:center;justify-content:center;gap:12px;padding:12px;color:var(--muted);font-size:14px}
.pager button{border:0;border-radius:4px;padding:4px 12px;background:var(--chip);color:var(--text)}
.pager button:disabled{opacity:.4;cursor:default}
#card{position:fixed;z-index:40;width:300px;border-radius:12px;overflow:hidden;background:var(--panel);border:1px solid var(--edge);box-shadow:0 8px 32px rgba(0,0,0,.45)}
#card .banner{height:105px;background:var(--accent) center/cover no-repeat}
#card .banner.small{height:60px}
#card .cava{position:absolute;left:10px;width:92px;height:92px;border-radius:50%;border:6px solid var(--panel);object-fit:cover;background:var(--accent);color:#fff;display:flex;align-items:center;justify-content:center;font-size:32px;font-weight:600}
#card .cbody{padding:52px 16px 16px}
#card .cname{display:flex;align-items:center;gap:6px;font-size:20px;font-weight:700;color:var(--bright);line-height:24px;word-break:break-word}
#card .cuser{font-size:14px;color:var(--text);margin-top:2px;display:flex;align-items:center;gap:6px}
#card .cbox{margin-top:12px}
#card h4{margin:0 0 6px;font-size:12px;font-weight:600;color:var(--bright)}
#card h4+*{margin-bottom:0}
#card .cbox h4:not(:first-child){margin-top:12px}
#card .since{display:flex;align-items:center;gap:8px;font-size:14px}
#card .since img,#card .since .gi{width:16px;height:16px;border-radius:4px;object-fit:cover;flex:none}
#card .since svg{width:16px;height:16px;color:var(--muted)}
#card .gi{background:var(--on);color:var(--text);display:inline-flex;align-items:center;justify-content:center;font-size:8px;font-weight:700}
#card .dot{width:4px;height:4px;border-radius:50%;background:var(--muted)}
.roles{display:flex;flex-wrap:wrap;gap:4px}
.role{display:flex;align-items:center;gap:4px;height:24px;padding:0 8px 0 6px;border-radius:8px;background:var(--hover);border:1px solid var(--on);font-size:12px;font-weight:500;color:var(--text)}
.role i{width:12px;height:12px;border-radius:50%;flex:none;background:#99aab5}
.role img{width:14px;height:14px;object-fit:contain}
.cnote{margin-top:12px;color:var(--muted);font-size:12px}
#viewer{position:fixed;inset:0;z-index:50;background:rgba(0,0,0,.86);display:flex;flex-direction:column;align-items:center;justify-content:center;gap:10px}
#viewer .vm{max-width:92vw;max-height:84vh;display:flex;align-items:center;justify-content:center}
#viewer .vm img,#viewer .vm video{max-width:92vw;max-height:84vh;object-fit:contain;border-radius:4px;display:block}
#viewer .vbar{display:flex;gap:16px;align-items:center;color:#dbdee1;font-size:14px;max-width:92vw}
#viewer .vbar span{white-space:nowrap;overflow:hidden;text-overflow:ellipsis}
#viewer .vbar a{color:#fff;opacity:.85;white-space:nowrap}
#viewer .vn,#viewer .vx{position:fixed;border:0;border-radius:50%;width:44px;height:44px;background:rgba(0,0,0,.55);color:#fff;display:flex;align-items:center;justify-content:center}
#viewer .vn:hover,#viewer .vx:hover{background:rgba(0,0,0,.8)}
#viewer .vn svg,#viewer .vx svg{width:22px;height:22px}
#viewer .vp{left:24px;top:50%;transform:translateY(-50%)}
#viewer .vq{right:24px;top:50%;transform:translateY(-50%)}
#viewer .vx{right:20px;top:20px}
::-webkit-scrollbar{width:12px;height:12px}::-webkit-scrollbar-thumb{background:var(--scroll);border-radius:8px;border:3px solid transparent;background-clip:padding-box}::-webkit-scrollbar-track{background:transparent}
@media (max-width:1100px){#results{position:absolute;right:0;top:0;bottom:0;z-index:20;width:min(420px,100%);min-width:0;box-shadow:-8px 0 24px rgba(0,0,0,.3)}}
@media (max-width:760px){:root{--railw:64px;--sidew:200px}#search{width:150px}#search:focus,#search.full{width:200px}#pop{width:280px}.media img,.media video{max-width:100%}.msg{padding-right:16px}#sub{display:none}}
</style>
</head>
<body>
<div id="bar"><span class="bi" id="barico"></span><span id="bartitle"></span></div>
<div id="app">
<nav id="rail"></nav>
<div id="frame">
<aside id="side">
<header id="guild"><span id="gname"></span></header>
<div id="list"></div>
</aside>
<main id="main">
<div id="top"><span class="ico" id="tico"></span><span id="crumb" hidden></span><span id="title"></span><span id="sub" hidden></span>
<div id="sbox"><input id="search" placeholder="Search" autocomplete="off" spellcheck="false" aria-label="Search"><span id="sicon"></span><div id="pop" hidden></div></div></div>
<div id="wrap"><div id="chat"><div id="log"></div><div id="present" hidden><span>You're viewing older messages</span><button id="jumpnow">Jump to present</button></div><div id="lock"><span id="lockico"></span><span id="locktext"></span></div></div><section id="results" hidden></section></div>
</main>
</div>
</div>
<footer id="foot"><div class="fa" id="footico"></div><div class="ft"><b id="name"></b><span id="made"></span><span id="made2"></span></div></footer>
<div id="card" hidden></div>
<div id="viewer" hidden></div>
<div id="tip" hidden></div>
<script>window.ARCHIVE = /*ARCHIVIST_DATA*/null;</script>
<script>
(function () {
  var D = window.ARCHIVE || {};
  ["channels", "servers"].forEach(function (k) { D[k] = D[k] || []; });
  ["authors", "ids", "members", "roles", "emojis", "emojiNames"].forEach(function (k) { D[k] = D[k] || {}; });
  D.title = D.title || "Archive";
  var PAGE = 200, MAXW = 1200, PER = 25;
  var ICON = {
    text: '<svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round"><path d="M10 3 8 21M16 3l-2 18M4.5 8.5h16M3.5 15.5h16"/></svg>',
    news: '<svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linejoin="round"><path d="M4 10v4h3l7 5V5L7 10H4Z"/><path d="M18 9a4 4 0 0 1 0 6"/></svg>',
    voice: '<svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linejoin="round"><path d="M4 10v4h4l5 4V6L8 10H4Z"/><path d="M16.5 8.5a5 5 0 0 1 0 7M19 6a8.5 8.5 0 0 1 0 12"/></svg>',
    forum: '<svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linejoin="round"><path d="M4 5h11v8H8l-4 3V5Z"/><path d="M15 9h5v10l-3-2h-7v-4"/></svg>',
    thread: '<svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linejoin="round"><path d="M4 6h16v10h-9l-4 3v-3H4V6Z"/></svg>',
    group: '<svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2"><circle cx="9" cy="9" r="3.5"/><circle cx="16.5" cy="10" r="2.5"/><path d="M3 19c.8-3.2 3.2-5 6-5s5.2 1.8 6 5M15 14.5c2.6 0 4.6 1.4 5.5 4"/></svg>',
    dm: '<svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2"><circle cx="12" cy="8.5" r="4"/><path d="M4.5 20c1-3.6 4-5.5 7.5-5.5s6.5 1.9 7.5 5.5"/></svg>',
    home: '<svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linejoin="round"><path d="M4 5h16v11H9l-5 4V5Z"/><path d="M8 9.5h8M8 12.5h5"/></svg>',
    chev: '<svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2.5" stroke-linecap="round" stroke-linejoin="round"><path d="m6 9 6 6 6-6"/></svg>',
    find: '<svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round"><circle cx="10.5" cy="10.5" r="6.5"/><path d="m15.5 15.5 5 5"/></svg>',
    close: '<svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2.4" stroke-linecap="round"><path d="M6 6l12 12M18 6 6 18"/></svg>',
    left: '<svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2.4" stroke-linecap="round" stroke-linejoin="round"><path d="m15 5-7 7 7 7"/></svg>',
    right: '<svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2.4" stroke-linecap="round" stroke-linejoin="round"><path d="m9 5 7 7-7 7"/></svg>',
    file: '<svg viewBox="0 0 24 32" fill="none" stroke="currentColor" stroke-width="1.6" stroke-linejoin="round"><path d="M3 2h12l6 6v22H3V2Z"/><path d="M15 2v6h6"/></svg>',
    sticker: '<svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linejoin="round"><path d="M4 4h16v9l-7 7H4V4Z"/><path d="M13 20v-5a2 2 0 0 1 2-2h5"/></svg>',
    cake: '<svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linejoin="round"><path d="M4 20h16v-8H4v8Z"/><path d="M4 15c2 1.5 4 1.5 5.3 0 1.4 1.5 4 1.5 5.4 0 1.3 1.5 3.3 1.5 5.3 0M12 12V8M12 4.5v.5"/></svg>',
    reply: '<svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round"><path d="M9 7 4 12l5 5"/><path d="M4 12h10a6 6 0 0 1 6 6v1"/></svg>'
  };
  ICON.stage = ICON.voice;
  ICON.forum = '<svg viewBox="0 0 24 24" fill="currentColor"><path d="M3 5.6A2.6 2.6 0 0 1 5.6 3h7.8A2.6 2.6 0 0 1 16 5.6v4.8a2.6 2.6 0 0 1-2.6 2.6H8.3l-3.6 2.9A1 1 0 0 1 3 15.100V5.600Z"/><path d="M18 8.5h.4A2.6 2.6 0 0 1 21 11.100v8.800a1 1 0 0 1-1.600.800L16.400 18h-5a2.600 2.600 0 0 1-2.500-2h4.500A4.600 4.600 0 0 0 18 11.400V8.500Z"/></svg>';
  ICON.post = '<svg viewBox="0 0 24 24" fill="currentColor"><path d="M12 3c5.100 0 9 3.500 9 7.900s-3.900 7.900-9 7.900c-.800 0-1.600-.100-2.400-.300L5.300 21a.700.700 0 0 1-1-.800l.900-3.600C3.800 15.200 3 13.200 3 10.900 3 6.500 6.900 3 12 3Z"/></svg>';
  ICON.lost = '<svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="1.6" stroke-linejoin="round" stroke-linecap="round"><rect x="3" y="4.500" width="18" height="15" rx="2.500"/><circle cx="8.500" cy="10" r="1.700"/><path d="m4 17 4.500-4 3.500 3 3-2.500 5 4.500M3.500 3.500l17 17"/></svg>';
  ICON.lock = '<svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linejoin="round" stroke-linecap="round"><rect x="5" y="10.500" width="14" height="9.500" rx="2"/><path d="M8 10.500V8a4 4 0 0 1 8 0v2.500"/></svg>';
  ICON.box = '<svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linejoin="round" stroke-linecap="round"><path d="M3.500 5h17v4h-17V5Z"/><path d="M5 9v10h14V9M10 13h4"/></svg>';
  ICON.crumb = '<svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2.6" stroke-linecap="round" stroke-linejoin="round"><path d="m9 6 6 6-6 6"/></svg>';
  ICON.chat = '<svg viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linejoin="round"><path d="M4 5h16v11H9l-5 4V5Z"/></svg>';
  var EMOJI = null, TWEMOJI = "https://cdn.jsdelivr.net/gh/jdecked/twemoji@15.1.0/assets/svg/";
  try {
    EMOJI = new RegExp("(?:\\p{Regional_Indicator}{2}|[#*0-9]\\uFE0F?\\u20E3|\\u{1F3F4}[\\u{E0020}-\\u{E007E}]+\\u{E007F}|" +
      "(?:\\p{Emoji_Modifier_Base}\\p{Emoji_Modifier}|\\p{Emoji_Presentation}|\\p{Extended_Pictographic}\\uFE0F)\\p{Emoji_Modifier}?" +
      "(?:\\u200D(?:\\p{Emoji_Presentation}|\\p{Extended_Pictographic})\\uFE0F?\\p{Emoji_Modifier}?)*)", "gu");
  } catch (e) { EMOJI = null; }
  var KEYS = [["from", "user", "user"], ["mentions", "user", "user"], ["has", "has", "link, embed or file"],
    ["before", "date", "specific date"], ["during", "date", "specific date"], ["after", "date", "specific date"], ["in", "chan", "channel"]];
  var HAS = ["link", "embed", "file", "image", "video", "sound", "sticker"];
  var byId = {}, chanById = {}, serverOf = {}, serverByKey = {}, firstOf = {}, people = {};
  D.channels.forEach(function (c, ci) {
    if (c.id) chanById[c.id] = ci;
    c.msgs.forEach(function (m, mi) { byId[m[3]] = [ci, mi]; });
  });
  D.servers.forEach(function (s) {
    serverByKey[s.id] = s;
    s.groups.forEach(function (g) {
      g.items.forEach(function (it) {
        if (it[0] < 0) return;
        serverOf[it[0]] = s.id;
        if (firstOf[s.id] == null) firstOf[s.id] = it[0];
      });
    });
  });
  D.channels.forEach(function (c, ci) {
    if (serverOf[ci] != null) return;
    var s = serverByKey["?"];
    if (!s) { s = serverByKey["?"] = {id: "?", name: "Other", icon: "", groups: [{id: "", name: "", items: []}]}; D.servers.push(s); firstOf["?"] = ci; }
    s.groups[0].items.push([ci, c.name, c.kind || "text", 0]);
    serverOf[ci] = "?";
  });
  var cur = -1, lo = 0, hi = 0, curServer = null, lastIn = {}, busy = false, view = null, lists = {}, topOf = {};
  D.servers.forEach(function (s) {
    s.groups.forEach(function (g, gi) {
      var top = null;
      g.items.forEach(function (it, ii) {
        if (it[3] && top) { top.subs.push(it[0]); topOf[it[0]] = top; return; }
        top = {key: s.id + "|" + gi + "|" + ii, server: s.id, label: it[1], kind: it[2], index: it[0], subs: []};
        lists[top.key] = top;
      });
    });
  });
  var shut = {};
  try { shut = JSON.parse(localStorage.getItem("archivist-shut") || "{}") || {}; } catch (e) { shut = {}; }

  function $(id) { return document.getElementById(id); }
  function esc(s) { return String(s == null ? "" : s).replace(/[&<>"']/g, function (ch) { return {"&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;", "'": "&#39;"}[ch]; }); }
  function src(p) {
    if (!p) return "";
    if (/^https?:/i.test(p)) return esc(p);
    return esc(p.split("/").map(encodeURIComponent).join("/"));
  }
  function color(c) { return /^#[0-9a-f]{6}$/i.test(c || "") ? c : ""; }
  function when(t) { var d = new Date(t); return isNaN(d) ? null : d; }
  function sameDay(a, b) { return a.getFullYear() === b.getFullYear() && a.getMonth() === b.getMonth() && a.getDate() === b.getDate(); }
  function time(d) { return d.toLocaleTimeString(undefined, {hour: "numeric", minute: "2-digit"}); }
  function stamp(t) {
    var d = when(t);
    if (!d) return String(t || "");
    var now = new Date(), y = new Date(now.getFullYear(), now.getMonth(), now.getDate() - 1);
    if (sameDay(d, now)) return "Today at " + time(d);
    if (sameDay(d, y)) return "Yesterday at " + time(d);
    return d.toLocaleDateString(undefined, {year: "numeric", month: "2-digit", day: "2-digit"}) + " " + time(d);
  }
  function full(t) { var d = when(t); return d ? d.toLocaleString(undefined, {weekday: "long", year: "numeric", month: "long", day: "numeric", hour: "numeric", minute: "2-digit"}) : ""; }
  function clock(t) { var d = when(t); return d ? time(d) : ""; }
  function dayOf(t) { var d = when(t); return d ? d.toLocaleDateString(undefined, {year: "numeric", month: "long", day: "numeric"}) : ""; }
  function shortDate(d) { return d ? d.toLocaleDateString(undefined, {year: "numeric", month: "short", day: "numeric"}) : ""; }
  function created(id) {
    if (!/^\d{15,}$/.test(String(id || ""))) return null;
    try { return new Date(Number((BigInt(id) >> BigInt(22)) + BigInt(1420070400000))); } catch (e) { return null; }
  }
  function letters(name) {
    var words = String(name || "?").replace(/[^\p{L}\p{N}\s]/gu, "").trim().split(/\s+/).filter(Boolean);
    return esc((words.length ? words.slice(0, 3).map(function (w) { return w.charAt(0); }).join("") : String(name || "?").charAt(0)) || "?");
  }
  function kindIcon(kind) { return ICON[kind] || ICON.text; }
  function guildOf(ci) { var k = serverOf[ci]; return D.members[k] || D.roles[k] ? k : ""; }
  function label(ci) { var c = D.channels[ci]; return c ? c.name : ""; }

  function person(name, gid) {
    var key = (gid || "") + "\u0000" + name;
    if (people[key]) return people[key];
    var a = D.authors[name] || [], mem = gid && D.members[gid] && D.members[gid][name], roles = (gid && D.roles[gid]) || {};
    var p = {name: name, shown: (mem && mem[0]) || a[0] || name, avatar: (mem && mem[1]) || a[1] || "", global: a[1] || "",
      bot: a[2], id: a[3] || "", count: a[4] || 0, banner: (mem && mem[4]) || a[5] || "", accent: color(a[6]),
      member: mem || null, roles: [], color: "", color2: "", icon: ""};
    if (mem) {
      p.roles = (mem[2] || []).filter(function (r) { return roles[r]; }).sort(function (x, y) { return roles[y][2] - roles[x][2]; });
      p.roles.some(function (r) { if (color(roles[r][1])) { p.color = roles[r][1]; p.color2 = color(roles[r][4]); return true; } return false; });
      p.roles.some(function (r) { if (roles[r][3]) { p.icon = roles[r][3]; return true; } return false; });
    }
    people[key] = p;
    return p;
  }
  function tint(p) {
    if (p.color && p.color2) return ' style="background:linear-gradient(90deg,' + p.color + "," + p.color2 + ');-webkit-background-clip:text;background-clip:text;color:transparent"';
    return p.color ? ' style="color:' + p.color + '"' : "";
  }
  function who(p, gid, cls) {
    return '<span class="' + cls + ' u" data-u="' + esc(p.name) + '" data-g="' + esc(gid) + '"' + tint(p) + ">" + esc(p.shown) + "</span>";
  }
  function face(p, gid, cls, clickable) {
    var data = clickable ? ' data-u="' + esc(p.name) + '" data-g="' + esc(gid) + '"' : "";
    var c = cls + (clickable ? " u" : "");
    if (p.avatar) return '<img class="' + c + '"' + data + ' loading="lazy" alt="" data-i="' + esc((p.shown || "?").charAt(0).toUpperCase()) + '" src="' + src(p.avatar) + '"' + (p.global && p.global !== p.avatar ? ' data-alt="' + src(p.global) + '"' : "") + ">";
    return '<div class="' + c + '"' + data + ">" + esc((p.shown || "?").charAt(0).toUpperCase()) + "</div>";
  }
  function roleIcon(p) {
    if (!p.icon) return "";
    if (/^https?:/i.test(p.icon)) return '<img class="ricon" alt="" src="' + src(p.icon) + '">';
    return '<span class="ricon">' + esc(p.icon) + "</span>";
  }
  function emoji(id, name, anim) {
    var s = D.emojis[id] || ("https://cdn.discordapp.com/emojis/" + id + "." + (anim ? "gif" : "png"));
    return '<img class="emoji" loading="lazy" alt=":' + esc(name) + ':" title=":' + esc(name) + ':" src="' + src(s) + '">';
  }
  function twemoji(ch) {
    var points = [], text = ch.indexOf("‍") < 0 ? ch.replace(/️/g, "") : ch;
    for (var i = 0; i < text.length; i++) {
      var cp = text.codePointAt(i);
      if (cp > 0xFFFF) i++;
      points.push(cp.toString(16));
    }
    return '<img class="emoji uni" loading="lazy" draggable="false" alt="' + esc(ch) + '" src="' + TWEMOJI + points.join("-") + '.svg">';
  }
  function blocks(lines) {
    var out = "", i = 0, m, pad;
    while (i < lines.length) {
      var line = lines[i];
      if (/^&gt;&gt;&gt; /.test(line)) return out + '<div class="quote">' + blocks([line.slice(13)].concat(lines.slice(i + 1))) + "</div>";
      if (/^&gt; /.test(line)) {
        var q = [];
        while (i < lines.length && /^&gt; /.test(lines[i])) { q.push(lines[i].slice(5)); i++; }
        out += '<div class="quote">' + blocks(q) + "</div>";
        continue;
      }
      if ((m = /^(#{1,3}) +(.+)$/.exec(line))) out += '<div class="h h' + m[1].length + '">' + m[2] + "</div>";
      else if ((m = /^-# +(.+)$/.exec(line))) out += '<div class="subtext">' + m[1] + "</div>";
      else if ((m = /^( *)[-*] +(.+)$/.exec(line))) {
        pad = Math.min(4, Math.floor(m[1].length / 2));
        out += '<div class="li' + (pad ? ' in" style="margin-left:' + pad * 16 + 'px' : "") + '">' + m[2] + "</div>";
      } else if ((m = /^( *)(\d{1,9})\. +(.+)$/.exec(line))) {
        pad = Math.min(4, Math.floor(m[1].length / 2));
        out += '<div class="li num" data-n="' + m[2] + '."' + (pad ? ' style="margin-left:' + pad * 16 + 'px"' : "") + ">" + m[3] + "</div>";
      } else out += '<div class="ln">' + (line || "<br>") + "</div>";
      i++;
    }
    return out;
  }
  var spoilers = 0;
  function fmt(raw, gid) {
    var keep = [];
    function hold(h) { keep.push(h); return "\u0001" + (keep.length - 1) + "\u0002"; }
    var t = String(raw || "").replace(/\\n/g, "\n").replace(/\r/g, "");
    if (!t.trim()) return "";
    t = t.replace(/```(?:[\w+-]*\n)?([\s\S]*?)```/g, function (_, c) { return hold("<pre>" + esc(c.replace(/\n$/, "")) + "</pre>"); });
    t = t.replace(/`([^`\n]+)`/g, function (_, c) { return hold("<code>" + esc(c) + "</code>"); });
    t = t.replace(/<(a?):(\w+):(\d+)>/g, function (_, a, n, id) { return hold(emoji(id, n, a)); });
    t = t.replace(/<@!?(\d+)>/g, function (_, id) {
      var name = D.ids[id];
      if (!name) return hold('<span class="mention plain">@unknown-user</span>');
      var p = person(name, gid);
      return hold('<span class="mention u" data-u="' + esc(name) + '" data-g="' + esc(gid) + '">@' + esc(p.shown) + "</span>");
    });
    t = t.replace(/<@&(\d+)>/g, function (_, id) {
      var r = gid && D.roles[gid] && D.roles[gid][id], c = r && color(r[1]);
      if (!r) return hold('<span class="mention plain">@unknown-role</span>');
      return hold('<span class="mention plain"' + (c ? ' style="color:' + c + ";background:" + c + '22"' : "") + ">@" + esc(r[0]) + "</span>");
    });
    t = t.replace(/@(everyone|here)\b/g, function (_, w) { return hold('<span class="mention plain">@' + w + "</span>"); });
    t = t.replace(/<#(\d+)>/g, function (_, id) {
      var ci = chanById[id];
      return hold(ci == null ? '<span class="mention plain">#unknown</span>' : '<span class="mention ch" data-c="' + ci + '">#' + esc(label(ci)) + "</span>");
    });
    t = t.replace(/<t:(-?\d+)(?::\w)?>/g, function (_, s) { return hold('<code title="' + esc(full(+s * 1000)) + '">' + esc(stamp(+s * 1000)) + "</code>"); });
    t = t.replace(/\[([^\]\n]+)\]\((https?:\/\/[^\s)]+)\)/g, function (_, words, u) {
      return hold('<a href="' + esc(u) + '" target="_blank" rel="noopener noreferrer" title="' + esc(u) + '">' + esc(words) + "</a>");
    });
    t = t.replace(/https?:\/\/[^\s<>]+[^\s<>.,!?;:'")\]]/g, function (u) {
      return hold('<a href="' + esc(u) + '" target="_blank" rel="noopener noreferrer">' + esc(u) + "</a>");
    });
    if (EMOJI) t = t.replace(EMOJI, function (ch) { return hold(twemoji(ch)); });
    var h = esc(t);
    h = h.replace(/\|\|([\s\S]+?)\|\|/g, function (_, c) { return '<font class="spoiler" data-sp="' + (++spoilers) + '">' + c + "</font>"; });
    h = h.replace(/\*\*([\s\S]+?)\*\*/g, "<b>$1</b>");
    h = h.replace(/__([\s\S]+?)__/g, "<u>$1</u>");
    h = h.replace(/~~([\s\S]+?)~~/g, "<s>$1</s>");
    h = h.replace(/(^|[\s(>])\*([^*\n]+)\*(?=$|[\s).,!?<])/gm, "$1<i>$2</i>");
    h = h.replace(/(^|[\s(>])_([^_\n]+)_(?=$|[\s).,!?<])/gm, "$1<i>$2</i>");
    return blocks(h.split("\n")).replace(/\u0001(\d+)\u0002/g, function (_, i) { return keep[+i]; });
  }
  function plain(raw) {
    return String(raw || "").replace(/\\n/g, "\n").replace(/```[\s\S]*?```/g, " ")
      .replace(/^(?:#{1,3} +|-# +|>>> |> | *[-*] +)/gm, "").replace(/\*\*|__|~~|\|\||`/g, "").replace(/\s+/g, " ")
      .replace(/<a?:(\w+):\d+>/g, ":$1:").replace(/<#(\d+)>/g, function (_, id) { return "#" + (chanById[id] != null ? label(chanById[id]) : "channel"); })
      .replace(/<@&(\d+)>/g, "@role")
      .replace(/<@!?(\d+)>/g, function (_, id) { return "@" + ((D.authors[D.ids[id]] || [])[0] || D.ids[id] || "user"); }).trim().slice(0, 140);
  }
  function isImage(type, name) { return /^image\//.test(type || "") || /\.(png|jpe?g|gif|webp|bmp|avif)$/i.test(name || ""); }
  function isVideo(type, name) { return /^video\//.test(type || "") || /\.(mp4|webm|mov|m4v)$/i.test(name || ""); }
  function isAudio(type, name) { return /^audio\//.test(type || "") || /\.(mp3|ogg|wav|m4a|flac)$/i.test(name || ""); }
  function size(n) {
    n = +n || 0;
    if (n < 1024) return n + " bytes";
    if (n < 1048576) return (n / 1024).toFixed(2) + " KB";
    return (n / 1048576).toFixed(2) + " MB";
  }
  function mosaic(cells) {
    var n = cells.length, rows = [], i = 0, h = '<div class="mos">';
    function cell(c, cls) { return '<div class="mc' + (cls || "") + '">' + c + "</div>"; }
    if (n === 3) return h + '<div class="mr">' + cell(cells[0], " wide") + '<div class="mcol">' + cell(cells[1]) + cell(cells[2]) + "</div></div></div>";
    if (n === 2 || n === 4) rows = n === 2 ? [2] : [2, 2];
    else { if (n % 3) rows.push(n % 3); for (var k = 0; k < Math.floor(n / 3); k++) rows.push(3); }
    rows.forEach(function (count) {
      h += '<div class="mr' + (count === 1 ? " one" : "") + '">';
      for (var j = 0; j < count; j++) h += cell(cells[i++]);
      h += "</div>";
    });
    return h + "</div>";
  }
  function attachments(list) {
    var media = [], files = [];
    list.forEach(function (a) {
      var name = a[0], s = src(a[1]), type = a[2], hide = /^SPOILER_/i.test(name) ? " blur" : "";
      if (isImage(type, name)) media.push('<img class="pic' + hide + '" loading="lazy" alt="' + esc(name) + '" data-name="' + esc(name) + '" src="' + s + '">');
      else if (isVideo(type, name)) media.push('<video controls preload="metadata" title="' + esc(name) + '" src="' + s + '"></video>');
      else if (isAudio(type, name)) files.push('<div class="file">' + ICON.file + '<div class="fn"><a href="' + s + '" target="_blank" rel="noopener noreferrer">' + esc(name) + '</a><div class="sz">' + size(a[3]) + '</div><audio controls preload="none" src="' + s + '"></audio></div></div>');
      else if (a[4]) files.push('<div class="cfile"><pre>' + esc(a[4]) + '</pre><div class="cf"><button class="tg" aria-label="Show more">' + ICON.chev + '</button><div class="fn"><a href="' + s + '" target="_blank" rel="noopener noreferrer">' + esc(name) + '</a><div class="sz">' + size(a[3]) + "</div></div></div></div>");
      else files.push('<div class="file">' + ICON.file + '<div class="fn"><a href="' + s + '" target="_blank" rel="noopener noreferrer">' + esc(name) + '</a><div class="sz">' + size(a[3]) + "</div></div></div>");
    });
    return (media.length > 1 ? mosaic(media) : media.length ? '<div class="media">' + media[0] + "</div>" : "") + files.join("");
  }
  function pick(o) { return o && (o.url || o.proxy_url) || ""; }
  function embed(e, gid) {
    var video = pick(e.video), image = pick(e.image), thumb = pick(e.thumbnail);
    if (e.type === "gifv" && video) return '<div class="media"><video class="pic" autoplay loop muted playsinline poster="' + src(thumb) + '" src="' + src(video) + '"></video></div>';
    if (e.type === "image" && (thumb || image || e.url)) return '<div class="media"><img class="pic" loading="lazy" alt="" src="' + src(image || thumb || e.url) + '"></div>';
    var c = e.color != null ? "#" + ("000000" + (+e.color).toString(16)).slice(-6) : "";
    var h = '<div class="embed"' + (c ? ' style="border-left-color:' + c + '"' : "") + "><div>";
    if (thumb && e.type !== "video") h += '<img class="ethumb pic" loading="lazy" alt="" src="' + src(thumb) + '">';
    if (e.provider && e.provider.name) h += '<div class="prov">' + esc(e.provider.name) + "</div>";
    if (e.author && e.author.name) h += '<div class="eauth">' + (e.author.icon_url ? '<img alt="" src="' + src(e.author.icon_url) + '">' : "") + esc(e.author.name) + "</div>";
    if (e.title) h += '<div class="etitle">' + (e.url ? '<a href="' + esc(e.url) + '" target="_blank" rel="noopener noreferrer">' + esc(e.title) + "</a>" : esc(e.title)) + "</div>";
    if (e.description) h += '<div class="edesc">' + fmt(e.description, gid) + "</div>";
    if (e.fields && e.fields.length) {
      h += '<div class="fields">';
      e.fields.forEach(function (f) { h += '<div class="field' + (f.inline ? " inline" : "") + '"><b>' + fmt(f.name, gid) + "</b>" + fmt(f.value, gid) + "</div>"; });
      h += "</div>";
    }
    if (e.type === "video" && (thumb || image)) h += '<a href="' + esc(e.url || video) + '" target="_blank" rel="noopener noreferrer"><img class="eimg" loading="lazy" alt="" src="' + src(thumb || image) + '"></a>';
    else if (image) h += '<img class="eimg pic" loading="lazy" alt="" src="' + src(image) + '">';
    if (e.footer && e.footer.text) h += '<div class="efoot">' + (e.footer.icon_url ? '<img alt="" src="' + src(e.footer.icon_url) + '">' : "") + esc(e.footer.text) + (e.timestamp ? " &middot; " + esc(stamp(e.timestamp)) : "") + "</div>";
    return h + "</div></div>";
  }
  function stickerCard(name) { return '<div class="stk">' + ICON.sticker + esc(name) + "</div>"; }
  function stickers(list) {
    return '<div class="stickers">' + list.map(function (s) {
      if (!s[1] || s[2] === "json") return stickerCard(s[0]);
      return '<img class="sticker" loading="lazy" alt="' + esc(s[0]) + '" title="' + esc(s[0]) + '" src="' + src(s[1]) + '">';
    }).join("") + "</div>";
  }
  function onlyMedia(m) {
    var body = String(m[2] || "").trim();
    if (!body || !/^https?:\/\/\S+$/.test(body) || !m[7]) return false;
    return m[7].some(function (e) { return (e.type === "gifv" || e.type === "image" || e.type === "video") && (e.url === body || !e.url); });
  }
  function textOf(m) { return m[10] && /^\[sticker\] /.test(m[2] || "") ? "" : m[2]; }
  function reactions(list) {
    return '<div class="reacts">' + list.map(function (r) {
      var f = esc(r[0]), m = /^<?(a?):?(\w+):(\d+)>?$/.exec(r[0]);
      if (m) f = emoji(m[3], m[2], m[1]);
      else if (D.emojiNames[r[0]]) f = '<img src="' + src(D.emojiNames[r[0]]) + '" alt="' + esc(r[0]) + '">';
      else if (EMOJI && r[0].replace(EMOJI, "") === "") f = twemoji(r[0]);
      return '<div class="react" title="' + esc(r[0]) + '">' + f + "<span>" + esc(r[1]) + "</span></div>";
    }).join("") + "</div>";
  }
  function isPost(c) { return !!(c && c.post); }
  function tagRow(c) {
    if (!c.tags || !c.tags.length) return "";
    return '<div class="tags">' + c.tags.map(function (t) {
      var e = t[1] || "", icon = "";
      if (/^\d+$/.test(e)) icon = '<img alt="" src="https://cdn.discordapp.com/emojis/' + e + '.png?size=32">';
      else if (e) icon = EMOJI && e.replace(EMOJI, "") === "" ? twemoji(e) : esc(e);
      return '<span class="tag">' + icon + esc(t[0]) + "</span>";
    }).join("") + "</div>";
  }
  function replyBar(m, gid) {
    var at = byId[m[4]];
    if (!at) return '<div class="reply gone">' + ICON.reply.replace("<svg", '<svg width="16" height="16"') + "Original message wasn't archived</div>";
    var r = D.channels[at[0]].msgs[at[1]], p = person(r[1], gid), text = textOf(r);
    var hint = plain(text) || (r[10] ? "Sticker" : r[6] || r[7] ? "Click to see attachment" : "");
    return '<div class="reply" data-j="' + esc(m[4]) + '">' + face(p, gid, "mini", false) + who(p, gid, "who") + '<span class="rt">' + esc(hint) + "</span></div>";
  }
  function one(m, prev, ci, gid, lite) {
    var c = D.channels[ci], p = person(m[1], gid), d = when(m[0]), head = true;
    var starter = !lite && isPost(c) && m[3] === c.id;
    if (prev && prev[1] === m[1] && !m[4] && d && when(prev[0]) && d - when(prev[0]) < 420000) head = false;
    if (prev && isPost(c) && prev[3] === c.id) head = true;
    var h = '<div class="msg' + (head ? " head" : "") + (head && m[4] ? " has-reply" : "") + '" data-id="' + esc(m[3]) + '" data-c="' + ci + '">';
    if (head) {
      if (m[4]) h += replyBar(m, gid);
      h += face(p, gid, "ava", true) + '<div class="hd">' + who(p, gid, "who") + roleIcon(p) +
        (c.op && p.id && c.op === p.id ? '<span class="op" title="Original poster">OP</span>' : "") + (p.bot ? '<span class="bot">APP</span>' : "") +
        '<span class="when" title="' + esc(full(m[0])) + '">' + esc(stamp(m[0])) + "</span></div>";
    } else {
      h += '<span class="side" title="' + esc(full(m[0])) + '">' + esc(clock(m[0])) + "</span>";
    }
    var text = textOf(m), body = onlyMedia(m) ? "" : fmt(text, gid);
    var bare = String(text || "").replace(/<a?:\w+:\d+>/g, "");
    if (EMOJI) bare = bare.replace(EMOJI, "");
    var jumbo = !bare.trim() && String(text || "").trim() && !/\n/.test(String(text).replace(/\\n/g, "\n").trim());
    if (body) {
      if (m[5]) body = /<\/div>$/.test(body) && !/<\/pre><\/div>$/.test(body) ? body.replace(/<\/div>$/, '<span class="edited">(edited)</span></div>') : body + '<span class="edited">(edited)</span>';
      h += '<div class="body' + (jumbo ? " jumbo" : "") + '">' + body + "</div>";
    }
    if (m[10]) h += stickers(m[10]);
    if (m[6]) h += attachments(m[6]);
    if (m[7]) h += m[7].map(function (e) { return embed(e, gid); }).join("");
    if (m[9] && !starter) h += reactions(m[9]);
    h += "</div>";
    if (starter) h += (m[9] ? '<div class="srow">' + reactions(m[9]) + "</div>" : "") + '<div class="band"></div>';
    return h;
  }

  function rail() {
    var h = "";
    D.servers.forEach(function (s) {
      var on = s.id === curServer ? " on" : "";
      if (s.home) { h += '<div class="srv' + on + '" data-s="' + esc(s.id) + '" data-tip="Direct Messages">' + ICON.home + '</div><div class="sep"></div>'; return; }
      if (s.icon) h += '<div class="srv pic' + on + '" data-s="' + esc(s.id) + '" data-tip="' + esc(s.name) + '"><img alt="" src="' + src(s.icon) + '" data-name="' + letters(s.name) + '"></div>';
      else h += '<div class="srv' + on + '" data-s="' + esc(s.id) + '" data-tip="' + esc(s.name) + '">' + letters(s.name) + "</div>";
    });
    $("rail").innerHTML = h;
  }
  var SHOWN = 8;
  function lastId(ci) { var list = D.channels[ci].msgs; return list.length ? list[list.length - 1][3] : "0"; }
  function newest(a, b) {
    var x = lastId(a), y = lastId(b);
    return x.length !== y.length ? y.length - x.length : x < y ? 1 : x > y ? -1 : 0;
  }
  function sidebar() {
    var s = serverByKey[curServer], h = "";
    if (!s) { $("list").innerHTML = ""; return; }
    $("gname").textContent = s.name;
    s.groups.forEach(function (g, gi) {
      var key = s.id + "/" + g.id, closed = g.name && shut[key];
      if (g.name) h += '<div class="cat' + (closed ? " shut" : "") + '" data-k="' + esc(key) + '"><span>' + esc(g.name) + "</span>" + ICON.chev + "</div>";
      var tops = [];
      g.items.forEach(function (it, ii) {
        if (it[3] && tops.length) tops[tops.length - 1].subs.push(it);
        else tops.push({it: it, subs: [], key: s.id + "|" + gi + "|" + ii});
      });
      tops.forEach(function (top) {
        var it = top.it, ci = it[0], kind = it[2], listed = view === top.key, on = (ci >= 0 && ci === cur) || listed;
        var open = top.subs.filter(function (sub) { return sub[0] === cur; })[0];
        if (closed && !on && !open) return;
        var c = ci >= 0 ? D.channels[ci] : null, clickable = ci >= 0 || top.subs.length;
        var tip = c ? ' title="' + esc(c.msgs.length.toLocaleString()) + ' archived messages"' : top.subs.length ? ' title="' + top.subs.length.toLocaleString() + ' archived"' : ' title="Not archived"';
        var cls = "chan" + (on ? " on" : "") + (clickable ? "" : " ghost") + (kind === "dm" || kind === "group" ? " dm" : "");
        var lead = kindIcon(kind);
        if (kind === "dm" || kind === "group") lead = c && c.icon ? '<img class="dmava" alt="" src="' + src(c.icon) + '">' : '<div class="dmava">' + (kind === "group" ? ICON.group.replace("<svg", '<svg width="18" height="18"') : esc((it[1] || "?").charAt(0).toUpperCase())) + "</div>";
        h += '<div class="' + cls + '"' + (ci >= 0 ? ' data-i="' + ci + '"' : top.subs.length ? ' data-f="' + esc(top.key) + '"' : "") + tip + ">" + lead + '<span class="n">' + esc(it[1]) + "</span>" +
          (top.subs.length && ci < 0 ? '<span class="ct">' + top.subs.length + "</span>" : "") + "</div>";
        if (closed && !open) return;
        var subs = top.subs.slice().sort(function (a, b) { return newest(a[0], b[0]); });
        var show = closed ? [] : subs.slice(0, SHOWN);
        if (open && show.indexOf(open) < 0) show.push(open);
        var extra = !closed && subs.length > show.length;
        show.forEach(function (sub, si) {
          var sc = D.channels[sub[0]];
          h += '<div class="chan sub' + (sub[0] === cur ? " on" : "") + (si === show.length - 1 && !extra ? " last" : "") + '" data-i="' + sub[0] + '" title="' + esc(sc.msgs.length.toLocaleString()) + ' archived messages"><span class="n">' + esc(sub[1]) + "</span></div>";
        });
        if (extra) h += '<div class="chan sub all last" data-f="' + esc(top.key) + '"><span class="n">See all ' + subs.length.toLocaleString() + (kind === "forum" ? " posts" : " threads") + "</span></div>";
      });
    });
    $("list").innerHTML = h || '<div class="empty">Nothing archived here.</div>';
  }
  function setServer(key) {
    if (!serverByKey[key]) return;
    curServer = key;
    rail();
    sidebar();
    var s = serverByKey[key];
    $("search").placeholder = s.home ? "Search" : "Search " + s.name;
    $("bartitle").textContent = s.name;
    $("barico").innerHTML = s.home ? ICON.home : s.icon ? '<img alt="" src="' + src(s.icon) + '">' : "";
  }
  function header(icon, title, crumb, sub, tip) {
    $("tico").innerHTML = icon;
    $("title").textContent = title;
    $("title").title = tip || "";
    var cr = $("crumb");
    cr.hidden = !crumb;
    cr.innerHTML = crumb ? "<span>" + esc(crumb.name) + "</span>" + ICON.crumb : "";
    if (crumb) { cr.setAttribute("data-i", crumb.index >= 0 ? crumb.index : ""); cr.setAttribute("data-f", crumb.key || ""); }
    $("sub").hidden = !sub;
    $("sub").textContent = sub || "";
    $("sub").title = sub || "";
  }
  function openList(key) {
    var top = lists[key];
    if (!top) return;
    view = key;
    cur = -1;
    if (curServer !== top.server) setServer(top.server); else sidebar();
    var forum = top.kind === "forum", noun = forum ? "post" : "thread", gid = D.members[top.server] || D.roles[top.server] ? top.server : "";
    header(kindIcon(top.kind), top.label, null, top.subs.length.toLocaleString() + " archived " + noun + (top.subs.length === 1 ? "" : "s"));
    var h = '<div class="start"><div class="big">' + kindIcon(top.kind) + "</div><h1>" + esc(top.label) + "</h1><p>" +
      top.subs.length.toLocaleString() + " " + noun + (top.subs.length === 1 ? "" : "s") + " from " + (forum ? "this forum" : "#" + esc(top.label)) + ' in this archive, newest activity first.</p></div><div class="posts">';
    top.subs.slice().sort(newest).forEach(function (ci) {
      var c = D.channels[ci], first = c.msgs[0], last = c.msgs[c.msgs.length - 1], thumb = "";
      if (!first) return;
      var p = person(first[1], gid), words = plain(textOf(first));
      (first[6] || []).some(function (a) { if (isImage(a[2], a[0]) && !/^SPOILER_/i.test(a[0])) { thumb = a[1]; return true; } return false; });
      h += '<div class="post" data-i="' + ci + '"><div class="pb"><div class="pt">' + esc(c.name) + "</div>" + tagRow(c) +
        '<div class="pp"><b' + tint(p) + ">" + esc(p.shown) + ":</b> " + esc(words || (first[6] ? "Attachment" : first[7] ? "Embed" : "")) + "</div>" +
        '<div class="pm">' + ICON.chat + "<span>" + c.msgs.length.toLocaleString() + "</span><i></i><span>" + esc(stamp(last[0])) + "</span></div></div>" +
        (thumb ? '<img class="thumb" loading="lazy" alt="" src="' + src(thumb) + '">' : "") + "</div>";
    });
    $("log").innerHTML = h + "</div>";
    $("log").scrollTop = 0;
    $("present").hidden = true;
    $("lock").hidden = true;
  }
  function anchor() {
    var log = $("log"), top = log.getBoundingClientRect().top, list = log.querySelectorAll(".msg");
    for (var i = 0; i < list.length; i++) {
      var r = list[i].getBoundingClientRect();
      if (r.bottom > top) return {id: list[i].getAttribute("data-id"), off: r.top - top};
    }
    return null;
  }
  function restore(a) {
    var log = $("log");
    if (!a) return;
    var el = log.querySelector('.msg[data-id="' + a.id + '"]');
    if (el) log.scrollTop += el.getBoundingClientRect().top - log.getBoundingClientRect().top - a.off;
  }
  function startBlock(c) {
    var html = startInner(c);
    if (!c.older) return html;
    return html.replace(/<\/div>$/, '<p class="older">' + c.older.toLocaleString() + " older message" + (c.older === 1 ? " is" : "s are") +
      " too many for one page and are only in messages.txt.</p></div>");
  }
  function startInner(c) {
    var dm = c.kind === "dm" || c.kind === "group", top = topOf[cur], count = c.msgs.length.toLocaleString() + " archived message" + (c.msgs.length === 1 ? "" : "s");
    if (isPost(c)) return '<div class="start fp"><div class="big">' + ICON.post + "</div><h1>" + esc(c.name) + "</h1>" + tagRow(c) + "</div>";
    if (dm) {
      var face = c.icon ? '<img alt="" src="' + src(c.icon) + '">' : c.kind === "group" ? ICON.group : esc((c.name || "?").charAt(0).toUpperCase());
      return '<div class="start"><div class="big">' + face + "</div><h1>" + esc(c.name) + "</h1><p>This is the beginning of " +
        (c.kind === "group" ? "the " + esc(c.name) + " group" : "your direct message history with " + esc(c.name)) + " in this archive. " + count + ".</p></div>";
    }
    if (c.kind === "thread") return '<div class="start"><div class="big">' + ICON.thread + "</div><h1>" + esc(c.name) + "</h1><p>" +
      (top ? "Thread in #" + esc(top.label) + ". " : "") + "This is the start of the thread in this archive. " + count + ".</p></div>";
    return '<div class="start"><div class="big">' + kindIcon(c.kind) + "</div><h1>Welcome to #" + esc(c.name) + "!</h1><p>This is the start of the #" + esc(c.name) + " channel in this archive. " + count + ".</p></div>";
  }
  function paint() {
    var c = D.channels[cur], gid = guildOf(cur), h = "";
    if (lo > 0) h += '<button class="more" id="older">Load older messages (' + lo.toLocaleString() + " more)</button>";
    else h += startBlock(c);
    var day = "", prev = null;
    for (var i = lo; i < hi; i++) {
      var m = c.msgs[i], dd = dayOf(m[0]);
      if (dd !== day) { day = dd; prev = null; h += '<div class="day">' + esc(dd) + "</div>"; }
      h += one(m, prev, cur, gid);
      prev = m;
    }
    if (!c.msgs.length) h += '<div class="empty">No messages in this channel.</div>';
    if (hi < c.msgs.length) h += '<button class="more" id="newer">Load newer messages (' + (c.msgs.length - hi).toLocaleString() + " more)</button>";
    $("log").innerHTML = h;
    $("present").hidden = hi >= c.msgs.length;
  }
  function older() {
    if (lo <= 0) return;
    var a = anchor();
    lo = Math.max(0, lo - PAGE);
    if (hi - lo > MAXW) hi = lo + MAXW;
    paint();
    restore(a);
  }
  function newer() {
    var n = D.channels[cur].msgs.length;
    if (hi >= n) return;
    var a = anchor();
    hi = Math.min(n, hi + PAGE);
    if (hi - lo > MAXW) lo = hi - MAXW;
    paint();
    restore(a);
  }
  function openChannel(ci, at, end) {
    var c = D.channels[ci];
    if (!c) return;
    cur = ci;
    view = null;
    lastIn[serverOf[ci]] = ci;
    var n = c.msgs.length;
    if (at != null) { lo = Math.max(0, at - 100); hi = Math.min(n, at + 100); }
    else if (isPost(c) && !end) { lo = 0; hi = Math.min(n, PAGE); }
    else { hi = n; lo = Math.max(0, n - PAGE); }
    if (curServer !== serverOf[ci]) setServer(serverOf[ci]); else sidebar();
    var top = topOf[ci], dm = c.kind === "dm" || c.kind === "group";
    header(top ? kindIcon(top.kind) : dm ? ICON[c.kind] : kindIcon(c.kind), c.name, top ? {name: top.label, index: top.index, key: top.key} : null,
      c.topic || "", n.toLocaleString() + " archived message" + (n === 1 ? "" : "s"));
    $("lock").hidden = false;
    $("locktext").textContent = "This is an archive. You can't send messages " + (dm ? "to " + c.name : c.kind === "thread" ? 'in "' + c.name + '"' : "in #" + c.name) + " from here.";
    busy = true;
    paint();
    var log = $("log");
    if (at != null) {
      var el = log.querySelector('.msg[data-id="' + c.msgs[at][3] + '"]');
      if (el) {
        log.scrollTop += el.getBoundingClientRect().top - log.getBoundingClientRect().top - log.clientHeight / 3;
        el.classList.remove("flash");
        void el.offsetWidth;
        el.classList.add("flash");
      }
    } else log.scrollTop = isPost(c) && !end ? 0 : log.scrollHeight;
    setTimeout(function () { busy = false; }, 60);
  }
  function jump(mid) {
    var at = byId[mid];
    if (at) openChannel(at[0], at[1]);
  }

  function scopeList() {
    var s = serverByKey[curServer];
    if (searchAll || !s) return D.channels.map(function (_, i) { return i; });
    if (s.home) return cur >= 0 ? [cur] : [];
    var out = [];
    s.groups.forEach(function (g) { g.items.forEach(function (it) { if (it[0] >= 0) out.push(it[0]); }); });
    return out;
  }
  var authorCache = {};
  function scopeAuthors() {
    var list = scopeList(), key = list.join(",");
    if (authorCache.key === key) return authorCache.list;
    var seen = {};
    list.forEach(function (ci) { D.channels[ci].msgs.forEach(function (m) { seen[m[1]] = (seen[m[1]] || 0) + 1; }); });
    var names = Object.keys(seen).sort(function (a, b) { return seen[b] - seen[a]; });
    authorCache = {key: key, list: names};
    return names;
  }
  function quote(v) { return /\s/.test(v) ? '"' + v + '"' : v; }
  function dayRange(v) {
    v = String(v || "").toLowerCase();
    var now = new Date(), m;
    if (v === "today") return [new Date(now.getFullYear(), now.getMonth(), now.getDate()).getTime(), new Date(now.getFullYear(), now.getMonth(), now.getDate() + 1).getTime()];
    if (v === "yesterday") return [new Date(now.getFullYear(), now.getMonth(), now.getDate() - 1).getTime(), new Date(now.getFullYear(), now.getMonth(), now.getDate()).getTime()];
    if ((m = /^(\d{4})-(\d{1,2})-(\d{1,2})$/.exec(v))) return [new Date(+m[1], +m[2] - 1, +m[3]).getTime(), new Date(+m[1], +m[2] - 1, +m[3] + 1).getTime()];
    if ((m = /^(\d{4})-(\d{1,2})$/.exec(v))) return [new Date(+m[1], +m[2] - 1, 1).getTime(), new Date(+m[1], +m[2], 1).getTime()];
    if ((m = /^(\d{4})$/.exec(v))) return [new Date(+m[1], 0, 1).getTime(), new Date(+m[1] + 1, 0, 1).getTime()];
    return null;
  }
  function ymd(d) { return d.getFullYear() + "-" + ("0" + (d.getMonth() + 1)).slice(-2) + "-" + ("0" + d.getDate()).slice(-2); }
  var pop = [], sel = -1, popFor = "";
  function suggest() {
    var box = $("search"), v = box.value, at = box.selectionStart == null ? v.length : box.selectionStart, left = v.slice(0, at);
    var m = /(?:^|\s)(from|mentions|has|before|after|during|in):("[^"]*|[^\s"]*)$/i.exec(left), h = "", items = [];
    if (m) {
      var key = m[1].toLowerCase(), raw = m[2], part = raw.replace(/^"/, "").toLowerCase(), start = at - raw.length;
      var type = KEYS.filter(function (k) { return k[0] === key; })[0][1];
      var put = function (value) { return function () { setValue(v.slice(0, start) + quote(value) + " " + v.slice(at).replace(/^\S*/, "").replace(/^\s+/, ""), start + quote(value).length + 1); }; };
      if (type === "user") {
        h += '<div class="ph">' + (key === "from" ? "From user" : "Mentions user") + "</div>";
        var gid = searchAll ? "" : (D.members[curServer] || D.roles[curServer] ? curServer : "");
        scopeAuthors().filter(function (n) {
          var p = person(n, gid);
          return !part || n.toLowerCase().indexOf(part) >= 0 || String(p.shown).toLowerCase().indexOf(part) >= 0;
        }).slice(0, 10).forEach(function (n) {
          var p = person(n, gid);
          items.push({html: face(p, gid, "mini", false) + "<b" + tint(p) + ">" + esc(p.shown) + '</b><span class="m">' + esc(n) + "</span>", go: put(n)});
        });
      } else if (type === "has") {
        h += '<div class="ph">Message contains</div>';
        HAS.filter(function (w) { return w.indexOf(part) === 0; }).forEach(function (w) { items.push({html: "<b>" + w + "</b>", go: put(w)}); });
      } else if (type === "chan") {
        h += '<div class="ph">In channel</div>';
        scopeList().filter(function (ci) { return !part || label(ci).toLowerCase().indexOf(part) >= 0; }).slice(0, 12).forEach(function (ci) {
          var s = serverByKey[serverOf[ci]];
          items.push({html: kindIcon(D.channels[ci].kind) + "<b>" + esc(label(ci)) + "</b>" + (searchAll && s ? '<span class="m">' + esc(s.name) + "</span>" : ""), go: put(label(ci))});
        });
      } else {
        h += '<div class="ph">Date</div>';
        var now = new Date(), picks = ["today", "yesterday", ymd(now)];
        for (var k = 0; k < 4; k++) { var d = new Date(now.getFullYear(), now.getMonth() - k, 1); picks.push(d.getFullYear() + "-" + ("0" + (d.getMonth() + 1)).slice(-2)); }
        if (part && dayRange(part) && picks.indexOf(part) < 0) picks.unshift(part);
        picks.filter(function (p) { return !part || p.indexOf(part) === 0; }).forEach(function (p) { items.push({html: "<b>" + esc(p) + "</b>", go: put(p)}); });
        h += '<div class="hint">Type a date like 2026-11-10, a month like 2026-11, or a year.</div>';
      }
      sel = items.length ? 0 : -1;
    } else {
      var w = (/(?:^|\s)([^\s:]*)$/.exec(left) || ["", ""])[1].toLowerCase();
      var keys = KEYS.filter(function (k) { return !w || (k[0].indexOf(w) === 0 && k[0] !== w); });
      if (!keys.length) { hidePop(); return; }
      h += '<div class="ph">Search options</div>';
      keys.forEach(function (k) {
        items.push({html: "<b>" + k[0] + ":</b>" + '<span class="m">' + k[2] + "</span>", go: function () {
          var startAt = at - w.length;
          setValue(v.slice(0, startAt) + k[0] + ":" + v.slice(at), startAt + k[0].length + 1);
          suggest();
          return true;
        }});
      });
      sel = -1;
    }
    pop = items;
    h += items.map(function (it, i) { return '<div class="opt' + (i === sel ? " on" : "") + '" data-o="' + i + '">' + it.html + "</div>"; }).join("");
    if (!items.length) h += '<div class="hint">No matches.</div>';
    $("pop").innerHTML = h;
    $("pop").hidden = false;
  }
  function hidePop() { $("pop").hidden = true; pop = []; sel = -1; }
  function setValue(v, caret) { var box = $("search"); box.value = v; box.focus(); box.setSelectionRange(caret, caret); }
  function choose(i) {
    var it = pop[i];
    if (!it) return;
    if (!it.go()) { hidePop(); }
  }
  function parse(v) {
    var q = {words: [], from: [], mentions: [], has: [], in: [], before: [], after: [], during: [], any: false};
    var rest = String(v || "").replace(/(^|\s)(from|mentions|has|before|after|during|in):(?:"([^"]*)"?|(\S*))/gi, function (_, s, key, quoted, bare) {
      var value = (quoted != null ? quoted : bare || "").trim();
      if (value) { q[key.toLowerCase()].push(value.toLowerCase()); q.any = true; }
      return " ";
    });
    q.words = rest.toLowerCase().split(/\s+/).filter(Boolean);
    if (q.words.length) q.any = true;
    return q;
  }
  var searchAll = false, found = null;
  function stampOf(c, i) {
    if (!c.t) c.t = new Float64Array(c.msgs.length);
    if (!c.t[i]) { var d = when(c.msgs[i][0]); c.t[i] = d ? d.getTime() : 1; }
    return c.t[i];
  }
  function hasKind(m, w) {
    var files = m[6] || [], embeds = m[7] || [];
    if (w === "link") return /https?:\/\//.test(m[2] || "");
    if (w === "embed") return embeds.length > 0;
    if (w === "file") return files.length > 0;
    if (w === "sticker") return !!m[10];
    if (w === "image") return files.some(function (a) { return isImage(a[2], a[0]); }) || embeds.some(function (e) { return e.type === "image" || (e.image && pick(e.image)); });
    if (w === "video") return files.some(function (a) { return isVideo(a[2], a[0]); }) || embeds.some(function (e) { return e.type === "gifv" || e.type === "video"; });
    if (w === "sound") return files.some(function (a) { return isAudio(a[2], a[0]); });
    return false;
  }
  function runSearch(order) {
    var q = parse($("search").value);
    if (!q.any) { closeResults(); return; }
    var list = scopeList();
    if (q.in.length) list = list.filter(function (ci) { return q.in.indexOf(label(ci).toLowerCase()) >= 0; });
    var ranges = {};
    ["before", "after", "during"].forEach(function (k) { ranges[k] = q[k].map(dayRange).filter(Boolean); });
    var mentionIds = q.mentions.map(function (n) {
      var hit = Object.keys(D.authors).filter(function (a) { return a.toLowerCase() === n || String(D.authors[a][0]).toLowerCase() === n; })[0];
      return hit ? D.authors[hit][3] : "";
    });
    var hits = [];
    list.forEach(function (ci) {
      var c = D.channels[ci], gid = guildOf(ci);
      for (var i = 0; i < c.msgs.length; i++) {
        var m = c.msgs[i];
        if (q.from.length) {
          var name = m[1].toLowerCase(), p = person(m[1], gid);
          if (q.from.indexOf(name) < 0 && q.from.indexOf(String(p.shown).toLowerCase()) < 0 && q.from.indexOf(String((D.authors[m[1]] || [])[0] || "").toLowerCase()) < 0) continue;
        }
        if (q.mentions.length && !mentionIds.some(function (id) { return id && (m[2] || "").indexOf("<@" + id + ">") >= 0 || id && (m[2] || "").indexOf("<@!" + id + ">") >= 0; })) continue;
        if (q.has.length && !q.has.every(function (w) { return hasKind(m, w); })) continue;
        if (ranges.before.length || ranges.after.length || ranges.during.length) {
          var t = stampOf(c, i);
          if (ranges.before.some(function (r) { return t >= r[0]; })) continue;
          if (ranges.after.some(function (r) { return t < r[1]; })) continue;
          if (ranges.during.length && !ranges.during.some(function (r) { return t >= r[0] && t < r[1]; })) continue;
        }
        if (q.words.length) {
          var hay = String(m[2] || "").toLowerCase();
          if (m[6]) hay += " " + m[6].map(function (a) { return a[0]; }).join(" ").toLowerCase();
          if (m[7]) hay += " " + m[7].map(function (e) { return (e.title || "") + " " + (e.description || ""); }).join(" ").toLowerCase();
          if (!q.words.every(function (w) { return hay.indexOf(w) >= 0; })) continue;
        }
        hits.push([ci, i]);
      }
    });
    order = order || "new";
    hits.sort(function (a, b) {
      var x = stampOf(D.channels[a[0]], a[1]), y = stampOf(D.channels[b[0]], b[1]);
      return order === "new" ? y - x : x - y;
    });
    found = {list: hits, words: q.words, order: order, page: 0};
    showResults();
  }
  function marks(root, words) {
    if (!words.length) return;
    var re = new RegExp("(" + words.map(function (w) { return w.replace(/[.*+?^${}()|[\]\\]/g, "\\$&"); }).join("|") + ")", "gi");
    root.querySelectorAll(".body").forEach(function (body) {
      var walk = document.createTreeWalker(body, NodeFilter.SHOW_TEXT), nodes = [];
      while (walk.nextNode()) nodes.push(walk.currentNode);
      nodes.forEach(function (n) {
        if (!re.test(n.nodeValue)) return;
        re.lastIndex = 0;
        var span = document.createElement("span");
        span.innerHTML = esc(n.nodeValue).replace(re, "<mark>$1</mark>");
        n.parentNode.replaceChild(span, n);
      });
    });
  }
  function showResults() {
    var R = found, total = R.list.length, pages = Math.max(1, Math.ceil(total / PER));
    R.page = Math.min(R.page, pages - 1);
    var s = serverByKey[curServer];
    var h = '<div class="rhead"><b>' + total.toLocaleString() + (total === 1 ? " Result" : " Results") + '</b><div class="tabs"><button data-sort="new"' + (R.order === "new" ? ' class="on"' : "") + '>Newest</button><button data-sort="old"' + (R.order === "old" ? ' class="on"' : "") + '>Oldest</button></div><button class="rx" aria-label="Close search">' + ICON.close + "</button></div>";
    h += '<div class="rbar">Searching <button class="scope' + (searchAll ? "" : " on") + '" data-all="0">' + esc(s && !s.home ? s.name : "this conversation") + '</button><button class="scope' + (searchAll ? " on" : "") + '" data-all="1">Everything</button></div><div class="rlist">';
    var last = -1;
    R.list.slice(R.page * PER, R.page * PER + PER).forEach(function (hit) {
      var ci = hit[0], c = D.channels[ci];
      if (ci !== last) {
        var sv = serverByKey[serverOf[ci]];
        h += '<div class="rch">' + kindIcon(c.kind) + esc(c.name) + (searchAll && sv ? '<span class="m">' + esc(sv.name) + "</span>" : "") + "</div>";
        last = ci;
      }
      h += '<div class="res" data-c="' + ci + '" data-m="' + hit[1] + '"><button class="jump">Jump</button>' + one(c.msgs[hit[1]], null, ci, guildOf(ci), true) + "</div>";
    });
    if (!total) h += '<div class="empty">No results. Try other words or fewer filters.</div>';
    h += "</div>";
    if (pages > 1) h += '<div class="pager"><button data-p="' + (R.page - 1) + '"' + (R.page ? "" : " disabled") + ">Back</button><span>Page " + (R.page + 1) + " of " + pages.toLocaleString() + '</span><button data-p="' + (R.page + 1) + '"' + (R.page < pages - 1 ? "" : " disabled") + ">Next</button></div>";
    var box = $("results");
    box.innerHTML = h;
    box.hidden = false;
    marks(box, R.words);
    box.querySelector(".rlist").scrollTop = 0;
    $("search").classList.add("full");
  }
  function closeResults() { $("results").hidden = true; found = null; $("search").classList.remove("full"); }

  var card = $("card");
  function showCard(name, gid, el) {
    var p = person(name, gid), s = gid ? serverByKey[gid] : null, roles = (gid && D.roles[gid]) || {};
    var made = created(p.id), joined = p.member && p.member[3] ? when(p.member[3]) : null;
    var banner = p.banner ? ' style="background-image:url(&quot;' + src(p.banner) + '&quot;)"' : ' style="background:' + (p.accent || p.color || "var(--accent)") + '"';
    var h = '<div class="banner' + (p.banner ? "" : " small") + '"' + banner + "></div>";
    var top = (p.banner ? 105 : 60) - 46;
    h += p.avatar ? '<img class="cava" style="top:' + top + 'px" alt="" data-i="' + esc((p.shown || "?").charAt(0).toUpperCase()) + '" src="' + src(p.avatar) + '"' + (p.global && p.global !== p.avatar ? ' data-alt="' + src(p.global) + '"' : "") + ">" : '<div class="cava" style="top:' + top + 'px">' + esc((p.shown || "?").charAt(0).toUpperCase()) + "</div>";
    h += '<div class="cbody"><div class="cname"><span' + tint(p) + ">" + esc(p.shown) + "</span>" + roleIcon(p) + '</div><div class="cuser">' + esc(name) + (p.bot ? '<span class="bot">APP</span>' : "") + "</div>";
    var box = "";
    if (made || joined) {
      box += "<h4>Member Since</h4><div class=\"since\">";
      if (made) box += '<span title="Joined Discord">' + ICON.cake + "</span><span>" + esc(shortDate(made)) + "</span>";
      if (joined) box += (made ? '<i class="dot"></i>' : "") + (s && s.icon ? '<img alt="" title="Joined ' + esc(s.name) + '" src="' + src(s.icon) + '">' : '<span class="gi" title="Joined ' + esc(s ? s.name : "the server") + '">' + letters(s ? s.name : "S") + "</span>") + "<span>" + esc(shortDate(joined)) + "</span>";
      box += "</div>";
    }
    if (p.roles.length) {
      box += "<h4>Roles</h4><div class=\"roles\">" + p.roles.map(function (r) {
        var row = roles[r], c = color(row[1]), ic = row[3] && /^https?:/i.test(row[3]) ? '<img alt="" src="' + src(row[3]) + '">' : "";
        return '<span class="role"><i' + (c ? ' style="background:' + c + '"' : "") + "></i>" + ic + esc(row[0]) + "</span>";
      }).join("") + "</div>";
    }
    if (box) h += '<div class="cbox">' + box + "</div>";
    var notes = [];
    if (p.count) notes.push(Number(p.count).toLocaleString() + " archived messages");
    if (gid && !p.member && (D.members[gid] || D.roles[gid])) notes.push("Their server profile wasn't available when this page was made.");
    if (notes.length) h += '<div class="cnote">' + esc(notes.join(" · ")) + "</div>";
    card.innerHTML = h + "</div>";
    card.hidden = false;
    var r = el.getBoundingClientRect(), w = card.offsetWidth, ht = card.offsetHeight;
    var left = r.right + 12;
    if (left + w > innerWidth - 8) left = r.left - w - 12;
    if (left < 8) left = Math.max(8, Math.min(innerWidth - w - 8, r.left));
    var topAt = Math.max(8, Math.min(innerHeight - ht - 8, r.top - 20));
    card.style.left = left + "px";
    card.style.top = topAt + "px";
  }
  function hideCard() { card.hidden = true; card.innerHTML = ""; }

  var viewer = $("viewer"), gallery = [], gi = 0;
  function openViewer(el) {
    var holder = el.closest(".msg") || el.parentNode;
    var nodes = Array.prototype.slice.call(holder.querySelectorAll(".pic")).filter(function (n) { return !n.classList.contains("blur"); });
    gallery = nodes.map(function (n) { return {src: n.getAttribute("src"), video: n.tagName === "VIDEO", poster: n.getAttribute("poster") || "", name: n.getAttribute("data-name") || ""}; });
    gi = Math.max(0, nodes.indexOf(el));
    showViewer();
  }
  function showViewer() {
    var g = gallery[gi];
    if (!g) return;
    var media = g.video ? '<video autoplay loop muted playsinline poster="' + esc(g.poster) + '" src="' + esc(g.src) + '"></video>' : '<img alt="" src="' + esc(g.src) + '">';
    var h = '<button class="vx" aria-label="Close">' + ICON.close + "</button>";
    if (gallery.length > 1) h += '<button class="vn vp" aria-label="Previous">' + ICON.left + '</button><button class="vn vq" aria-label="Next">' + ICON.right + "</button>";
    h += '<div class="vm">' + media + '</div><div class="vbar">' + (g.name ? "<span>" + esc(g.name) + "</span>" : "") + (gallery.length > 1 ? "<span>" + (gi + 1) + " of " + gallery.length + "</span>" : "") + '<a href="' + esc(g.src) + '" target="_blank" rel="noopener noreferrer">Open in browser</a></div>';
    viewer.innerHTML = h;
    viewer.hidden = false;
  }
  function step(n) { if (gallery.length > 1) { gi = (gi + n + gallery.length) % gallery.length; showViewer(); } }
  function hideViewer() { viewer.hidden = true; viewer.innerHTML = ""; }

  document.addEventListener("click", function (e) {
    var t = e.target;
    if (!viewer.hidden) {
      if (t.closest(".vx")) hideViewer();
      else if (t.closest(".vp")) step(-1);
      else if (t.closest(".vq")) step(1);
      else if (!t.closest(".vm img, .vm video, .vbar a")) hideViewer();
      return;
    }
    var u = t.closest(".u");
    if (u && !t.closest("#card")) { e.preventDefault(); showCard(u.getAttribute("data-u"), u.getAttribute("data-g") || "", u); return; }
    if (!card.hidden && !t.closest("#card")) hideCard();
    if (!t.closest("#sbox")) hidePop();
    var blur = t.closest(".blur");
    if (blur) { blur.classList.remove("blur"); return; }
    var spoiler = t.closest(".spoiler");
    if (spoiler && !spoiler.classList.contains("shown")) {
      Array.prototype.forEach.call(document.querySelectorAll('.spoiler[data-sp="' + spoiler.getAttribute("data-sp") + '"]'), function (n) { n.classList.add("shown"); });
      return;
    }
    var toggle = t.closest(".tg");
    if (toggle) { toggle.closest(".cfile").classList.toggle("open"); return; }
    var pic = t.closest(".pic");
    if (pic && !t.closest(".res")) { openViewer(pic); return; }
    var chm = t.closest(".mention.ch");
    if (chm) { openChannel(+chm.getAttribute("data-c")); return; }
    var srv = t.closest(".srv");
    if (srv) {
      var key = srv.getAttribute("data-s");
      var target = lastIn[key] != null ? lastIn[key] : firstOf[key];
      if (target != null) openChannel(target); else setServer(key);
      return;
    }
    var cat = t.closest(".cat");
    if (cat) {
      var k = cat.getAttribute("data-k");
      if (shut[k]) delete shut[k]; else shut[k] = 1;
      try { localStorage.setItem("archivist-shut", JSON.stringify(shut)); } catch (err) {}
      sidebar();
      return;
    }
    var ch = t.closest(".chan[data-i], .post[data-i]");
    if (ch) { openChannel(+ch.getAttribute("data-i")); return; }
    var all = t.closest(".chan[data-f]");
    if (all) { openList(all.getAttribute("data-f")); return; }
    var crumb = t.closest("#crumb");
    if (crumb) {
      if (crumb.getAttribute("data-i")) openChannel(+crumb.getAttribute("data-i")); else openList(crumb.getAttribute("data-f"));
      return;
    }
    var opt = t.closest(".opt");
    if (opt) { choose(+opt.getAttribute("data-o")); return; }
    if (t.closest("#sicon")) { if ($("search").value) { $("search").value = ""; closeResults(); } $("search").focus(); return; }
    if (t.closest(".rx")) { closeResults(); return; }
    var sort = t.closest("[data-sort]");
    if (sort) { runSearch(sort.getAttribute("data-sort")); return; }
    var scope = t.closest("[data-all]");
    if (scope) { searchAll = scope.getAttribute("data-all") === "1"; authorCache = {}; runSearch(found ? found.order : "new"); return; }
    var pg = t.closest("[data-p]");
    if (pg && found) { found.page = +pg.getAttribute("data-p"); showResults(); return; }
    var res = t.closest(".res");
    if (res) { openChannel(+res.getAttribute("data-c"), +res.getAttribute("data-m")); return; }
    var rep = t.closest(".reply[data-j]");
    if (rep) { jump(rep.getAttribute("data-j")); return; }
    if (t.id === "older") { older(); return; }
    if (t.id === "newer") { newer(); return; }
    if (t.id === "jumpnow") { openChannel(cur, null, true); return; }
  });
  document.addEventListener("error", function (e) {
    var t = e.target;
    if (!t || (t.tagName !== "IMG" && t.tagName !== "VIDEO")) return;
    var alt = t.getAttribute("data-alt");
    if (alt) { t.removeAttribute("data-alt"); t.setAttribute("src", alt); return; }
    if (t.classList.contains("emoji")) { t.replaceWith(document.createTextNode(t.getAttribute("alt") || "")); return; }
    if (t.classList.contains("sticker")) { var holder = document.createElement("div"); holder.innerHTML = stickerCard(t.getAttribute("alt") || "Sticker"); t.replaceWith(holder.firstChild); return; }
    if (t.closest("#rail")) { var srvNode = t.closest(".srv"); srvNode.classList.remove("pic"); srvNode.innerHTML = t.getAttribute("data-name") || "?"; return; }
    if (t.classList.contains("ava") || t.classList.contains("mini") || t.classList.contains("cava") || t.classList.contains("dmava")) {
      var d = document.createElement("div");
      d.className = t.className;
      if (t.hasAttribute("data-u")) { d.setAttribute("data-u", t.getAttribute("data-u")); d.setAttribute("data-g", t.getAttribute("data-g") || ""); }
      if (t.getAttribute("style")) d.setAttribute("style", t.getAttribute("style"));
      d.textContent = t.getAttribute("data-i") || "?";
      t.replaceWith(d);
      return;
    }
    if (t.closest("#viewer") || t.closest("#card") || t.closest(".react") || t.closest(".opt")) { t.style.visibility = "hidden"; return; }
    if (t.classList.contains("thumb") || t.closest(".tag") || t.closest("#bar")) { t.remove(); return; }
    if (t.closest(".big")) { t.replaceWith(document.createTextNode((D.channels[cur] ? D.channels[cur].name : "?").charAt(0).toUpperCase())); return; }
    var box = document.createElement("div");
    box.className = "lost";
    box.title = "This file wasn't downloaded, and Discord's link to it has expired.";
    box.innerHTML = ICON.lost + "<b>" + esc(t.getAttribute("alt") || t.getAttribute("title") || "File") + "</b><span>Not saved in this archive</span>";
    t.replaceWith(box);
  }, true);
  $("log").addEventListener("scroll", function () {
    if (busy || cur < 0) return;
    var log = this, n = D.channels[cur].msgs.length;
    if (log.scrollTop < 300 && lo > 0) { busy = true; older(); setTimeout(function () { busy = false; }, 80); }
    else if (log.scrollHeight - log.scrollTop - log.clientHeight < 300 && hi < n) { busy = true; newer(); setTimeout(function () { busy = false; }, 80); }
  });
  var tip = $("tip");
  $("rail").addEventListener("mouseover", function (e) {
    var s = e.target.closest(".srv");
    if (!s) { tip.hidden = true; return; }
    var r = s.getBoundingClientRect();
    tip.textContent = s.getAttribute("data-tip") || "";
    tip.hidden = false;
    tip.style.left = r.right + 12 + "px";
    tip.style.top = r.top + r.height / 2 - tip.offsetHeight / 2 + "px";
  });
  $("rail").addEventListener("mouseleave", function () { tip.hidden = true; });
  var box = $("search");
  box.addEventListener("focus", suggest);
  box.addEventListener("click", suggest);
  box.addEventListener("input", suggest);
  box.addEventListener("keydown", function (e) {
    var open = !$("pop").hidden && pop.length;
    if (e.key === "ArrowDown" && open) { e.preventDefault(); sel = (sel + 1) % pop.length; mark(); }
    else if (e.key === "ArrowUp" && open) { e.preventDefault(); sel = (sel - 1 + pop.length) % pop.length; mark(); }
    else if ((e.key === "Tab" && open) || (e.key === "Enter" && open && sel >= 0)) { e.preventDefault(); choose(sel >= 0 ? sel : 0); }
    else if (e.key === "Enter") { e.preventDefault(); hidePop(); runSearch(found ? found.order : "new"); }
    else if (e.key === "Escape") {
      e.preventDefault();
      if (!$("pop").hidden) hidePop();
      else if (box.value) { box.value = ""; closeResults(); }
      else box.blur();
    }
  });
  function mark() {
    Array.prototype.forEach.call(document.querySelectorAll("#pop .opt"), function (n, i) { n.classList.toggle("on", i === sel); if (i === sel) n.scrollIntoView({block: "nearest"}); });
  }
  document.addEventListener("keydown", function (e) {
    if ((e.ctrlKey || e.metaKey) && !e.shiftKey && !e.altKey && (e.key === "f" || e.key === "F")) {
      e.preventDefault();
      hideViewer();
      box.focus();
      box.select();
      return;
    }
    if (!viewer.hidden) {
      if (e.key === "Escape") hideViewer();
      else if (e.key === "ArrowLeft") step(-1);
      else if (e.key === "ArrowRight") step(1);
      return;
    }
    if (e.key === "Escape" && !card.hidden) hideCard();
  });
  window.addEventListener("resize", function () { tip.hidden = true; });
  $("sicon").innerHTML = ICON.find;
  $("name").textContent = D.title;
  var made = String(D.made || "").split(", saved ");
  $("made").textContent = made[0];
  $("made2").textContent = made[1] ? "Saved " + made[1] : "";
  $("footico").innerHTML = ICON.box;
  $("lockico").innerHTML = ICON.lock;
  $("guild").insertAdjacentHTML("beforeend", ICON.chev);
  document.title = D.title;
  if (D.channels.length) {
    var biggest = 0;
    D.channels.forEach(function (c, i) { if (c.msgs.length > D.channels[biggest].msgs.length) biggest = i; });
    openChannel(biggest);
  } else {
    rail();
    $("lock").hidden = true;
    $("bartitle").textContent = D.title;
    $("log").innerHTML = '<div class="empty">This archive has no messages yet.</div>';
  }
})();
</script>
</body>
</html>
"""

    PANEL_HOST = ("document.querySelector('div[data-radix-scroll-area-viewport]')||"
                  "document.querySelector('div.w-full.overflow-auto._scrollbar_1gzhj_1')||document.body")
    PANEL_STYLE = ("position:fixed;inset:0;z-index:9990;display:grid;place-items:center;"
                   "background:hsl(var(--heroui-background) / 0.6);")
    panels = collections.OrderedDict()
    panel_seq = [0]

    def archivist_panel_result(value=None):
        if isinstance(value, list) and len(value) == 2:
            relay = panels.get(str(value[0]))
            if relay is not None:
                relay(value[1])
        return None

    def archivist_form_change(value=None):
        source_route(value)
        return None

    def form_view(parent, form):
        key = "archivist_" + form
        on = {"change": archivist_form_change, "result": archivist_panel_result} if form == "source" else None
        nk_view(parent, key, html='<div class="archivist-source" data-form="%s"></div>' % form,
                js="window.ArchivistSource && ArchivistSource.scan()", mode="plain", on=on)
        if form == "source":
            source_ref["hook"] = key

    FORMS = ("source", "contents", "rate", "run")
    SYNCED = ("items", "selected_items", "visible", "label", "value", "checked", "disabled",
              "busy", "tip")
    SOURCE_FIELDS = []
    source_ref = {"hook": None, "timer": None, "dirty": set(FORMS), "shown": 0.0}

    def field_state(f):
        return {"key": f.key, "kind": f.kind, "label": f.label, "visible": bool(f.visible),
                "items": list(f.items or []), "selected": (list(f.selected_items or []) or [None])[0],
                "value": f.value if f.kind == "progress" else str(f.value or ""),
                "placeholder": f.placeholder, "tip": f.tip, "checked": bool(f.checked),
                "disabled": bool(f.disabled), "wide": bool(f.wide), "busy": bool(f.busy)}

    def source_state(forms):
        return {"gen": GENERATION, "hook": source_ref["hook"],
                "forms": dict((name, [field_state(f) for f in SOURCE_FIELDS if f.form == name])
                              for name in forms)}

    def push_source():
        source_ref["timer"] = None
        if stale() or not source_ref["hook"]:
            return
        forms = sorted(source_ref["dirty"])
        source_ref["dirty"] = set()
        if not forms:
            return
        try:
            evaluate_js("(function(){var state = " + json.dumps(source_state(forms)) + ";\n"
                        + SOURCE_JS + "\n})();")
        except Exception:
            dlog("source form failed\n%s" % traceback.format_exc())

    def sync_source(form):
        source_ref["dirty"].add(form)
        if source_ref["timer"] is not None:
            return
        timer = threading.Timer(0.03, push_source)
        timer.daemon = True
        source_ref["timer"] = timer
        timer.start()

    def style_tab():
        source_ref["dirty"].update(FORMS)
        push_source()

    class Field:
        def __init__(self, key, kind, label, form="source", **extra):
            values = {"key": key, "kind": kind, "label": label, "form": form, "visible": True,
                      "items": [], "selected_items": [], "value": None if kind == "select" else "",
                      "placeholder": "", "tip": "", "checked": False, "disabled": False,
                      "wide": False, "busy": False}
            values.update(extra)
            for name, value in values.items():
                object.__setattr__(self, name, value)
            SOURCE_FIELDS.append(self)

        def __setattr__(self, name, value):
            object.__setattr__(self, name, value)
            if name in SYNCED:
                sync_source(self.form)

    @socketio.on("connect")
    def archivist_layout():
        register_route()
        style_tab()

    def archivist_revive(*_):
        if stale():
            return None
        nk_boot()
        register_route()
        style_tab()
        dlog("page reload detected, Archivist controls restored")
        return True

    REVIVE_CHECK = (
        "(function(){if((window.NK&&window.ArchivistSource)||window.__archivistRevive)return;"
        "var api=window.pywebview&&window.pywebview.api;if(!api||!api.customCallback)return;window.__archivistRevive=1;"
        "Promise.resolve(api.customCallback('archivist_revive')).catch(function(){}).then(function(){"
        "setTimeout(function(){window.__archivistRevive=0},3000)})})()")

    def own_stems():
        stems = set()
        for path in Path(getScriptsPath()).glob("*.py"):
            try:
                with open(path, encoding="utf-8", errors="ignore") as handle:
                    head = handle.read(2000)
            except OSError:
                continue
            if 'name="Archivist"' in head and "def archivist_script(" in head:
                stems.add(path.stem)
        return stems

    def revive_watch():
        enabled = Path(getScriptsPath()).parent / "misc" / "scripts.json"
        stems, checked = set(), 0
        while True:
            time.sleep(3)
            if stale():
                return
            try:
                if time.time() - checked > 60:
                    stems, checked = own_stems() or stems, time.time()
                if stems and not stems & set(json.loads(enabled.read_text(encoding="utf-8")).get("enabled", [])):
                    return
            except Exception:
                pass
            try:
                evaluate_js(REVIVE_CHECK)
            except Exception:
                pass

    tab = Tab(name="Archivist", title="Archivist", icon="cloud", gap=GAP_SECTION)
    root = tab.create_container(type="rows", gap=GAP_SECTION, height="auto")

    upper = root.create_container(type="columns", gap=GAP_SECTION, height="auto")

    source_card = upper.create_card(gap=GAP_CARD, height="auto")
    source_head = source_card.create_group(type="columns", gap=GAP_CARD, vertical_align="center",
                                           full_width=True)
    source_name = source_head.create_group(type="columns", gap=GAP_CARD, vertical_align="center",
                                           full_width=True)
    text(source_name, "Source", TITLE)
    source_tools = source_head.create_group(type="columns", gap=GAP_CARD, vertical_align="center")
    guide_button = source_tools.create_ui_element(
        UI.Button, label="How to use", variant="bordered", size="sm")
    settings_button = source_tools.create_ui_element(
        UI.Button, label="Settings", variant="bordered", size="sm")
    mode_select = Field(
        "mode", "select", "Archive",
        items=[{"id": "server", "title": "A whole server"},
               {"id": "channel", "title": "One channel"},
               {"id": "dm", "title": "A direct or group message"}],
        selected_items=[cfg.get("mode", "server")])
    guild_select = Field("guild", "select", "Server",
                         items=[{"id": "none", "title": "Press Reload"}], selected_items=["none"])
    channel_select = Field("channel", "select", "Channel", visible=False,
                           items=[{"id": "none", "title": "Choose a server first"}],
                           selected_items=["none"])
    dm_select = Field("dm", "select", "Conversation", visible=False,
                      items=[{"id": "none", "title": "Press Reload"}], selected_items=["none"])
    people_input = Field(
        "people", "text", "Only from", placeholder="everyone",
        value=str(cfg.get("people", "") or ""),
        tip="Saves only messages from these usernames or user IDs. "
            "Separate several with commas, like rzxu, callum.")
    source_line = Field("summary", "summary", "Summary", value="Nothing selected yet.")
    form_view(source_card, "source")
    reload_button = source_card.create_ui_element(
        UI.Button, label="Reload servers and conversations", variant="bordered")
    picker_button = source_card.create_ui_element(
        UI.Button, label="Choose channels", variant="bordered")

    keep_card = upper.create_card(gap=GAP_CARD, height="auto")
    text(keep_card, "Contents", TITLE)
    content_toggles = {}
    for key, label, _ in CONTENT_KEYS:
        content_toggles[key] = Field("content." + key, "toggle", label, form="contents",
                                     checked=bool(cfg["content"].get(key)),
                                     tip=CONTENT_TIPS.get(key, ""))
    Field("files_head", "heading", "Download the files themselves", form="contents")
    files_toggle = Field("files", "toggle", "Attachments, emojis and stickers", form="contents",
                         wide=True, checked=bool(cfg.get("download_files")))
    avatars_toggle = Field("avatars", "toggle", "Profile pictures", form="contents",
                           wide=True, checked=bool(cfg.get("download_avatars")))
    form_view(keep_card, "contents")
    estimate_button = keep_card.create_ui_element(
        UI.Button, label="Estimate time", variant="bordered", margin="mt-2")

    lower = root.create_container(type="rows", gap=GAP_SECTION, height="auto")
    transfer_card = lower.create_card(gap=GAP_CARD, height="auto")
    text(transfer_card, "Rate and destination", TITLE)
    transfer_columns = transfer_card.create_group(type="columns", gap=4, full_width=True)

    rate_column = transfer_columns.create_group(type="rows", gap=GAP_CARD, full_width=True)
    profile_select = Field(
        "profile", "select", "Preset", form="rate",
        items=[{"id": key, "title": preset_title(key)} for key in PROFILE_ORDER],
        selected_items=[cfg.get("profile", "safe")])
    rps_input = Field("rps", "text", "Requests/sec", form="rate", visible=False,
                      value=str(start_rps()), tip="Up to 8. Discord limits the account, not the script.")
    readers_input = Field("readers", "text", "Readers", form="rate", visible=False,
                          value=str(start_readers()), tip="Requests in flight at once.")
    limit_input = Field("limit", "text", "Stop after", form="rate",
                        value=str(cfg.get("per_channel_limit", 0)), placeholder="0",
                        tip="Messages per channel. 0 saves everything.")
    form_view(rate_column, "rate")
    rate_line = text(rate_column, "Calculating.")

    store_column = transfer_columns.create_group(type="rows", gap=GAP_CARD, full_width=True)
    path_input = store_column.create_ui_element(
        UI.Input, label="Folder", full_width=True,
        value=str(cfg.get("output_dir", "") or ""), placeholder="Default folder",
        show_clear_button=True, description="Empty uses the default folder.")
    path_buttons = store_column.create_group(type="columns", gap=GAP_CARD, full_width=True)
    apply_button = path_buttons.create_ui_element(
        UI.Button, label="Save to this folder", variant="bordered")
    reset_button = path_buttons.create_ui_element(
        UI.Button, label="Use the default", variant="ghost")
    archive_buttons = store_column.create_group(type="columns", gap=GAP_CARD, full_width=True)
    history_button = archive_buttons.create_ui_element(
        UI.Button, label="Archive history", variant="bordered")
    clear_button = archive_buttons.create_ui_element(
        UI.Button, label="Clear this archive", variant="bordered", color="danger")

    run_area = root.create_container(type="rows", gap=GAP_SECTION, height="auto")
    run_card = run_area.create_card(gap=GAP_CARD, height="auto")
    text(run_card, "Run", TITLE)
    confirm_group = run_card.create_group(type="rows", gap=GAP_TIGHT)
    confirm_line = text(confirm_group, "Confirmation required.", ALERT, visible=False)
    confirm_buttons = confirm_group.create_group(type="columns", gap=GAP_CARD)
    confirm_button = confirm_buttons.create_ui_element(
        UI.Button, label="Start at this rate anyway", variant="solid",
        color="danger", visible=False)
    alt_button = confirm_buttons.create_ui_element(
        UI.Button, label="Start over in this folder", variant="bordered", visible=False)
    decline_button = confirm_buttons.create_ui_element(
        UI.Button, label="Go back to Safe", variant="bordered", visible=False)
    live_toggle = run_card.create_ui_element(
        UI.Toggle, label="Live capture: keep saving new messages as they arrive",
        checked=bool(cfg.get("live_capture")))
    run_buttons = run_card.create_group(type="columns", gap=GAP_CARD)
    start_button = run_buttons.create_ui_element(
        UI.Button, label="Start archiving", variant="cta")
    pause_button = run_buttons.create_ui_element(
        UI.Button, label="Pause", variant="bordered", disabled=True)
    stop_button = run_buttons.create_ui_element(
        UI.Button, label="Stop and keep what is saved", variant="bordered",
        color="danger", disabled=True)
    html_button = run_buttons.create_ui_element(
        UI.Button, label="Download HTML", variant="bordered")
    run_progress = Field("progress", "progress", "Progress", form="run", visible=False, value=0.0)
    form_view(run_card, "run")
    status_line = text(run_card, "Ready.", STATUS)
    detail_line = text(run_card, "No archive has run yet.")
    channel_table = run_card.create_ui_element(
        UI.Table, search=True, selectable=False, items_per_page=6,
        columns=[{"type": "tag", "label": "State"},
                 {"type": "text", "label": "Channel"},
                 {"type": "text", "label": "Saved"}],
        rows=[])
    text(run_card, "Archivist %s" % VERSION, FOOT)

    state = {"job": None, "guilds": [], "dms": [], "table_key": "", "finding": None,
             "source_timer": None, "picks": {}, "confirm": "rate",
             "rate_ok": False, "start_over": False,
             "add_ok": False, "known": 0, "clear": (0, 0)}
    STATE_COLORS = {"queued": "gray", "reading": "blue", "done": "green",
                    "already done": "gray", "error": "red", "no access": "red",
                    "gone": "gray",
                    "stopped": "yellow"}

    def selected_id(element, default=None):
        try:
            items = element.selected_items or []
            return items[0] if items else default
        except Exception:
            return default

    def remember(element):
        state["picks"][id(element)] = list(getattr(element, "selected_items", None) or [])

    def set_items(element, items, keep=None):
        ids = [item["id"] for item in items]
        chosen = keep if keep in ids else (ids[0] if ids else None)
        put(element, "items", items)
        put(element, "selected_items", [chosen] if chosen else [])
        remember(element)

    def guild_rank():
        order = []
        settings = getattr(bot, "settings", None)
        try:
            for folder in list(getattr(settings, "guild_folders", None) or []):
                for guild in list(getattr(folder, "guilds", None) or []):
                    order.append(int(getattr(guild, "id", guild) or 0))
        except Exception:
            order = []
        if not order:
            try:
                order = [int(getattr(g, "id", g) or 0)
                         for g in list(getattr(settings, "guild_positions", None) or [])]
            except Exception:
                order = []
        rank = {}
        for index, gid in enumerate(order):
            rank.setdefault(gid, index)
        return rank

    def fill_dms():
        dm_items = [{"id": str(getattr(c, "id", 0)), "title": channel_label(c)}
                    for c in state["dms"]] or [
            {"id": "none", "title": "No conversations open"}]
        set_items(dm_select, dm_items, keep=str(cfg.get("dm_id") or ""))

    def populate_lists():
        guilds = list(getattr(bot, "guilds", None) or [])
        rank = guild_rank()
        if rank:
            guilds.sort(key=lambda g: rank.get(int(getattr(g, "id", 0) or 0), -1))
        state["guilds"] = guilds
        state["dms"] = sorted(private_channels(), key=lambda c: -(
            int(getattr(c, "last_message_id", 0) or 0) or int(getattr(c, "id", 0) or 0)))
        guild_items = [{"id": str(g.id), "title": str(getattr(g, "name", g.id))}
                       for g in state["guilds"]] or [
            {"id": "none", "title": "No servers"}]
        set_items(guild_select, guild_items, keep=str(cfg.get("guild_id") or ""))
        fill_dms()
        populate_channels()

    def current_guild():
        gid = selected_id(guild_select)
        for guild in state["guilds"]:
            if str(getattr(guild, "id", "")) == str(gid):
                return guild
        return None

    def populate_channels():
        guild = current_guild()
        if guild is None:
            set_items(channel_select,
                      [{"id": "none", "title": "Choose a server first"}])
            return
        keep = str(cfg.get("channel_id") or "")
        items = [{"id": str(getattr(c, "id", 0)), "title": picker_title(c)}
                 for c in sorted(guild_channels(guild, threads=False),
                                 key=channel_order)]
        if keep and not any(item["id"] == keep for item in items):
            extra = next((c for c in guild_channels(guild)
                          if str(getattr(c, "id", "")) == keep), None)
            if extra is not None:
                items.append({"id": keep, "title": picker_title(extra)})
        set_items(channel_select, items or [
            {"id": "none", "title": "No readable channels"}], keep=keep)

    def resolve_targets():
        mode = selected_id(mode_select, "server")
        if mode == "server":
            guild = current_guild()
            if guild is None:
                return [], "No server selected."
            channels = guild_channels(guild)
            skipped = set(skipped_for(guild))
            chosen = WholeGuild(c for c in channels
                                if str(getattr(c, "id", "")) not in skipped)
            chosen.guilds = [guild]
            name = getattr(guild, "name", "?")
            listed = str(getattr(guild, "id", "")) in archived_cache
            tops = set(str(getattr(c, "id", "")) for c in guild_channels(guild, threads=False))
            threads = sum(1 for c in channels if str(getattr(c, "id", "")) not in tops)
            if len(chosen) < len(channels):
                line = "%s, %d of %d channels and threads chosen" % (
                    name, len(chosen), len(channels))
            else:
                line = "%s, %s" % (name, count_of(len(channels) - threads, "channel"))
                if threads or listed:
                    line += " and %s" % count_of(threads, "thread" if listed else "open thread")
            if listed:
                return chosen, line
            return chosen, line + ", archived threads are added on start"
        if mode == "channel":
            cid = selected_id(channel_select)
            guild = current_guild()
            if guild is not None:
                for channel in guild_channels(guild):
                    if str(getattr(channel, "id", "")) == str(cid):
                        return [channel], "%s in %s" % (channel_label(channel),
                                                        getattr(guild, "name", "?"))
            return [], "No channel selected."
        cid = selected_id(dm_select)
        for channel in state["dms"]:
            if str(getattr(channel, "id", "")) == str(cid):
                return [channel], channel_label(channel)
        return [], "No conversation selected."

    def read_number(element, fallback, low, high, whole=False):
        try:
            value = float(str(getattr(element, "value", "") or "").strip())
        except Exception:
            value = fallback
        value = max(low, min(high, value))
        return int(value) if whole else value

    def read_rate():
        return read_number(rps_input, PROFILES["safe"]["rps"], 0.5, MAX_RPS)

    def read_readers():
        return read_number(readers_input, 4, 1, 64, whole=True)

    def read_limit():
        return read_number(limit_input, 0, 0, 1000000000, whole=True)

    def build_options():
        profile = selected_id(profile_select, "custom")
        return {
            "rps": read_rate(), "readers": read_readers(),
            "jitter": PROFILES.get(profile, PROFILES["custom"])["jitter"],
            "per_channel_limit": read_limit(),
            "download_files": bool(cfg.get("download_files")),
            "download_avatars": bool(cfg.get("download_avatars")),
            "download_any": bool(cfg.get("download_files")
                                 or cfg.get("download_avatars")),
            "content": dict((key, bool(cfg["content"].get(key))) for key, _, _ in CONTENT_KEYS), "resume": True,
            "raw": bool(cfg.get("raw_output")),
            "local_times": bool(cfg.get("local_times")),
            "live": bool(cfg.get("live_capture")),
            "learned": float(cfg.get("learned_rps") or 0.0),
            "people": sorted(set(part.lower().lstrip("@") for part in split_list(
                getattr(people_input, "value", "")))),
        }

    def store_source():
        cfg["mode"] = selected_id(mode_select, "server")
        for key, element in (("guild_id", guild_select), ("channel_id", channel_select),
                             ("dm_id", dm_select)):
            chosen = selected_id(element)
            if chosen and chosen != "none":
                cfg[key] = chosen
        cfg["people"] = str(getattr(people_input, "value", "") or "").strip()
        save_config()

    def store_rate():
        cfg["profile"] = selected_id(profile_select, "safe")
        cfg["rps"] = read_rate()
        cfg["readers"] = read_readers()
        cfg["per_channel_limit"] = read_limit()
        save_config()

    def expected_speed():
        seen = float(cfg.get("observed_rate") or 0.0)
        return min(read_rate() * PER_REQUEST, seen or FALLBACK_SPEED)

    def update_rate_line(channels=None):
        rate = read_rate()
        if channels is None:
            channels = len(resolve_targets()[0])
        speed = expected_speed()
        line = "%.0f requests a second." % rate
        if channels == 0:
            line += " Pick a source to see what that means."
        elif float(cfg.get("observed_rate") or 0.0) == speed:
            line += " Around %s messages a second, going by your last run." % fmt_int(speed)
        else:
            line += " Around %s messages a second, refined once a run finishes." % fmt_int(speed)
        if cfg.get("download_files") or cfg.get("download_avatars"):
            line += " Saving files runs after the messages and takes longer."
        if rate > SAFE_CEILING_RPS:
            line += " Above what Discord allows."
        put(rate_line, "content", line)
        put(rate_line, "color", ALERT["color"] if rate > SAFE_CEILING_RPS
            else BODY["color"])

    def show_confirm(show, rate=0.0, kind="rate"):
        if show:
            state["confirm"] = kind
            if kind == "people":
                put(confirm_line, "content",
                    "This folder already has an archive made with a different "
                    "Only from list, so they can't be mixed. Start over moves the "
                    "old archive into a subfolder and begins a new one.")
                put(decline_button, "label", "Cancel")
            elif kind == "new":
                put(confirm_line, "content",
                    "This folder already holds an archive of %s. Add puts these "
                    "alongside it. Start over moves the old archive into a "
                    "subfolder first." % count_of(state["known"], "other channel"))
                put(confirm_button, "label", "Add to this archive")
                put(confirm_button, "color", "primary")
                put(decline_button, "label", "Cancel")
            elif kind == "clear":
                put(confirm_line, "content",
                    "Move this folder's archive to the Recycle Bin? It holds %s and %s. "
                    "Files Archivist didn't create are left alone."
                    % (count_of(state["clear"][0], "message"), fmt_bytes(state["clear"][1])))
                put(confirm_button, "label", "Move to Recycle Bin")
                put(confirm_button, "color", "danger")
                put(decline_button, "label", "Cancel")
            elif kind == "content":
                put(confirm_line, "content",
                    "This folder was archived with different Contents or download "
                    "settings. Saved channels are not read again, so if you add, the "
                    "new settings only cover new messages. Start over moves the old "
                    "archive into a subfolder and reads everything again.")
                put(confirm_button, "label", "Add to this archive")
                put(confirm_button, "color", "primary")
                put(decline_button, "label", "Cancel")
            else:
                put(confirm_line, "content",
                    "%.0f requests/sec is above Discord's limit. Discord rejects the "
                    "surplus and the governor slows itself back down, so the archive "
                    "does not finish sooner, and the rejected traffic stands out on "
                    "the account." % rate)
                put(confirm_button, "label", "Start at this rate anyway")
                put(confirm_button, "color", "danger")
                put(decline_button, "label", "Go back to Safe")
        put(confirm_line, "visible", bool(show))
        put(decline_button, "visible", bool(show))
        put(confirm_button, "visible", bool(show) and kind != "people")
        put(alt_button, "visible", bool(show) and kind in ("people", "new", "content"))

    def content_key(options):
        keys = [key for key, on in sorted(options["content"].items()) if on]
        for key in ("download_files", "download_avatars"):
            if options.get(key):
                keys.append(key)
        return keys

    def folder_conflict(options, channels):
        folder = out_root()
        if not (folder / "archivist_state.json").exists():
            return None
        try:
            store = Store(folder, write=False).open()
        except Exception:
            return None
        if store.people_differ(options["people"]):
            return "people"
        known = store.archived_ids()
        if not known:
            return None
        targets = set(str(getattr(c, "id", "")) for c in channels)
        if targets and not (targets & known):
            state["known"] = len(known)
            return "new"
        if store.content_differs(options["content_key"]):
            return "content"
        return None

    def idle():
        job = state["job"]
        return job is None or job.status not in ACTIVE

    def watching():
        job = state["job"]
        return job is not None and job.status in ACTIVE and job.watching

    def display_path(folder):
        return str(folder).replace("\\", "/")

    def shown_path(folder):
        if Path(folder) == DEFAULT_OUT:
            return "Default: scriptData/archivist in Nighty's scripts folder"
        parts = Path(folder).parts
        shown = display_path(folder)
        return shown if len(shown) <= 45 else ".../" + "/".join(parts[-2:])

    def update_path_line():
        folder = out_root()
        try:
            exists = folder.exists()
        except Exception:
            exists = False
        put(path_input, "description", "%s%s"
            % (shown_path(folder), "" if exists else " (created on first run)"))

    async def refresh_archive_line():
        folder = out_root()

        def work():
            if not store_present(folder):
                return None
            store = Store(folder, bool(cfg.get("raw_output")), write=False)
            store.open()
            try:
                return store.counts()
            finally:
                store.close()

        try:
            counts = await run_in_thread(work)
        except Exception as exc:
            if idle():
                put(detail_line, "content", "Archive not readable: %s" % exc)
            return
        if not idle():
            return
        key = state_key()
        folder_cache["bytes"] = (key, counts.get("bytes", 0)) if key and counts is not None else None
        refresh_source()
        if counts is None:
            put(detail_line, "content", "Nothing archived in this folder yet.")
            return
        put(detail_line, "content",
            "Holds %s messages, %s attachments, %s people, %s channels, %s."
            % (fmt_int(counts.get("messages", 0)),
               fmt_int(counts.get("attachments", 0)),
               fmt_int(counts.get("authors", 0)),
               fmt_int(counts.get("channels", 0)),
               fmt_bytes(counts.get("bytes", 0))))

    def rebuild_table(job):
        entries = list(job.per_channel.items()) if job is not None else []
        entries.sort(key=lambda kv: (
            0 if kv[1]["state"] == "reading"
            else (1 if kv[1]["state"] in PROBLEM_STATES else 2), -kv[1]["saved"]))
        rows = []
        for cid, info in entries[:200]:
            rows.append({"id": str(cid), "cells": [
                {"text": info["state"],
                 "color": STATE_COLORS.get(info["state"], "gray")},
                {"text": info["name"]},
                {"text": fmt_int(info["saved"])}]})
        key = "|".join("%s%s%s" % (r["id"], r["cells"][0]["text"],
                                   r["cells"][2]["text"]) for r in rows)
        if key == state["table_key"]:
            return
        state["table_key"] = key
        try:
            channel_table.rows = rows
        except Exception:
            pass

    def rounded_wait(seconds):
        seconds = max(1.0, float(seconds))
        step = 5 if seconds < 120 else (15 if seconds < 600 else 60)
        return fmt_duration(max(step, int(round(seconds / step)) * step))

    def blend_files(job, reading, queued):
        if job.downloads is None:
            return reading
        files = float(job.files + queued)
        if files <= 0:
            return reading
        done_reading = job.fetch_done_at is not None
        share_read = 1.0 if done_reading else max(reading, 0.02)
        elapsed = max(0.5, (job.fetch_done_at or time.monotonic()) - (job.read_started or job.started))
        read_time = elapsed / share_read
        speed = float((cfg.get("observed_files") or {}).get("files_per_second") or 40.0)
        expected = files / share_read
        file_time = expected / max(speed, 1.0)
        spent = (1.0 if done_reading else reading) * read_time + min(1.0, job.files / expected) * file_time
        return min(1.0, spent / (read_time + file_time))

    def refresh_progress(job):
        if job is None:
            return
        if job.watching and job.status in ACTIVE:
            put(run_progress, "value", 1.0)
            put(status_line, "content", "Live capture. Watching %s, %s saved so far. Stop ends it."
                % (count_of(len(job.watch_ids), "channel"), count_of(job.live_saved, "new message")))
            put(detail_line, "content", "Everything before was read. %s and %s saved in this run."
                % (count_of(job.messages, "message"), count_of(job.files, "file")))
            rebuild_table(job)
            return
        try:
            elapsed = (job.finished_at or time.monotonic()) - job.started
            done = sum(1 for value in job.per_channel.values()
                       if value["state"] in ("done", "already done", "error",
                                             "no access", "gone"))
            queued = job.pending_downloads()
            fetching = job.fetch_done_at is not None and queued > 0
            label = "Paused" if job.paused() else (
                "Saving files" if fetching else job.status.title())
            waiting = job.gov.penalty_until - time.monotonic()
            if waiting > 2.0 and job.status == "running" and not job.paused():
                label = "Waiting %s for Discord's rate limit" % fmt_duration(waiting)
            saved = ("%s messages" % fmt_int(job.messages) if not job.options["people"]
                     else "%s saved, %s read" % (fmt_int(job.messages), fmt_int(job.scanned)))
            total = len(job.per_channel)
            share = float(done) / total if total else 0.0
            left = ""
            if job.status in ACTIVE:
                guess = read_estimate(job.per_channel)
                blended = blend_files(job, share if guess is None else guess, queued)
                job.progress_shown = max(job.progress_shown, min(blended, 0.99))
                share = job.progress_shown
                if job.read_started and 0.03 <= share < 0.99 and not job.paused():
                    left = ", about %s left" % rounded_wait(
                        (time.monotonic() - job.read_started) * (1.0 - share) / share)
            elif total and done == total:
                share = 1.0
            else:
                share = max(share, job.progress_shown)
            put(run_progress, "value", round(share, 3))
            put(status_line, "content",
                "%s. %d of %d channels, %s at %s%s%s."
                % (label, done, len(job.per_channel), saved,
                   "{:,.0f}".format(job.rate()),
                   " read/sec" if job.options["people"] else "/sec", left))
            put(detail_line, "content",
                "%s elapsed. %s files, %s at %.1f MB/sec%s. Rate limiter %.1f "
                "of %.0f requests/sec%s, %s requests, %d throttled, %d errors."
                % (fmt_duration(elapsed), fmt_int(job.files), fmt_bytes(job.bytes),
                   job.transfer_mbps(),
                   (", %s left" % fmt_int(queued) if queued else "")
                   + (", %s from an earlier run" % fmt_int(job.carried) if job.carried else ""),
                   job.gov.rps, job.gov.base_rps,
                   (", settled at %.0f to avoid throttles" % job.gov.ceiling
                    if job.gov.ceiling < job.gov.base_rps - 0.5 else ""),
                   fmt_int(job.gov.requests), job.gov.throttled, job.errors))
            rebuild_table(job)
        except Exception:
            dlog("progress refresh failed\n%s" % traceback.format_exc())

    def refresh_controls():
        job = state["job"]
        active = job is not None and job.status in ACTIVE
        stoppable = active and job.status != "stopping"
        put(start_button, "disabled", active)
        put(clear_button, "disabled", active)
        put(html_button, "disabled", False)
        put(pause_button, "disabled", not stoppable or watching())
        put(stop_button, "disabled", not stoppable)
        put(pause_button, "label", "Resume" if (job is not None and job.paused())
            else "Pause")

    folder_cache = {"key": None, "channels": {}, "counts": {}, "bytes": None}

    def state_key():
        path = out_root() / "archivist_state.json"
        try:
            return (str(path), path.stat().st_mtime)
        except OSError:
            return None

    state_cache = {}

    def state_summary(state_file):
        try:
            stat = state_file.stat()
        except OSError:
            return {}
        key = os.path.normcase(str(state_file))
        hit = state_cache.get(key)
        if hit and hit[0] == (stat.st_mtime, stat.st_size):
            return hit[1]
        try:
            stored = json.loads(state_file.read_text(encoding="utf-8-sig"))
        except Exception:
            return {}
        found = {"counts": stored.get("counts") or {}, "channels": stored.get("channels") or {}}
        state_cache[key] = ((stat.st_mtime, stat.st_size), found)
        return found

    def folder_channels():
        key = state_key()
        if key is None:
            folder_cache["key"], folder_cache["channels"], folder_cache["counts"] = None, {}, {}
            return {}
        if folder_cache["key"] != key:
            found = state_summary(Path(key[0]))
            folder_cache["channels"] = found.get("channels") or {}
            folder_cache["counts"] = found.get("counts") or {}
            folder_cache["key"] = key
        return folder_cache["channels"]

    def folder_bytes():
        measured = folder_cache["bytes"]
        if measured and measured[0] == state_key():
            return measured[1]
        root = os.path.normcase(str(out_root()))
        for path, info in (cfg.get("folders") or {}).items():
            if os.path.normcase(path) == root and info.get("size") is not None:
                return int(info["size"])
        return None

    def when_text(moment):
        if moment.year != datetime.now().year:
            return "%s %d, %d" % (moment.strftime("%b"), moment.day, moment.year)
        return stamp_text(moment.isoformat())

    def folder_tiles():
        known = folder_channels()
        if not known:
            return [("Messages", "Nothing yet"), ("People", "None"), ("Files", "None"),
                    ("On disk", "Empty")], False
        counts = folder_cache["counts"]
        people = int(counts.get("authors") or 0)
        files = int(counts.get("files") or 0)
        size = folder_bytes()
        return [("Messages", "%s in %s" % (fmt_int(counts.get("messages") or 0),
                                          count_of(int(counts.get("channels") or len(known)), "channel"))),
                ("People", fmt_int(people) if people else "None"),
                ("Files", fmt_int(files) if files else "None"),
                ("On disk", fmt_bytes(size) if size is not None else "Measuring")], True

    def selection_status(channels):
        known = folder_channels()
        rows = [known.get(str(getattr(c, "id", ""))) for c in channels]
        rows = [row for row in rows if isinstance(row, list) and len(row) > 4]
        if not rows:
            return "not archived yet"
        complete = sum(1 for row in rows if row[4])
        if len(channels) == 1:
            status = "complete" if complete else "partly saved"
        else:
            status = "%s of %s complete" % (fmt_int(complete), fmt_int(len(channels)))
        stamps = [row[-1] for row in rows if isinstance(row[-1], str) and "T" in row[-1]]
        try:
            return "%s, last checked %s" % (status, when_text(
                datetime.fromisoformat(max(stamps)).astimezone().replace(tzinfo=None)))
        except Exception:
            return status

    def update_source_line():
        channels, description = resolve_targets()
        put(source_line, "tip", description)
        tiles, has_data = folder_tiles()
        root = out_root()
        place = "the default folder" if root == DEFAULT_OUT else (root.name or "this folder")
        speed = "About %s per 100,000 messages." % fmt_duration(100000.0 / max(expected_speed(), 1.0))
        if channels and selected_id(mode_select, "server") == "channel":
            lines = ["%s\t%s" % tile for tile in tiles]
            lines.append("Selected: %s, %s." % (description, selection_status(channels)))
            lines.append("Totals for %s. %s" % (place, speed))
        elif channels:
            lines = ["%s\t%s" % tile for tile in tiles]
            lines.append("Totals for %s. This selection: %s." % (place, selection_status(channels)))
            lines.append(speed)
        elif has_data:
            lines = ["%s\t%s" % tile for tile in tiles]
            lines.append("Totals for %s. %s" % (place, description))
        else:
            lines = [description]
        put(source_line, "value", "\n".join(line for line in lines if line))
        update_rate_line(len(channels))
        return channels, description

    refresh_source = guarded("source refresh", update_source_line)

    def schedule_source_refresh():
        pending = state["source_timer"]
        if pending is not None:
            pending.cancel()
        timer = threading.Timer(0.4, refresh_source)
        timer.daemon = True
        state["source_timer"] = timer
        timer.start()

    def pick(element, args):
        if not args or not isinstance(args[0], (list, tuple)):
            return
        if args[0]:
            force(element, "selected_items", [str(args[0][0])])
            remember(element)
            return
        ids = [item["id"] for item in getattr(element, "items", None) or []]
        kept = [key for key in state["picks"].get(id(element)) or [] if key in ids]
        force(element, "selected_items", kept or ids[:1])

    def typed(element, args):
        if args and args[0] is not None:
            put(element, "value", str(args[0]))

    def switched(element, args):
        if args and args[0] is not None:
            force(element, "checked", bool(args[0]))
        return bool(getattr(element, "checked", False))

    def on_mode(*args):
        pick(mode_select, args)
        mode = selected_id(mode_select, "server")
        put(guild_select, "visible", mode in ("server", "channel"))
        put(channel_select, "visible", False)
        put(picker_button, "visible", mode in ("server", "channel"))
        put(picker_button, "label", "Choose channel" if mode == "channel" else "Choose channels")
        put(dm_select, "visible", mode == "dm")
        update_source_line()
        store_source()

    def on_source_change(value=None, *args):
        change = json.loads(value or "{}")
        if not isinstance(change, dict):
            return
        if change.get("key") == "__click":
            dlog("click %s" % change.get("value"))
            return
        if change.get("key") == "__history":
            if time.monotonic() - state.get("history_at", 0.0) > 3.0:
                dlog("archive history opened by the backup route")
                on_history()
            return
        if change.get("key") == "__shown":
            dlog("layout %s" % change.get("value"))
            if time.monotonic() - source_ref["shown"] > 5.0:
                source_ref["shown"] = time.monotonic()
                spawn(refresh_archive_line())
            return
        target = next((f for f in SOURCE_FIELDS if f.key == change.get("key")), None)
        if target is None:
            return
        new = change.get("value")
        if target.kind == "toggle":
            handler = getattr(target, "onChange", None)
            if handler is not None:
                handler(bool(new))
        elif target.kind == "select":
            handler = getattr(target, "onChange", None)
            if handler is not None:
                handler([str(new)] if new is not None else [])
        else:
            handler = getattr(target, "onInput", None)
            if handler is not None:
                handler("" if new is None else str(new))

    source_route = guarded("source form", on_source_change)

    def on_guild(*args):
        pick(guild_select, args)
        populate_channels()
        update_source_line()
        store_source()

    def on_channel(*args):
        pick(channel_select, args)
        update_source_line()
        store_source()

    def on_dm(*args):
        pick(dm_select, args)
        update_source_line()
        store_source()

    def on_people(*args):
        typed(people_input, args)
        store_source()

    def make_content_handler(key):
        def handler(*args):
            cfg["content"][key] = switched(content_toggles[key], args)
            save_config()
        return handler

    def on_files(*args):
        cfg["download_files"] = switched(files_toggle, args)
        save_config()

    def on_avatars(*args):
        cfg["download_avatars"] = switched(avatars_toggle, args)
        save_config()

    def on_live(*args):
        on = switched(live_toggle, args)
        cfg["live_capture"] = on
        save_config()
        job = state["job"]
        if job is not None and job.status in ACTIVE:
            job.live_on = on
        if on:
            notify(SCRIPT, "Live capture on. New messages in the channels being archived are saved too, "
                   "until you press Stop.", "SUCCESS")
        else:
            notify(SCRIPT, "Live capture off.", "INFO")

    def show_custom_fields():
        custom = selected_id(profile_select, "safe") == "custom"
        put(rps_input, "visible", custom)
        put(readers_input, "visible", custom)

    def on_profile(*args):
        pick(profile_select, args)
        key = selected_id(profile_select, "safe")
        profile = PROFILES.get(key)
        if profile is not None and key != "custom":
            put(rps_input, "value", str(profile["rps"]))
            put(readers_input, "value", str(profile["readers"]))
        show_custom_fields()
        show_confirm(False)
        update_source_line()
        store_rate()

    def on_rps(*args):
        typed(rps_input, args)
        if read_rate() <= SAFE_CEILING_RPS:
            show_confirm(False)
        schedule_source_refresh()
        store_rate()

    def on_readers(*args):
        typed(readers_input, args)
        schedule_source_refresh()
        store_rate()

    def on_limit(*args):
        typed(limit_input, args)
        schedule_source_refresh()
        store_rate()

    def on_path(*args):
        typed(path_input, args)

    def on_reload(*args):
        style_tab()
        put(reload_button, "loading", True)
        try:
            populate_lists()
            update_source_line()
        finally:
            put(reload_button, "loading", False)
        spawn(refresh_archive_line())
        notify(SCRIPT, "%d servers and %d conversations."
               % (len(state["guilds"]), len(state["dms"])), "SUCCESS")

    def apply_path(quiet=False):
        raw = str(getattr(path_input, "value", "") or "").strip().strip('"')
        previous = cfg.get("output_dir", "")
        cfg["output_dir"] = raw
        try:
            target = ensure_out()
        except Exception as exc:
            cfg["output_dir"] = previous
            put(path_input, "invalid", True)
            put(path_input, "error_message", str(exc))
            notify(SCRIPT, "Cannot write there: %s" % exc, "ERROR")
            update_path_line()
            return False
        put(path_input, "invalid", False)
        put(path_input, "error_message", None)
        sync_debug_path()
        save_config()
        update_path_line()
        spawn(refresh_archive_line())
        note_folder(target)
        if not quiet:
            notify(SCRIPT, "Saving to %s" % target, "SUCCESS")
        return True

    def on_apply(*args):
        apply_path()

    def on_reset(*args):
        cfg["output_dir"] = ""
        try:
            DEFAULT_OUT.mkdir(parents=True, exist_ok=True)
        except OSError:
            pass
        note_folder(DEFAULT_OUT)
        put(path_input, "value", "")
        put(path_input, "invalid", False)
        put(path_input, "error_message", None)
        sync_debug_path()
        save_config()
        update_path_line()
        spawn(refresh_archive_line())
        notify(SCRIPT, "Using the default folder.", "INFO")

    def panel_data(payload):
        return base64.b64encode(json.dumps(payload).encode("utf-8")).decode("ascii")

    def open_panel(payload, handler):
        def relay(value=None, *args):
            try:
                result = json.loads(value or "{}")
            except ValueError:
                return None
            if isinstance(result, dict) and result.get("action") == "error":
                dlog("view failed to draw: %s" % result.get("message"))
                notify(SCRIPT, "That view could not be drawn. The diagnostics log has "
                               "the details.", "ERROR")
                return None
            return handler(value)

        style_tab()
        try:
            panel_seq[0] += 1
            hook = "archivist_panel_%d" % panel_seq[0]
            panels[hook] = relay
            while len(panels) > 30:
                panels.popitem(last=False)
            evaluate_js("(function (hook, payload) {\nvar element = document.createElement('div');\n"
                        "element.id = hook;\nelement.style.cssText = %s;\n(%s).appendChild(element);\n%s\n})(%s, %s);"
                        % (json.dumps(PANEL_STYLE), PANEL_HOST, PANEL_JS, json.dumps(hook), json.dumps(panel_data(payload))))
        except Exception as exc:
            notify(SCRIPT, "Could not open that view: %s" % exc, "ERROR")
            dlog("panel failed\n%s" % traceback.format_exc())

    def skipped_for(guild):
        return [str(i) for i in (cfg.get("skipped") or {}).get(
            str(getattr(guild, "id", "")), [])]

    def kind_word(channel):
        kind = str(getattr(channel, "type", ""))
        for word in ("voice", "stage"):
            if word in kind:
                return word
        return ""

    def thread_kind(thread):
        known = archived_cache.get(str(getattr(getattr(thread, "guild", None), "id", "")), ())
        if getattr(thread, "archived", False) is True or any(t is thread for t in known):
            return "archived"
        return "thread"

    def picker_groups(guild, skipped):
        tops = sorted(guild_channels(guild, threads=False), key=channel_order)
        top_ids = set(str(getattr(c, "id", "")) for c in tops)
        children = {}
        for item in guild_channels(guild):
            if str(getattr(item, "id", "")) not in top_ids:
                children.setdefault(str(getattr(item, "parent_id", "") or ""), []).append(item)

        def row(channel, kind, indent):
            cid = str(getattr(channel, "id", ""))
            return {"id": cid, "name": channel_label(channel), "kind": kind,
                    "indent": indent, "on": cid not in skipped}

        groups = []
        for channel in tops:
            name = getattr(getattr(channel, "category", None), "name", None) or "No category"
            if not groups or groups[-1]["name"] != name:
                groups.append({"name": name, "rows": []})
            groups[-1]["rows"].append(row(channel, kind_word(channel), 0))
            for thread in sorted(children.pop(str(getattr(channel, "id", "")), []),
                                 key=lambda t: -int(getattr(t, "last_message_id", 0)
                                                    or getattr(t, "id", 0) or 0)):
                groups[-1]["rows"].append(row(thread, thread_kind(thread), 1))
        homes = {}
        for items in children.values():
            parent = next((getattr(t, "parent", None) for t in items
                           if getattr(t, "parent", None) is not None), None)
            name = getattr(parent, "name", None)
            title = "#%s posts" % name if name else "Other threads and posts"
            home = homes.setdefault(title, {"order": (1, 0, 0, 0, 0), "rows": []})
            if parent is not None:
                home["order"] = (0,) + tuple(channel_order(parent))
            home["rows"].extend(items)
        for title, home in sorted(homes.items(), key=lambda pair: pair[1]["order"]):
            rows = [row(thread, thread_kind(thread), 0) for thread in sorted(
                home["rows"], key=lambda t: -int(getattr(t, "last_message_id", 0)
                                                 or getattr(t, "id", 0) or 0))]
            groups.append({"name": title, "rows": rows, "folded": len(rows) > 10})
        locked = [{"name": channel_label(channel), "kind": kind_word(channel)}
                  for channel in sorted(list(getattr(guild, "channels", None) or []),
                                        key=channel_order)
                  if hasattr(channel, "history") and not readable(channel, guild)]
        return groups, locked

    def open_picker(guild, replace=None, notice=None):
        gid = str(getattr(guild, "id", ""))
        state["picker_guild"] = gid
        groups, locked = picker_groups(guild, set(skipped_for(guild)))
        archived = archived_cache.get(gid)
        single = bool(state.get("picker_single"))
        open_panel({"kind": "picker", "title": "Choose channel" if single else "Choose channels",
                    "single": single, "chosen": selected_id(channel_select) if single else None,
                    "subtitle": str(getattr(guild, "name", "")),
                    "groups": groups, "locked": locked,
                    "folds": (cfg.get("folds") or {}).get(gid, {}),
                    "archived": {"listed": archived is not None,
                                 "count": len(archived or ()),
                                 "parents": len(thread_parents(guild))},
                    "replace": replace, "notice": notice},
                   picker_result)

    def on_choose(*args):
        guild = current_guild()
        if guild is None:
            notify(SCRIPT, "Choose a server first.", "INFO")
            return
        state["picker_single"] = selected_id(mode_select, "server") == "channel"
        open_picker(guild)

    async def find_archived(guild, run):
        gid = str(getattr(guild, "id", ""))
        found = {}
        problems = 0
        parents = thread_parents(guild)
        for done, parent in enumerate(parents, 1):
            modes = [{}]
            if can_list_private_threads(parent, guild):
                modes.append({"private": True})
            for mode in modes:
                for attempt in range(LIST_TRIES):
                    if run["stop"] or stale():
                        return
                    try:
                        async for thread in parent.archived_threads(limit=None, **mode):
                            tid = int(getattr(thread, "id", 0) or 0)
                            if tid and hasattr(thread, "history"):
                                found[tid] = thread
                                if len(found) % 100 == 0:
                                    await asyncio.sleep(FIND_PAUSE)
                        break
                    except Exception as exc:
                        dlog("finding archived threads of %s: %s" % (getattr(parent, "id", "?"), exc))
                        if status_of(exc) in (401, 403, 404):
                            break
                        if attempt == LIST_TRIES - 1:
                            problems += 1
                            break
                        wait = retry_after_of(exc) if is_rate_limit(exc) else 2 ** attempt
                        lowered = str(exc).lower()
                        if "cloudflare" in lowered or "1015" in lowered:
                            wait = max(wait, CLOUDFLARE_WAIT)
                        await asyncio.sleep(max(1.0, wait))
                await asyncio.sleep(FIND_PAUSE)
            if not run["stop"] and not stale():
                try:
                    evaluate_js("window.ArchivistFindProgress && window.ArchivistFindProgress(%d, %d)"
                                % (done, len(parents)))
                except Exception:
                    pass
        if run["stop"] or stale():
            return
        state["finding"] = None
        if problems:
            notice = {"kind": "error", "text": "Found %s, but %s could not be checked. Try again later."
                      % (count_of(len(found), "archived thread"), count_of(problems, "channel"))}
        else:
            archived_cache[gid] = list(found.values())
            notice = {"kind": "ok", "text": "Found %s." % count_of(len(found), "archived thread")}
        open_picker(guild, replace=run["hook"], notice=notice)
        update_source_line()

    def start_find(hook):
        gid = state.get("picker_guild", "")
        guild = next((g for g in state["guilds"] if str(getattr(g, "id", "")) == gid), None)
        if guild is None:
            return
        if not idle():
            open_picker(guild, replace=hook,
                        notice={"kind": "error", "text": "Wait for the archive to finish first."})
            return
        previous = state.get("finding")
        if previous:
            previous["stop"] = True
        run = {"guild": gid, "hook": hook, "stop": False}
        state["finding"] = run
        spawn(find_archived(guild, run))

    def choose_one(chosen):
        guild = current_guild()
        if guild is None or not chosen:
            return
        channel = next((c for c in guild_channels(guild)
                        if str(getattr(c, "id", "")) == chosen), None)
        if channel is None:
            return
        items = list(getattr(channel_select, "items", None) or [])
        if not any(item["id"] == chosen for item in items):
            items.append({"id": chosen, "title": picker_title(channel)})
            put(channel_select, "items", items)
        force(channel_select, "selected_items", [chosen])
        remember(channel_select)
        store_source()

    def on_picker_result(value=None, *args):
        result = json.loads(value or "{}")
        if not isinstance(result, dict):
            return
        if result.get("action") == "pick":
            choose_one(str(result.get("id") or ""))
        elif "skip" not in result and not isinstance(result.get("folds"), dict):
            return
        if "skip" in result:
            skipped = dict(cfg.get("skipped") or {})
            skipped[state.get("picker_guild", "")] = sorted(set(str(i) for i in result["skip"]))
            cfg["skipped"] = skipped
        if isinstance(result.get("folds"), dict):
            folds = dict(cfg.get("folds") or {})
            folds[state.get("picker_guild", "")] = {
                "groups": dict((str(k), bool(v)) for k, v in (result["folds"].get("groups") or {}).items()),
                "threads": dict((str(k), bool(v)) for k, v in (result["folds"].get("threads") or {}).items())}
            cfg["folds"] = folds
        save_config()
        update_source_line()
        if result.get("action") == "find":
            start_find(result.get("hook"))
        elif result.get("action") == "stop_find" and state.get("finding"):
            state["finding"]["stop"] = True
            state["finding"] = None

    picker_result = guarded("picker result", on_picker_result)

    def note_folder(folder, ran=False, size=None, messages=None, stamp=None):
        folders = dict(cfg.get("folders") or {})
        key = next((p for p in folders if os.path.normcase(p) == os.path.normcase(str(folder))),
                   str(folder))
        entry = dict(folders.get(key) or {})
        entry.setdefault("last", "")
        if ran:
            entry["last"] = datetime.now().isoformat(timespec="minutes")
        if size is not None:
            entry["size"] = int(size)
        if messages is not None:
            entry["messages"] = int(messages)
        if stamp is not None:
            entry["stamp"] = int(stamp)
        folders[key] = entry
        cfg["folders"] = folders
        save_config()

    def forget_folder(folder):
        cfg["folders"] = dict((p, info) for p, info in (cfg.get("folders") or {}).items()
                              if os.path.normcase(p) != os.path.normcase(str(folder)))
        save_config()

    def folder_stats(folder):
        folder = Path(folder)
        try:
            stored = json.loads((folder / "archivist_state.json").read_text(encoding="utf-8-sig"))
            messages = int((stored.get("counts") or {}).get("messages", 0) or 0)
        except Exception:
            messages = 0
        return archive_summary(folder, archive_items(folder))[1], messages

    def stamp_text(value):
        try:
            moment = datetime.fromisoformat(str(value))
        except Exception:
            return "unknown"
        return "%s %d, %d:%02d %s" % (moment.strftime("%b"), moment.day,
                                      (moment.hour % 12) or 12, moment.minute,
                                      "AM" if moment.hour < 12 else "PM")

    measuring = {}

    def measure_folder(folder, stamp):
        key = os.path.normcase(str(folder))
        worker = measuring.get(key)
        if worker is None or not worker["thread"].is_alive():
            worker = {"result": None}

            def scan():
                try:
                    found = archive_summary(folder, archive_items(folder))[1]
                    worker["result"] = found
                    note_folder(folder, size=found, stamp=stamp)
                except Exception:
                    dlog("folder scan failed\n%s" % traceback.format_exc())

            worker["thread"] = threading.Thread(target=scan, daemon=True)
            measuring[key] = worker
            worker["thread"].start()
        worker["thread"].join(HISTORY_WAIT)
        return worker["result"]

    def folder_entry(path, info):
        folder = Path(path)
        job = state["job"]
        active = (job is not None and job.status in ACTIVE
                  and os.path.normcase(str(job.out)) == os.path.normcase(str(folder)))
        name = "archivist (default)" if folder == DEFAULT_OUT else (folder.name or str(folder))
        last = stamp_text(info.get("last", "")) if info.get("last") else "not yet"
        entry = {"path": str(folder), "name": name, "status": "Missing", "missing": True,
                 "default": folder == DEFAULT_OUT, "sort": str(info.get("last", "")),
                 "line": "%s, last run %s" % (shown_path(folder), last),
                 "summary": "", "channels": [], "totals": {}, "lists": {}}
        state_file = folder / "archivist_state.json"
        if not state_file.exists() and not active:
            if folder.is_dir():
                entry.update(status="Empty", missing=False, empty=True,
                             line="%s, no archive here yet" % shown_path(folder),
                             summary="There's no archive in this folder yet.")
            return entry
        stored = state_summary(state_file)
        counts = stored.get("counts") or {}
        size = info.get("size")
        try:
            stamp = int(state_file.stat().st_mtime)
        except OSError:
            stamp = 0
        if size is None or info.get("stamp") != stamp:
            size = measure_folder(folder, stamp)
        shown = fmt_bytes(size) if size is not None else "measuring"
        channels = []
        for row in (stored.get("channels") or {}).values():
            channels.append({"name": str(row[0]), "server": str(row[1] or ""),
                             "count": int(row[3] or 0)})
        channels.sort(key=lambda c: -c["count"])
        entry.update(
            status="Active" if active else "Still there", missing=False,
            line="%s, %s, %s, last run %s" % (
                shown_path(folder), count_of(int(counts.get("messages", 0) or 0), "message"),
                shown, last),
            summary="%s messages, %s attachments, %s people, %s channels, %s." % (
                fmt_int(counts.get("messages", 0) or 0),
                fmt_int(counts.get("attachments", 0) or 0),
                fmt_int(counts.get("authors", 0) or 0),
                fmt_int(len(channels)), shown),
            totals=dict((k, int(counts.get(k, 0) or 0))
                        for k in ("authors", "attachments", "emojis", "links", "stickers")),
            channels=[{"name": c["name"], "server": c["server"],
                       "messages": count_of(c["count"], "message")} for c in channels])
        return entry

    def read_rows(path, limit=None):
        if not path.exists():
            return []
        found = deque(maxlen=limit) if limit else []
        with open(str(path), "r", encoding="utf-8", errors="replace") as handle:
            next(handle, None)
            for line in handle:
                found.append(line.rstrip("\n").split("\t"))
        return list(found)

    def folder_lists(folder, kind, cap=300):
        folder = Path(folder)
        readable_dir = folder / "readable"
        if kind in ("authors", "emojis"):
            try:
                stored = json.loads((folder / "archivist_state.json").read_text(
                    encoding="utf-8-sig"))
            except Exception:
                return []
            rows = list((stored.get(kind) or {}).values())
            if kind == "authors":
                rows.sort(key=lambda r: -int(r[3] or 0))
                return [{"name": str(r[1] or r[0]), "tip": "%s (%s)" % (r[1] or r[0], r[0]),
                         "search": "%s %s" % (r[1] or r[0], r[0]),
                         "value": count_of(int(r[3] or 0), "message")} for r in rows[:cap]]
            rows.sort(key=lambda r: -int(r[2] or 0))
            return [{"name": ":%s:" % r[0], "value": count_of(int(r[2] or 0), "use")}
                    for r in rows[:cap]]
        if kind == "attachments":
            rows = [r for r in read_rows(readable_dir / "attachments.txt") if len(r) > 5 and r[0]]
            rows.sort(key=lambda r: -int(r[5]) if r[5].isdigit() else 0)
            return [{"name": r[0], "value": fmt_bytes(int(r[1])) if r[1].isdigit() else ""}
                    for r in rows[:cap]]
        if kind == "links":
            rows = [r for r in read_rows(readable_dir / "links.txt") if len(r) > 2]
            rows.sort(key=lambda r: -int(r[2]) if r[2].isdigit() else 0)
            return [{"name": r[1], "value": r[0]} for r in rows[:cap]]
        if kind == "stickers":
            uses = {}
            for r in read_rows(readable_dir / "stickers.txt"):
                if r and r[0]:
                    uses[r[0]] = uses.get(r[0], 0) + 1
            ranked = sorted(uses.items(), key=lambda item: -item[1])[:cap]
            return [{"name": name, "value": count_of(n, "use")} for name, n in ranked]
        return []

    history_gate = threading.Lock()

    def on_history(*args, **extra):
        if extra:
            return build_history(**extra)
        if not history_gate.acquire(False):
            return None
        try:
            return build_history()
        finally:
            history_gate.release()

    def build_history(**extra):
        state["history_at"] = time.monotonic()
        if not extra:
            spawn(refresh_archive_line())
        try:
            DEFAULT_OUT.mkdir(parents=True, exist_ok=True)
        except OSError:
            pass
        folders = dict(cfg.get("folders") or {})
        for spot in (out_root(), DEFAULT_OUT):
            if Path(spot) == DEFAULT_OUT or (Path(spot) / "archivist_state.json").exists():
                if not any(os.path.normcase(p) == os.path.normcase(str(spot)) for p in folders):
                    folders[str(spot)] = {"last": ""}
        seen = set()
        entries = []
        for path, info in folders.items():
            key = os.path.normcase(os.path.abspath(path))
            if key in seen:
                continue
            seen.add(key)
            entries.append(folder_entry(path, info if isinstance(info, dict) else {}))
        entries.sort(key=lambda e: e["sort"], reverse=True)
        entries.sort(key=lambda e: 0 if e["status"] == "Active" else (
            3 if e["missing"] else (2 if e.get("empty") else 1)))
        opened = extra.get("open")
        if opened and extra.get("lists") is not None:
            for entry in entries:
                if os.path.normcase(entry["path"]) == os.path.normcase(opened):
                    entry["lists"][extra.get("view")] = extra["lists"]
        state["history_paths"] = set(os.path.normcase(e["path"]) for e in entries
                                     if not e["missing"])
        open_panel({"kind": "history", "folders": entries, "replace": extra.get("replace"),
                    "open": opened, "view": extra.get("view"), "notice": extra.get("notice")},
                   history_result)

    def on_history_result(value=None, *args):
        result = json.loads(value or "{}")
        if not isinstance(result, dict):
            return
        chosen = Path(str(result.get("path", "")))
        if os.path.normcase(str(chosen)) not in state.get("history_paths", ()):
            return
        action = result.get("action")
        hook = result.get("hook")
        if action == "lists":
            kind = str(result.get("kind", ""))
            on_history(replace=hook, open=str(chosen), view=kind,
                       lists=folder_lists(chosen, kind))
            return
        if action == "rename":
            name = str(result.get("name", ""))
            done, message = rename_folder(chosen, name)
            notice = ({"kind": "ok", "text": message} if done else
                      {"kind": "error", "text": message, "path": str(chosen), "value": name})
            on_history(replace=hook, notice=notice)
            return
        if action == "delete":
            done, message = delete_folder(chosen)
            on_history(replace=hook, notice={"kind": "ok" if done else "error", "text": message})
            return
        if action == "html":
            start_html(chosen)
            return
        if action == "open":
            if chosen.is_dir():
                os.startfile(str(chosen))
            else:
                notify(SCRIPT, "That folder is no longer there.", "ERROR")
            return
        if action != "use":
            return
        cfg["output_dir"] = "" if chosen == DEFAULT_OUT else str(chosen)
        put(path_input, "value", display_path(cfg["output_dir"]))
        sync_debug_path()
        save_config()
        update_path_line()
        spawn(refresh_archive_line())
        notify(SCRIPT, "Saving to %s" % chosen, "SUCCESS")

    history_result = guarded("history result", on_history_result)

    def busy_with(folder):
        job = state["job"]
        return (job is not None and job.status in ACTIVE
                and os.path.normcase(str(job.out)) == os.path.normcase(str(folder)))

    def tell(done, message):
        return done, message

    def rename_folder(folder, name):
        name = name.strip()
        if busy_with(folder):
            return tell(False, "Wait for the archive to finish first.")
        usable = not (folder == DEFAULT_OUT or not name or name in (".", "..")
                      or re.search(r'[\\/:*?"<>|]', name) or name.endswith((" ", ".")))
        if not usable:
            return tell(False, "That name can't be used for a folder.")
        target = folder.with_name(name)
        if target.exists():
            return tell(False, "A folder called %s is already there." % name)
        try:
            retry_locked(lambda: os.rename(str(folder), str(target)))
        except OSError as exc:
            return tell(False, "Could not rename it: %s" % exc)
        folders = {}
        for path, info in (cfg.get("folders") or {}).items():
            same = os.path.normcase(path) == os.path.normcase(str(folder))
            folders[str(target) if same else path] = info
        cfg["folders"] = folders
        if os.path.normcase(str(out_root())) == os.path.normcase(str(folder)):
            cfg["output_dir"] = str(target)
            put(path_input, "value", display_path(target))
            sync_debug_path()
            update_path_line()
        save_config()
        return tell(True, "Renamed it to %s." % name)

    def delete_folder(folder):
        if folder == DEFAULT_OUT:
            return tell(False, "The default folder can't be deleted.")
        if busy_with(folder):
            return tell(False, "Wait for the archive to finish first.")
        items = archive_items(folder)
        mine = set(os.path.normcase(str(p)) for p in items)
        others = [p for p in folder.iterdir()
                  if os.path.normcase(str(p)) not in mine] if folder.is_dir() else []
        if not items and others:
            return tell(False, "Archivist has nothing left in that folder.")
        try:
            with folder_lock(folder):
                recycle(items if others else [folder])
        except Exception as exc:
            dlog("delete failed\n%s" % traceback.format_exc())
            return tell(False, "Could not delete it: %s" % exc)
        if os.path.normcase(str(out_root())) == os.path.normcase(str(folder)):
            spawn(refresh_archive_line())
        if others:
            note_folder(folder, size=0, messages=0)
            return tell(True, "Moved its archive to the Recycle Bin. %s stayed in the folder."
                        % count_of(len(others), "other item"))
        forget_folder(folder)
        return tell(True, "Moved %s to the Recycle Bin." % folder.name)

    GUIDE = [
        ("Pick what to archive", [
            "Archive: a whole server, one channel, or a direct or group message.",
            "Choose channels: for a whole server, untick anything you want to leave out. "
            "Find them adds archived threads to the list.",
            "Server, Channel and Conversation: open the list and type part of a name to find it.",
            "Only from: saves only messages from these usernames or user IDs. "
            "Separate several with commas, like rzxu, callum."]),
        ("Pick what to keep", [
            "Contents: switch off anything you don't need, such as reactions or links.",
            "Download the files themselves: saves the actual attachments, emojis, stickers "
            "and profile pictures, not just their links.",
            "Estimate time: shows roughly how long a number of messages will take."]),
        ("Set the rate and folder", [
            "Preset: Safe is the slowest and gentlest on your account. Faster presets risk "
            "Discord slowing you down.",
            "Stop after: keeps only the newest messages in each channel. 0 saves everything.",
            "Folder: where the archive goes. Archive history lists every folder you've used, "
            "and right-clicking one lets you open, rename or delete it.",
            "Archive history: click a folder to see what it holds. Download HTML there makes the "
            "web page for that folder.",
            "Clear this archive: moves what Archivist saved in the folder to the Recycle Bin."]),
        ("Run it", [
            "Start archiving reads everything you picked. Pause and Stop keep what's already saved.",
            "Live capture: switch it on before Start and new messages in those channels are saved "
            "as they arrive, during the run and after it, until you press Stop.",
            "Running it again on the same folder adds only new messages, with nothing saved twice.",
            "Download HTML makes archive.html in the folder, a page that looks like Discord, and "
            "opens it. It works any time, even while archiving, and updates itself after every run. "
            "Very big archives show the newest 300,000 messages, shared fairly between channels; "
            "everything is still in messages.txt.",
            "If a folder already holds a different archive, you're asked before anything is mixed."]),
        ("Find your archive", [
            "archive.html is the easiest way to read it: servers, channels, profiles, pictures and "
            "search, like Discord.",
            "readable\\messages.txt is the whole conversation as plain text, grouped by channel "
            "and day.",
            "The other files in readable list attachments, links, people, emojis and more. "
            "Anything that failed is in failures.txt.",
            "Archivist only reads. It never sends, edits, deletes or reacts in Discord."]),
    ]

    def settings_paths():
        folder = out_root()
        return {"folder": folder, "failures": folder / "readable" / "failures.txt",
                "log": Path(debug_file["path"])}

    def settings_sections():
        paths = settings_paths()
        nothing = "Nothing to forget."
        return [
            {"title": "Output", "items": [
                {"type": "toggle", "key": "raw_output", "title": "Also write the full unfiltered records",
                 "text": "Saves everything Discord sent in raw\\discord.jsonl, for tools or later use.",
                 "value": bool(cfg.get("raw_output"))},
                {"type": "toggle", "key": "local_times", "title": "Use local times in messages.txt",
                 "text": "Shows times in your PC's time zone instead of UTC.",
                 "value": bool(cfg.get("local_times"))},
                {"type": "run", "key": "rebuild", "title": "Rebuild messages.txt",
                 "text": "Rewrites messages.txt in %s with the time setting above. No new run needed."
                         % folder_word(paths["folder"]),
                 "button": "Rebuild", "ready": (paths["folder"] / "archivist_messages.tsv").exists(),
                 "missing": "There's no archive in this folder yet."}]},
            {"title": "Alerts", "items": [
                {"type": "toggle", "key": "finish_sound", "title": "Play a sound when a run finishes",
                 "text": "A different sound plays if something failed.",
                 "value": bool(cfg.get("finish_sound"))}]},
            {"title": "Shortcuts", "items": [
                {"type": "open", "key": "folder", "title": "Archive folder", "text": shown_path(paths["folder"]),
                 "ready": paths["folder"].is_dir(), "missing": "The folder is created on the first run."},
                {"type": "open", "key": "failures", "title": "Failures",
                 "text": "Anything that could not be saved, listed in failures.txt.",
                 "ready": paths["failures"].exists(), "missing": "Nothing has failed in this folder."}]},
            {"title": "Troubleshooting", "items": [
                {"type": "toggle", "key": "diagnostics", "title": "Write a diagnostics log",
                 "text": "Records what Archivist does, step by step.",
                 "value": bool(cfg.get("diagnostics"))},
                {"type": "open", "key": "log", "title": "Diagnostics log",
                 "text": "Saved as scriptData/archivist_debug.log in Nighty's scripts folder, not in the archive folder.",
                 "ready": paths["log"].exists(), "missing": "Turn on Write a diagnostics log to create it."}]},
            {"title": "Reset", "items": [
                {"type": "run", "key": "forget_skipped", "title": "Forget skipped channels",
                 "text": "Every channel is included again in Choose channels.", "button": "Forget",
                 "ready": any(cfg.get("skipped", {}).values()), "missing": nothing},
                {"type": "run", "key": "forget_history", "title": "Clear Archive history",
                 "text": "Empties the list of folders. Nothing is deleted from your PC.",
                 "button": "Clear", "ready": bool(cfg.get("folders")), "missing": nothing}]}]

    def folder_word(folder):
        if Path(folder) == DEFAULT_OUT:
            return "the default folder"
        return "the %s folder" % (Path(folder).name or shown_path(folder))

    def on_settings(*args, **extra):
        open_panel({"kind": "settings", "sections": settings_sections(),
                    "replace": extra.get("replace"), "notice": extra.get("notice")}, settings_result)

    def rebuild_messages():
        folder = out_root()
        if not idle():
            return False, "Wait for the archive to finish first."
        if not (folder / "archivist_messages.tsv").exists():
            return False, "There's no archive in this folder yet."
        try:
            store = Store(folder, bool(cfg.get("raw_output")), write=False).open()
            store.local_times = bool(cfg.get("local_times"))
            with store.lock:
                store._render_messages()
        except Exception as exc:
            dlog("rebuild failed\n%s" % traceback.format_exc())
            return False, "Could not rebuild it: %s" % exc
        return True, "messages.txt rebuilt with %s times." % (
            "local" if cfg.get("local_times") else "UTC")

    DISCORD_LOOKS = {
        "ash": {"bg": "#313338", "side": "#2b2d31", "deep": "#1e1f22", "line": "rgba(255, 255, 255, 0.06)",
                "text": "#dbdee1", "muted": "#949ba4", "bright": "#f2f3f5", "link": "#00a8fc",
                "hover": "rgba(255, 255, 255, 0.05)", "on": "rgba(255, 255, 255, 0.09)", "chip": "#3a3c43",
                "code": "#1e1f22", "scroll": "#1a1b1e"},
        "dark": {"bg": "#1a1a1e", "side": "#121214", "deep": "#0b0b0d", "line": "rgba(255, 255, 255, 0.06)",
                 "text": "#efeff2", "muted": "#94959c", "bright": "#fbfbfb", "link": "#00a8fc",
                 "hover": "rgba(255, 255, 255, 0.06)", "on": "rgba(255, 255, 255, 0.1)", "chip": "#29292d",
                 "code": "#0f0f11", "scroll": "#2a2a2f"},
        "onyx": {"bg": "#070709", "side": "#000000", "deep": "#121215", "line": "rgba(255, 255, 255, 0.07)",
                 "text": "#dbdee1", "muted": "#8e8f96", "bright": "#ffffff", "link": "#00a8fc",
                 "hover": "rgba(255, 255, 255, 0.04)", "on": "rgba(255, 255, 255, 0.09)", "chip": "#151518",
                 "code": "#101013", "scroll": "#232327"},
        "light": {"bg": "#ffffff", "side": "#f2f3f5", "deep": "#e3e5e8", "line": "rgba(6, 6, 7, 0.08)",
                  "text": "#313338", "muted": "#5c5e66", "bright": "#060607", "link": "#006ce7",
                  "hover": "rgba(6, 6, 7, 0.04)", "on": "rgba(6, 6, 7, 0.08)", "chip": "#f2f3f5",
                  "code": "#ebedef", "scroll": "#c4c9ce"}}
    DISCORD_THEMES = {1: "ash", 2: "light", 3: "dark", 4: "onyx"}

    def discord_theme():
        found = {"base": "ash"}
        try:
            appearance = bot.settings.settings.appearance
            found["base"] = DISCORD_THEMES.get(int(appearance.theme), "ash")
            if appearance.HasField("client_theme_settings"):
                look = appearance.client_theme_settings
                if look.HasField("custom_user_theme_settings"):
                    custom = look.custom_user_theme_settings
                    colors = []
                    for value in list(custom.colors)[:5]:
                        hit = re.match(r"^#?([0-9a-fA-F]{6})$", str(value).strip())
                        if hit:
                            colors.append("#" + hit.group(1).lower())
                    if colors:
                        stops = [max(0.0, min(100.0, float(v))) for v in list(custom.gradient_color_stops)]
                        found["gradient"] = {"colors": colors, "stops": stops[:len(colors)],
                                             "angle": int(custom.gradient_angle) % 360,
                                             "mix": max(0, min(100, int(custom.base_mix)))}
                if look.HasField("background_gradient_preset_id"):
                    found["preset"] = int(look.background_gradient_preset_id.value)
        except Exception:
            dlog("could not read the Discord theme\n%s" % traceback.format_exc())
        return found

    def theme_css(found):
        base = DISCORD_LOOKS.get(found.get("base"), DISCORD_LOOKS["ash"])
        values = dict(base)
        gradient = found.get("gradient")
        if gradient:
            colors = list(gradient["colors"])
            stops = list(gradient["stops"])
            if len(stops) != len(colors):
                stops = [i * 100.0 / max(1, len(colors) - 1) for i in range(len(colors))]
            if len(colors) == 1:
                colors, stops = colors * 2, [0.0, 100.0]
            values["page"] = "linear-gradient(%ddeg, %s)" % (gradient["angle"], ", ".join(
                "%s %.0f%%" % (c, s) for c, s in zip(colors, stops)))
            strength = gradient["mix"] / 100.0 if gradient["mix"] else 0.75
            strength = max(0.35, min(0.92, strength))
            for key, extra in (("bg", 0.0), ("side", 0.08), ("deep", 0.16)):
                code = base[key].lstrip("#")
                values[key] = "rgba(%d, %d, %d, %.2f)" % (int(code[0:2], 16), int(code[2:4], 16),
                                                          int(code[4:6], 16), min(0.96, strength + extra))
            values["accent"] = gradient["colors"][0]
        return ":root{%s}" % ";".join("--%s:%s" % (k, v) for k, v in sorted(values.items()))

    EMBED_KEEP = ("type", "url", "title", "description", "color", "timestamp")
    EMBED_PARTS = {"author": ("name", "url", "icon_url"), "provider": ("name",),
                   "footer": ("text", "icon_url"), "image": ("url", "proxy_url"),
                   "thumbnail": ("url", "proxy_url"), "video": ("url", "proxy_url")}

    def asset_link(asset, size=128):
        if asset is None:
            return ""
        if isinstance(asset, str):
            return asset
        try:
            return str(asset.with_size(size).url)
        except Exception:
            return str(getattr(asset, "url", "") or "")

    def hex_color(value):
        try:
            number = int(getattr(value, "value", value) or 0)
        except Exception:
            return ""
        return "#%06x" % number if 0 < number <= 0xFFFFFF else ""

    def cached_channel(cid):
        try:
            number = int(cid) if cid else 0
        except (TypeError, ValueError):
            return None
        if not number:
            return None
        try:
            found = bot.get_channel(number)
        except Exception:
            found = None
        if found is None:
            found = THREAD_CACHE.get(number)
        if found is None:
            for threads in list(archived_cache.values()):
                for thread in threads:
                    if int(getattr(thread, "id", 0) or 0) == number:
                        return thread
        return found

    def find_guild(gid):
        getter = getattr(bot, "get_guild", None)
        try:
            if callable(getter) and str(gid).isdigit():
                found = getter(int(gid))
                if found is not None:
                    return found
            for guild in list(getattr(bot, "guilds", None) or []):
                if str(getattr(guild, "id", "")) == str(gid):
                    return guild
        except Exception:
            pass
        return None

    def guild_named(name):
        if not name:
            return None
        try:
            hits = [g for g in list(getattr(bot, "guilds", None) or []) if str(getattr(g, "name", "")) == name]
        except Exception:
            return None
        return hits[0] if len(hits) == 1 else None

    def tag_rows(thread):
        rows = []
        try:
            for tag in list(getattr(thread, "applied_tags", None) or [])[:5]:
                emoji = getattr(tag, "emoji", None)
                mark = str(getattr(emoji, "id", None) or getattr(emoji, "name", "") or "") if emoji is not None else ""
                rows.append([str(getattr(tag, "name", "") or ""), mark])
        except Exception:
            return []
        return rows

    def channel_home(channel):
        guild = getattr(channel, "guild", None)
        if guild is None:
            return None
        kind = page_kind(channel)
        gid = str(getattr(guild, "id", "") or "")
        if kind != "thread":
            return [gid, "", kind]
        parent = getattr(channel, "parent_id", None) or getattr(getattr(channel, "parent", None), "id", None)
        return [gid, str(parent or ""), kind, str(getattr(channel, "owner_id", "") or ""), tag_rows(channel)]

    def home_of(homes, cid):
        home = homes.get(cid) if cid else None
        return home if isinstance(home, list) and len(home) >= 3 else None

    def channel_guild(cid, known, homes):
        channel = cached_channel(cid)
        if channel is not None:
            return getattr(channel, "guild", None)
        home = home_of(homes, cid)
        if home and home[0]:
            guild = find_guild(home[0])
            if guild is not None:
                return guild
        row = known.get(cid)
        if isinstance(row, list) and len(row) > 2 and str(row[2]) == "guild":
            return guild_named(str(row[1] or ""))
        return None

    def cached_user(uid):
        getter = getattr(bot, "get_user", None)
        try:
            return getter(int(uid)) if callable(getter) and str(uid).isdigit() else None
        except Exception:
            return None

    def page_kind(channel):
        kind = getattr(channel, "type", None)
        return PAGE_KINDS.get(str(getattr(kind, "name", kind) or "").lower(), "text")

    def safe_order(channel):
        if channel is None:
            return (0, 0, 0, 0)
        try:
            return tuple(int(v or 0) for v in channel_order(channel))
        except Exception:
            return (0, 0, 0, 0)

    def not_default(role):
        check = getattr(role, "is_default", None)
        try:
            return not (callable(check) and check())
        except Exception:
            return True

    def member_card(member):
        try:
            roles = [str(role.id) for role in list(getattr(member, "roles", None) or []) if not_default(role)]
        except Exception:
            roles = []
        joined = getattr(member, "joined_at", None)
        return [str(getattr(member, "nick", None) or ""), asset_link(getattr(member, "guild_avatar", None)),
                roles, joined.isoformat() if hasattr(joined, "isoformat") else "",
                asset_link(getattr(member, "guild_banner", None), 512)]

    def role_rows(guild):
        rows = {}
        try:
            for role in list(getattr(guild, "roles", None) or []):
                if not_default(role):
                    rows[str(role.id)] = [str(getattr(role, "name", "") or ""),
                                          hex_color(getattr(role, "color", 0)),
                                          int(getattr(role, "position", 0) or 0),
                                          asset_link(getattr(role, "display_icon", None), 32),
                                          hex_color(getattr(role, "secondary_color", None))]
        except Exception:
            dlog("could not read roles for the web page\n%s" % traceback.format_exc())
        return rows

    def page_layout(channels, known, face_of, homes=None):
        rank = guild_rank()
        homes = homes or {}
        places, home_rows, guilds, seen = {}, [], {}, {}
        for index, group in enumerate(channels):
            channel = cached_channel(group["id"])
            row = known.get(group["id"]) if group["id"] else None
            stored = str(row[2]) if row and len(row) > 2 else ""
            home = home_of(homes, group["id"])
            guild = getattr(channel, "guild", None) if channel is not None else None
            if channel is None and group["id"]:
                guild = channel_guild(group["id"], known, homes)
            current = getattr(channel, "name", None) if channel is not None else None
            if guild is None and (channel is not None or stored in ("dm", "group") or not group["server"]):
                kind = page_kind(channel) if channel is not None else ""
                if kind not in ("dm", "group"):
                    kind = "group" if stored == "group" else "dm"
                group["kind"] = kind
                if group["name"].startswith("@"):
                    group["name"] = group["name"][1:]
                icon = ""
                if channel is not None:
                    icon = asset_link(getattr(channel, "icon", None)) if kind == "group" \
                        else face_of(getattr(channel, "recipient", None))
                if icon:
                    group["icon"] = icon
                last = group["msgs"][-1][3] if group["msgs"] else "0"
                home_rows.append((int(last) if last.isdigit() else 0, index))
                continue
            if guild is not None:
                gid = str(getattr(guild, "id", ""))
                guilds[gid] = guild
            else:
                gid = "s:" + group["server"]
            place = places.get(gid)
            if place is None:
                place = places[gid] = {
                    "id": gid, "cats": {}, "guild": guild,
                    "name": str(getattr(guild, "name", "") or group["server"]) if guild is not None else group["server"],
                    "icon": asset_link(getattr(guild, "icon", None)) if guild is not None else ""}
            seen.setdefault(gid, set()).update(m[1] for m in group["msgs"])
            if current:
                group["name"] = str(current)
            elif group["name"].startswith("#"):
                group["name"] = group["name"][1:]
            if channel is not None:
                kind = page_kind(channel)
            else:
                kind = home[2] if home and home[2] in PAGE_KINDS.values() else "text"
            group["kind"] = kind
            top = channel
            if kind == "thread":
                parent_id = ""
                if channel is not None:
                    parent_id = getattr(channel, "parent_id", None) or getattr(getattr(channel, "parent", None), "id", None)
                    top = getattr(channel, "parent", None) or cached_channel(parent_id)
                    owner, tags = str(getattr(channel, "owner_id", "") or ""), tag_rows(channel)
                else:
                    top = cached_channel(home[1])
                    owner = str(home[3] or "") if len(home) > 3 else ""
                    tags = home[4] if len(home) > 4 and isinstance(home[4], list) else []
                if not tags and home and len(home) > 4 and isinstance(home[4], list):
                    tags = home[4]
                if owner:
                    group["op"] = owner
                if tags:
                    group["tags"] = tags
            elif channel is not None:
                topic = str(getattr(channel, "topic", "") or "").strip()
                if topic:
                    group["topic"] = topic[:300]
            category = getattr(top, "category", None) if top is not None else None
            if top is None and guild is not None:
                cat_id, cat_name, cat_pos = "?", "Other archived channels", 10 ** 9
            else:
                cat_id = str(getattr(category, "id", "") or "") if category is not None else ""
                cat_name = str(getattr(category, "name", "") or "") if category is not None else ""
                cat_pos = int(getattr(category, "position", 0) or 0) if category is not None else -1
            cat = place["cats"].get(cat_id)
            if cat is None:
                cat = place["cats"][cat_id] = {"id": cat_id, "tops": {}, "name": cat_name, "pos": cat_pos}
            if kind == "thread" and top is not None and top is not channel:
                entry = cat["tops"].setdefault(str(getattr(top, "id", "")), {
                    "index": -1, "label": str(getattr(top, "name", "") or ""), "kind": page_kind(top),
                    "sort": safe_order(top), "threads": []})
                entry["threads"].append(index)
                if entry["kind"] == "forum":
                    group["post"] = 1
            else:
                entry = cat["tops"].setdefault(group["id"] or "n:" + group["name"], {
                    "index": -1, "label": "", "kind": kind, "sort": safe_order(channel), "threads": []})
                entry.update(index=index, label=group["name"], kind=kind)

        def place_key(place):
            guild = place["guild"]
            if guild is None:
                return (2, 0, place["name"].lower())
            gid = int(getattr(guild, "id", 0) or 0)
            return (0, rank[gid], "") if gid in rank else (1, 0, place["name"].lower())

        servers = []
        if home_rows:
            home_rows.sort(reverse=True)
            servers.append({"id": "@me", "name": "Direct Messages", "icon": "", "home": 1, "groups": [
                {"id": "", "name": "", "items": [[i, channels[i]["name"], channels[i]["kind"], 0] for _, i in home_rows]}]})
        for place in sorted(places.values(), key=place_key):
            groups = []
            for cat in sorted(place["cats"].values(),
                              key=lambda c: (c["pos"], int(c["id"]) if c["id"].isdigit() else 0)):
                items = []
                for entry in sorted(cat["tops"].values(), key=lambda e: (e["sort"], e["label"].lower())):
                    items.append([entry["index"], entry["label"], entry["kind"], 0])
                    for t in sorted(entry["threads"], key=lambda i: int(channels[i]["id"] or 0)):
                        items.append([t, channels[t]["name"], "thread", 1])
                groups.append({"id": cat["id"], "name": cat["name"], "items": items})
            servers.append({"id": place["id"], "name": place["name"], "icon": place["icon"], "groups": groups})
        return servers, guilds, seen

    def thread_gaps(folder):
        store = Store(folder, False, write=False).open()
        homes = store.state.get("homes") or {}
        gaps = {}
        for cid, row in (store.state.get("channels") or {}).items():
            if not isinstance(row, list) or len(row) < 3 or str(row[2]) != "guild" or not str(cid).isdigit():
                continue
            if home_of(homes, cid) or int(cid) in THREADS_ASKED or cached_channel(cid) is not None:
                continue
            guild = guild_named(str(row[1] or ""))
            if guild is not None:
                gaps.setdefault(guild, set()).add(int(cid))
        return gaps

    def save_homes(folder, found):
        store = Store(folder, False, write=False).open()
        with store.lock:
            if not idle():
                return False
            store.state.setdefault("homes", {}).update(found)
            store._write_atomic(store._state_file(), store.state)
        return True

    def blocked_by_discord(exc):
        lowered = str(exc).lower()
        return is_rate_limit(exc) or "cloudflare" in lowered or "1015" in lowered

    async def ask_threads(folder, announce=False):
        try:
            gaps = await run_in_thread(thread_gaps, folder)
        except Exception:
            dlog("thread lookup for the web page failed\n%s" % traceback.format_exc())
            return 0
        total = sum(len(v) for v in gaps.values())
        if not total:
            return 0
        if announce:
            notify(SCRIPT, "Finding where %s belong first." % count_of(total, "thread"), "INFO")
        found, asks, blocked = {}, 0, False
        for guild, wanted in gaps.items():
            gid = str(getattr(guild, "id", "") or "")
            THREADS_ASKED.update(wanted)
            left = set(wanted)
            forums = [c for c in thread_parents(guild) if page_kind(c) == "forum"]
            for parent in forums[:THREAD_LISTS]:
                if not left or blocked or stale():
                    break
                if asks:
                    await asyncio.sleep(1.0)
                asks += 1
                listed = 0
                try:
                    async for thread in parent.archived_threads(limit=None):
                        listed += 1
                        tid = int(getattr(thread, "id", 0) or 0)
                        if tid:
                            THREAD_CACHE[tid] = thread
                        if tid in left:
                            left.discard(tid)
                            found[str(tid)] = channel_home(thread) or [gid, str(getattr(parent, "id", "")), "thread"]
                        if not left or listed >= THREAD_SCAN:
                            break
                except Exception as exc:
                    dlog("listing posts of %s for the web page failed: %r" % (getattr(parent, "id", "?"), exc))
                    blocked = blocked_by_discord(exc)
            fetch = getattr(bot, "fetch_channel", None)
            for tid in sorted(left)[:THREAD_FETCHES]:
                if blocked or stale() or not callable(fetch):
                    break
                await asyncio.sleep(FIND_PAUSE)
                asks += 1
                try:
                    thread = await asyncio.wait_for(fetch(tid), 15)
                except Exception as exc:
                    if status_of(exc) == 404:
                        found[str(tid)] = [gid, "", "gone"]
                    else:
                        dlog("looking up channel %s for the web page failed: %r" % (tid, exc))
                        blocked = blocked_by_discord(exc)
                    continue
                THREAD_CACHE[tid] = thread
                home = channel_home(thread)
                if home:
                    found[str(tid)] = home
        if found:
            try:
                await run_in_thread(save_homes, folder, found)
            except Exception:
                dlog("could not remember thread places\n%s" % traceback.format_exc())
        dlog("web page thread lookups: %d requests, %d of %d placed" % (
            asks, sum(1 for v in found.values() if v[2] != "gone"), total))
        return asks

    def text_peek(path):
        try:
            with open(str(path), "rb") as handle:
                blob = handle.read(PEEK_BYTES + 1)
        except OSError:
            return ""
        if not blob or b"\x00" in blob:
            return ""
        lines = blob[:PEEK_BYTES].decode("utf-8", "replace").replace("\r\n", "\n").replace("\r", "\n").split("\n")
        if len(blob) > PEEK_BYTES and len(lines) > 1:
            lines = lines[:-1]
        return "\n".join(lines[:PEEK_LINES]).rstrip()

    def page_wanted(folder):
        folder = Path(folder)
        store = Store(folder, False, write=False).open()
        name_ids = {}
        for row in (store.state.get("authors") or {}).values():
            if isinstance(row, list) and len(row) >= 5 and str(row[4]).isdigit():
                name_ids.setdefault(str(row[0]), int(row[4]))
        guild_of, wanted = {}, {}
        known, homes = store.state.get("channels") or {}, store.state.get("homes") or {}
        with open(str(folder / "archivist_messages.tsv"), "r", encoding="utf-8", errors="replace") as handle:
            for line in handle:
                parts = line.rstrip("\n").split("\t")
                if len(parts) != 9 or not parts[8]:
                    continue
                if parts[8] not in guild_of:
                    guild_of[parts[8]] = channel_guild(parts[8], known, homes)
                guild = guild_of[parts[8]]
                aid = name_ids.get(parts[2])
                if guild is not None and aid:
                    wanted.setdefault(guild, set()).add(aid)
        return wanted

    async def ask_members(folder):
        try:
            wanted = await run_in_thread(page_wanted, folder)
        except Exception:
            dlog("member lookup for the web page failed\n%s" % traceback.format_exc())
            return 0
        asks = 0
        for guild, people in wanted.items():
            query = getattr(guild, "query_members", None)
            getter = getattr(guild, "get_member", None)
            if not callable(query) or not callable(getter):
                continue
            gid = int(getattr(guild, "id", 0) or 0)
            missing = sorted(p for p in people if (gid, p) not in MEMBERS_ASKED and getter(p) is None)
            for start in range(0, len(missing), 100):
                if asks >= MEMBER_ASKS or stale():
                    return asks
                chunk = missing[start:start + 100]
                MEMBERS_ASKED.update((gid, p) for p in chunk)
                if asks:
                    await asyncio.sleep(1.0)
                asks += 1
                try:
                    await asyncio.wait_for(query(user_ids=chunk, limit=100, presences=False, cache=True), 20)
                except Exception as exc:
                    dlog("member lookup in %s failed: %r" % (gid, exc))
        if asks:
            dlog("web page member lookups: %d" % asks)
        return asks

    def slim_embed(payload):
        kept = dict((k, payload[k]) for k in EMBED_KEEP if payload.get(k) not in (None, ""))
        for part, keys in EMBED_PARTS.items():
            value = payload.get(part)
            if isinstance(value, dict):
                small = dict((k, value[k]) for k in keys if value.get(k))
                if small:
                    kept[part] = small
        fields = payload.get("fields")
        if isinstance(fields, list):
            kept["fields"] = [{"name": str(f.get("name", "")), "value": str(f.get("value", "")),
                               "inline": bool(f.get("inline"))} for f in fields if isinstance(f, dict)]
        return kept

    def webpage_rows(folder, name, keep=None, at=0):
        path = Path(folder) / "readable" / ("%s.txt" % name)
        if not path.exists():
            return
        with open(str(path), "r", encoding="utf-8", errors="replace") as handle:
            next(handle, None)
            for line in handle:
                if not line.endswith("\n"):
                    continue
                bits = line.rstrip("\n").split("\t")
                if keep is None or (len(bits) > at and bits[at] in keep):
                    yield bits

    def page_shares(sizes, budget):
        share, left = {}, budget
        waiting = sorted(sizes, key=lambda k: sizes[k])
        for index, key in enumerate(waiting):
            fair = left // (len(waiting) - index)
            if sizes[key] <= fair:
                share[key] = sizes[key]
                left -= sizes[key]
                continue
            for rest in waiting[index:]:
                share[rest] = max(1, fair)
            break
        return share

    def newest_rows(rows, limit):
        best = {}
        for parts in rows:
            kept = best.get(parts[6])
            if kept is None or len(parts) > len(kept):
                best[parts[6]] = parts
        ordered = sorted(best.values(), key=lambda p: int(p[6]) if p[6].isdigit() else 0, reverse=True)
        return ordered[:limit]

    def message_lines(work):
        with open(str(work), "r", encoding="utf-8", errors="replace") as handle:
            for line in handle:
                if not line.endswith("\n"):
                    continue
                parts = line.rstrip("\n").split("\t")
                if len(parts) in (8, 9):
                    yield (parts[8] if len(parts) == 9 and parts[8] else parts[1]), parts

    def webpage_data(folder):
        folder = Path(folder)
        work = folder / "archivist_messages.tsv"
        if not work.exists():
            return None
        store = Store(folder, False, write=False).open()
        sizes = {}
        for key, parts in message_lines(work):
            sizes[key] = sizes.get(key, 0) + 1
        if not sizes:
            return None
        share = page_shares(sizes, PAGE_MESSAGES)
        found, capped = {}, {}
        for key, parts in message_lines(work):
            limit = share[key]
            if limit >= sizes[key]:
                kept = found.get(parts[6])
                if kept is None or len(parts) > len(kept):
                    found[parts[6]] = parts
                continue
            bucket = capped.setdefault(key, [])
            bucket.append(parts)
            if len(bucket) >= 2 * limit + 1000:
                bucket[:] = newest_rows(bucket, limit)
        older = {}
        for key, bucket in capped.items():
            kept_rows = newest_rows(bucket, share[key])
            older[key] = max(0, sizes[key] - len(kept_rows))
            for parts in kept_rows:
                found.setdefault(parts[6], parts)
        capped = None
        if not found:
            return None
        rows = list(found.values())
        recovered = store._layout_text(set(r[6] for r in rows if not r[5]))
        listing = {}
        for sub_dir in ("attachments", "avatars", "emojis"):
            try:
                listing[sub_dir] = set(os.listdir(str(folder / sub_dir)))
            except OSError:
                listing[sub_dir] = set()
        by_file_id = {}
        for name in listing["attachments"]:
            head = name.split("_", 1)[0]
            if head.isdigit():
                by_file_id.setdefault(head, name)
        avatar_of = {}
        for name in listing["avatars"]:
            avatar_of.setdefault(name.rsplit(".", 1)[0], name)

        def face_of(user):
            if user is None:
                return ""
            uid = str(getattr(user, "id", "") or "")
            if uid in avatar_of:
                return "avatars/" + avatar_of[uid]
            return asset_link(getattr(user, "display_avatar", None))

        sticker_files, sticker_names = {}, {}
        try:
            for name in os.listdir(str(folder / "stickers")):
                stem, _, ext = name.rpartition(".")
                sid, _, called = stem.partition("_")
                if sid.isdigit():
                    sticker_files[sid] = "stickers/" + name
                    if called:
                        sticker_names.setdefault(called, [sid, ext.lower()])
        except OSError:
            pass
        for bits in webpage_rows(folder, "stickers"):
            if len(bits) >= 4 and bits[3].isdigit():
                sticker_names.setdefault(bits[0], [bits[3], (bits[1] or "png").lower()])

        def sticker_view(name, sid, shape):
            if not sid and name in sticker_names:
                sid, shape = sticker_names[name]
            if sid in sticker_files:
                where = sticker_files[sid]
                return [name, where, where.rsplit(".", 1)[-1].lower()]
            if not sid:
                return [name, "", ""]
            if shape in ("json", "3", "lottie"):
                return [name, "", "json"]
            ext = "gif" if shape in ("gif", "4") else "png"
            return [name, STICKER_CDN % (sid, ext), ext]

        stuck = {}
        raw_path = folder / "raw" / "discord.jsonl"
        if raw_path.exists():
            try:
                with open(str(raw_path), "rb") as handle:
                    for line in handle:
                        if b'"sticker_items"' not in line:
                            continue
                        try:
                            item = json.loads(line.decode("utf-8", "replace"))
                        except ValueError:
                            continue
                        items = item.get("sticker_items") if isinstance(item, dict) else None
                        if items and str(item.get("id")) in found:
                            stuck[str(item.get("id"))] = [
                                sticker_view(str(s.get("name") or "sticker"), str(s.get("id") or ""),
                                             str(s.get("format_type") or "")) for s in items if isinstance(s, dict)]
            except OSError:
                pass

        def local(sub_dir, path):
            base = os.path.basename(str(path or "").replace("\\", "/"))
            return "%s/%s" % (sub_dir, base) if base and base in listing[sub_dir] else ""

        files, budget = {}, PEEK_BUDGET
        for bits in webpage_rows(folder, "attachments", found, 5):
            if len(bits) < 6:
                continue
            name, size, kind, path, url, mid = bits[:6]
            where = local("attachments", path)
            if not where:
                hit = re.search(r"/attachments/\d+/(\d+)/", url)
                if hit and hit.group(1) in by_file_id:
                    where = "attachments/" + by_file_id[hit.group(1)]
            entry = [name, where or url, kind, int(size) if size.isdigit() else 0]
            if where and budget > 0 and name.lower().endswith(TEXT_FILES):
                peek = text_peek(folder / where)
                if peek:
                    entry.append(peek)
                    budget -= len(peek)
            files.setdefault(mid, []).append(entry)
        embeds = {}
        for bits in webpage_rows(folder, "embeds", found, 0):
            if len(bits) < 2:
                continue
            try:
                payload = json.loads(bits[1])
            except ValueError:
                continue
            if isinstance(payload, dict):
                embeds.setdefault(bits[0], []).append(slim_embed(payload))
        reacts = {}
        for bits in webpage_rows(folder, "reactions", found, 2):
            if len(bits) >= 3:
                reacts.setdefault(bits[2], []).append([bits[0], bits[1]])
        authors, ids, name_ids = {}, {}, {}
        for row in (store.state.get("authors") or {}).values():
            if not isinstance(row, list) or len(row) < 5:
                continue
            name, shown, aid = str(row[0]), str(row[1] or row[0]), str(row[4])
            avatar = local("avatars", row[6] if len(row) > 6 else "")
            if not avatar and aid in avatar_of:
                avatar = "avatars/" + avatar_of[aid]
            if not avatar and len(row) > 5:
                avatar = str(row[5] or "")
            user = cached_user(aid)
            authors.setdefault(name, [shown, avatar, 1 if str(row[2]) in ("1", "True", "true") else 0, aid,
                                      int(row[3]) if str(row[3]).isdigit() else 0,
                                      asset_link(getattr(user, "banner", None), 512),
                                      hex_color(getattr(user, "accent_color", None))])
            ids.setdefault(aid, name)
            name_ids.setdefault(name, aid)
        emojis, emoji_names = {}, {}
        for row in (store.state.get("emojis") or {}).values():
            if not isinstance(row, list) or len(row) < 5:
                continue
            where = local("emojis", row[3]) or (str(row[6] or "") if len(row) > 6 else "")
            if where:
                emojis[str(row[4])] = where
                emoji_names.setdefault(str(row[0]), where)
        known = store.state.get("channels") or {}
        groups, order = {}, []
        for parts in rows:
            cid = parts[8] if len(parts) == 9 and parts[8] else ""
            key = cid or parts[1]
            group = groups.get(key)
            if group is None:
                row = known.get(cid) if cid else None
                group = groups[key] = {"id": cid, "name": str(row[0]) if row else parts[1],
                                       "server": str(row[1] or "") if row else "", "msgs": []}
                if older.get(key):
                    group["older"] = older[key]
                order.append(key)
            mid = parts[6]
            content = parts[5] or recovered.get(mid, "")
            stickers = stuck.get(mid)
            if not stickers and content.startswith("[sticker] "):
                stickers = [sticker_view(n.strip(), "", "") for n in content[10:].split(", ") if n.strip()]
            group["msgs"].append([parts[0], parts[2], content, mid, parts[3],
                                  1 if parts[4] else 0, files.get(mid) or 0, embeds.get(mid) or 0, 0,
                                  reacts.get(mid) or 0, stickers or 0])
        channels = [groups[k] for k in order]
        for group in channels:
            group["msgs"].sort(key=lambda m: (m[0], int(m[3]) if m[3].isdigit() else 0))
        channels.sort(key=lambda g: (0 if g["server"] else 1, g["server"].lower(), g["name"].lower()))
        servers, guilds, seen = page_layout(channels, known, face_of, store.state.get("homes") or {})
        members, roles = {}, {}
        for gid, guild in guilds.items():
            rows = role_rows(guild)
            if rows:
                roles[gid] = rows
            getter = getattr(guild, "get_member", None)
            if not callable(getter):
                continue
            cards = {}
            for name in seen.get(gid, ()):
                aid = name_ids.get(name)
                if not aid or not aid.isdigit():
                    continue
                try:
                    member = getter(int(aid))
                except Exception:
                    member = None
                if member is not None:
                    cards[name] = member_card(member)
            if cards:
                members[gid] = cards
        total = sum(len(g["msgs"]) for g in channels)
        everything = total + sum(older.values())
        shown = (count_of(total, "message") if total >= everything else
                 "Newest %s of %s" % (fmt_int(total), count_of(everything, "message")))
        title = "%s archive" % ("Archivist" if folder == DEFAULT_OUT else (folder.name or "Archivist"))
        return {"title": title, "channels": channels, "servers": servers, "authors": authors, "ids": ids,
                "members": members, "roles": roles, "emojis": emojis, "emojiNames": emoji_names,
                "made": "%s in %s, saved %s by Archivist %s" % (
                    shown, count_of(len(channels), "channel"),
                    when_text(datetime.now()), VERSION)}

    def build_webpage(folder):
        folder = Path(folder)
        with (threading.RLock() if busy_with(folder) else folder_lock(folder)):
            data = webpage_data(folder)
            if data is None:
                return None
            blob = json.dumps(data, ensure_ascii=False, separators=(",", ":")).replace("</", "<\\/")
            title = data["title"].replace("&", "&amp;").replace("<", "&lt;").replace(">", "&gt;")
            look = discord_theme()
            page = (WEBPAGE_HTML.replace("__ARCHIVIST_TITLE__", title)
                    .replace("/*ARCHIVIST_THEME*/", theme_css(look)).replace("/*ARCHIVIST_DATA*/null", blob))
            target = folder / WEBPAGE
            write_replace(target, page)
            dlog("web page written: %s, %d channels, %d servers (%s), %d member profiles, %d role lists, Discord theme %s" % (
                target, len(data["channels"]), len(data["servers"]),
                ", ".join("%s %d" % (s["name"], sum(len(g["items"]) for g in s["groups"])) for s in data["servers"])[:300],
                sum(len(v) for v in data["members"].values()), len(data["roles"]), look))
            return target

    def page_problem(folder):
        if not (Path(folder) / "archivist_messages.tsv").exists():
            return "There's no archive in this folder yet."
        return None

    def make_webpage(folder=None):
        folder = Path(folder or out_root())
        problem = page_problem(folder)
        if problem:
            return False, problem
        try:
            target = build_webpage(folder)
        except Exception as exc:
            dlog("web page failed\n%s" % traceback.format_exc())
            return False, "Could not make it: %s" % exc
        if target is None:
            return False, "There are no messages to show yet."
        try:
            os.startfile(str(target))
        except Exception:
            return True, "archive.html is ready in %s." % folder_word(folder)
        return True, "archive.html is ready and opened in your browser."

    async def download_html(folder):
        try:
            await ask_threads(folder, True)
            await ask_members(folder)
            done, message = await run_in_thread(make_webpage, folder)
        except Exception:
            dlog("web page failed\n%s" % traceback.format_exc())
            done, message = False, "Could not make it, see archivist_debug.log."
        finally:
            WEB_BUSY["since"] = 0.0
        notify(SCRIPT, message, "SUCCESS" if done else "ERROR")

    def on_download_html(*args):
        start_html(out_root())

    def start_html(folder):
        problem = page_problem(folder)
        if problem:
            notify(SCRIPT, problem, "ERROR")
            return
        if time.monotonic() - WEB_BUSY["since"] < 900:
            notify(SCRIPT, "archive.html is already being made.", "INFO")
            return
        WEB_BUSY["since"] = time.monotonic()
        try:
            big = (Path(folder) / "archivist_messages.tsv").stat().st_size > 50 * 1024 * 1024
        except OSError:
            big = False
        if big:
            notify(SCRIPT, "Making the web page. Big archives take a minute or two.", "INFO")
        spawn(download_html(folder))

    def run_setting(key):
        if key == "rebuild":
            return rebuild_messages()
        if key == "forget_skipped":
            cfg["skipped"] = {}
            save_config()
            update_source_line()
            return True, "Every channel is included again."
        if key == "forget_history":
            cfg["folders"] = {}
            save_config()
            return True, "Archive history cleared. Your folders were not touched."
        return False, "That option isn't available."

    def on_settings_result(value=None, *args):
        result = json.loads(value or "{}")
        if not isinstance(result, dict):
            return
        action = result.get("action")
        key = str(result.get("key", ""))
        if action == "set" and key in ("raw_output", "local_times", "finish_sound", "diagnostics"):
            cfg[key] = bool(result.get("value"))
            if key == "diagnostics":
                debug_on["value"] = cfg[key]
                dlog("Diagnostics turned on in Archivist %s, writing to %s" % (VERSION, debug_file["path"]))
            save_config()
            return
        if action == "open":
            target = settings_paths().get(key)
            if target is not None and target.exists():
                os.startfile(str(target))
            return
        if action == "run":
            done, message = run_setting(key)
            on_settings(replace=result.get("hook"),
                        notice={"kind": "ok" if done else "error", "text": message})

    settings_result = guarded("settings result", on_settings_result)

    def on_guide(*args):
        open_panel({"kind": "guide", "sections": [{"title": title, "points": points}
                                                  for title, points in GUIDE]}, guide_result)

    guide_result = guarded("guide result", lambda value=None, *args: None)

    def on_estimate(*args):
        speed = expected_speed()
        seen = float(cfg.get("observed_rate") or 0.0)
        files = cfg.get("observed_files") or {}
        open_panel({"kind": "estimate", "speed": speed, "measured": bool(seen) and seen == speed,
                    "files_ratio": float(files.get("files_per_message") or 0.05),
                    "avatars_ratio": float(files.get("avatars_per_message") or 0.006),
                    "fps": float(files.get("files_per_second") or 25.0),
                    "files_on": bool(cfg.get("download_files")),
                    "avatars_on": bool(cfg.get("download_avatars"))}, estimate_result)

    estimate_result = guarded("estimate result", lambda value=None, *args: None)

    def on_clear(*args):
        if not idle():
            notify(SCRIPT, "Wait for the archive to finish first.", "ERROR")
            return
        folder = out_root()
        items = archive_items(folder)
        if not items:
            notify(SCRIPT, "There is no archive in this folder.", "INFO")
            return
        messages, size = archive_summary(folder, items)
        open_panel({"kind": "confirm", "title": "Clear this archive",
                    "text": "Move this folder's archive to the Recycle Bin? It holds %s and %s. "
                            "Files Archivist didn't create are left alone."
                            % (count_of(messages, "message"), fmt_bytes(size)),
                    "confirm": "Move to Recycle Bin", "danger": True}, clear_result)

    def on_clear_result(value=None, *args):
        result = json.loads(value or "{}")
        if isinstance(result, dict) and result.get("action") == "confirm":
            clear_archive()

    clear_result = guarded("clear result", on_clear_result)

    def clear_archive():
        if not idle():
            notify(SCRIPT, "Wait for the archive to finish first.", "ERROR")
            return
        folder = out_root()
        try:
            with folder_lock(folder):
                items = archive_items(folder)
                if items:
                    recycle(items)
        except Exception as exc:
            notify(SCRIPT, "Could not clear it: %s" % exc, "ERROR")
            dlog("clear failed\n%s" % traceback.format_exc())
            return
        note_folder(folder, size=0, messages=0)
        put(status_line, "content", "Ready.")
        put(detail_line, "content", "Nothing archived in this folder yet.")
        state["table_key"] = ""
        try:
            channel_table.rows = []
        except Exception:
            pass
        update_path_line()
        notify(SCRIPT, "Moved the archive to the Recycle Bin.", "SUCCESS")

    def begin(options, channels, description):
        job = Job(channels, options, description)
        state["job"] = job
        runtime["job"] = job
        put(status_line, "content", "Starting. %s" % description)
        put(detail_line, "content", "Opening the archive.")
        state["table_key"] = ""
        refresh_controls()
        if spawn(job.run()) is None:
            job.status = "failed"
            put(status_line, "content",
                "Could not start: no event loop. Restart Nighty.")
            refresh_controls()
            return
        dlog("job scheduled: %s" % description)

    def launch():
        job = state["job"]
        if job is not None and job.status in ACTIVE:
            notify(SCRIPT, "An archive is already running.", "ERROR")
            return
        typed_path = str(getattr(path_input, "value", "") or "").strip().strip('"')
        if typed_path != str(cfg.get("output_dir", "") or ""):
            if not apply_path(quiet=True):
                return
        store_source()
        store_rate()
        channels, description = update_source_line()
        if not channels:
            notify(SCRIPT, description, "ERROR")
            return
        if not any(cfg["content"].get(key) for key, _, _ in CONTENT_KEYS):
            notify(SCRIPT, "Nothing is switched on under Contents.", "ERROR")
            return
        options = build_options()
        options["whole_guilds"] = list(getattr(channels, "guilds", ()))
        options["skip"] = sorted(set(i for g in options["whole_guilds"]
                                     for i in skipped_for(g)))
        if options["rps"] > SAFE_CEILING_RPS and not state["rate_ok"]:
            show_confirm(True, options["rps"])
            notify(SCRIPT, "%.0f requests/sec needs confirming in step 3."
                   % options["rps"], "ERROR")
            return
        options["content_key"] = content_key(options)
        conflict = folder_conflict(options, channels)
        if conflict and not (state["start_over"]
                             or (state["add_ok"] and conflict != "people")):
            show_confirm(True, kind=conflict)
            notify(SCRIPT, "This folder already has an archive, see the warning.", "INFO")
            return
        options["start_over"] = bool(conflict) and state["start_over"]
        show_confirm(False)
        if state["rate_ok"] and options["rps"] > SAFE_CEILING_RPS:
            log("running above the safe rate at %.0f requests/sec after confirmation"
                % options["rps"], type_="ERROR")
        state["rate_ok"] = state["start_over"] = state["add_ok"] = False
        begin(options, channels, description)

    def on_start(*args):
        state["rate_ok"] = state["start_over"] = state["add_ok"] = False
        launch()

    def on_confirm(*args):
        if state["confirm"] == "clear":
            clear_archive()
            return
        state["rate_ok" if state["confirm"] == "rate" else "add_ok"] = True
        launch()

    def on_alt(*args):
        state["start_over"] = True
        launch()

    def on_decline(*args):
        show_confirm(False)
        state["rate_ok"] = state["start_over"] = state["add_ok"] = False
        if state["confirm"] != "rate":
            return
        put(profile_select, "selected_items", ["safe"])
        remember(profile_select)
        put(rps_input, "value", str(PROFILES["safe"]["rps"]))
        put(readers_input, "value", str(PROFILES["safe"]["readers"]))
        update_source_line()
        store_rate()

    def on_pause(*args):
        job = state["job"]
        if job is None:
            return
        job.pause_requested = not job.pause_requested
        notify(SCRIPT, "Paused." if job.pause_requested else "Resumed.",
               "INFO" if job.pause_requested else "SUCCESS")
        refresh_controls()
        refresh_progress(job)

    def on_stop(*args):
        job = state["job"]
        if job is None or job.status not in ACTIVE:
            return
        job.cancel = True
        job.pause_requested = False
        job.status = "stopping"
        notify(SCRIPT, "Stopping. Everything read so far is kept.", "INFO")
        refresh_controls()

    mode_select.onChange = guarded("mode", on_mode, mode_select)
    guild_select.onChange = guarded("guild", on_guild, guild_select)
    channel_select.onChange = guarded("channel", on_channel, channel_select)
    dm_select.onChange = guarded("conversation", on_dm, dm_select)
    people_input.onInput = guarded("people", on_people, people_input)
    reload_button.onClick = guarded("reload", on_reload)
    for key, _, _ in CONTENT_KEYS:
        content_toggles[key].onChange = guarded(
            "content.%s" % key, make_content_handler(key), content_toggles[key])
    files_toggle.onChange = guarded("download files", on_files, files_toggle)
    avatars_toggle.onChange = guarded("download avatars", on_avatars, avatars_toggle)
    live_toggle.onChange = guarded("live capture", on_live, live_toggle)
    profile_select.onChange = guarded("preset", on_profile, profile_select)
    rps_input.onInput = guarded("rps", on_rps, rps_input)
    readers_input.onInput = guarded("readers", on_readers, readers_input)
    limit_input.onInput = guarded("limit", on_limit, limit_input)
    confirm_button.onClick = guarded("confirm", on_confirm)
    decline_button.onClick = guarded("decline", on_decline)
    alt_button.onClick = guarded("start over", on_alt)
    path_input.onInput = guarded("path", on_path, path_input)
    apply_button.onClick = guarded("apply path", on_apply)
    reset_button.onClick = guarded("reset path", on_reset)
    clear_button.onClick = guarded("clear archive", on_clear)
    html_button.onClick = guarded("download html", on_download_html)
    picker_button.onClick = guarded("choose channels", on_choose)
    guide_button.onClick = guarded("how to use", on_guide)
    settings_button.onClick = guarded("settings", on_settings)
    history_button.onClick = guarded("archive history", on_history)
    estimate_button.onClick = guarded("estimate time", on_estimate)
    start_button.onClick = guarded("start", on_start)
    pause_button.onClick = guarded("pause", on_pause)
    stop_button.onClick = guarded("stop", on_stop)

    try:
        populate_lists()
    except Exception as exc:
        log("could not list servers or conversations yet: %s" % exc)
        dlog("populate_lists failed at boot\n%s" % traceback.format_exc())

    remember(mode_select)
    remember(profile_select)
    on_mode()
    show_custom_fields()
    update_path_line()
    refresh_controls()
    if (out_root() / "archivist_state.json").exists():
        note_folder(out_root())

    tab.render()
    register_route()
    style_tab()
    spawn(refresh_archive_line())
    try:
        callback_store.register(archivist_revive)
        threading.Thread(target=revive_watch, name="Archivist-watch", daemon=True).start()
    except Exception:
        dlog("reload watch failed\n%s" % traceback.format_exc())
    dlog("Archivist %s loaded, generation %d" % (VERSION, GENERATION))


archivist_script()
