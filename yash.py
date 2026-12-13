#!/usr/bin/env python3
"""
ADI 24/7 - Web Terminal + File Host + Live Python & Android .so Runner + 24/7 Hosting Platform

Features:
- 24/7 Process Supervisor: Auto-restarts crashed scripts, ZIP projects & .so modules with backoff.
- Boot Auto-Resume: Remembers running/default workloads in persistent disk & auto-starts them on server reboot.
- Active Keep-Alive Ping: Self-pings external Render URL + /healthz every 2.5 minutes to prevent idle sleep.
- Android .so Native Module Hosting: Runs standalone .so or ZIP projects containing .so via ExtensionFileLoader / ctypes.
- Multi-User Isolated Workspaces + Persistent Disk Support (DATA_DIR).
"""
import atexit
import hashlib
import hmac
import http.server
import json
import mimetypes
import os
import re
import secrets
import shlex
import shutil
import sqlite3
import subprocess
import sys
import threading
import time
import urllib.parse
import urllib.request
import uuid
import zipfile
from pathlib import Path

PORT = int(os.environ.get("PORT") or os.environ.get("YASH_PORT") or "1111")
IS_RENDER = bool(os.environ.get("RENDER") or os.environ.get("RENDER_SERVICE_ID"))
DIR = Path(__file__).parent.resolve()


def pick_data_dir():
    env_dir = os.environ.get("DATA_DIR", "").strip()
    if env_dir:
        d = Path(env_dir)
        d.mkdir(parents=True, exist_ok=True)
        return d
    if str(DIR).startswith(("/storage", "/sdcard")):
        d = Path.home() / "yash_data"
        d.mkdir(parents=True, exist_ok=True)
        return d
    return DIR


DATA = pick_data_dir()
ENTRY_NAMES = ["server.py", "app.py", "main.py", "run.py", "bot.py"]
NATIVE_EXTS = (".so",)
NATIVE_LOADER_NAME = "_adi_native_runner.py"
AUTH_DB = DATA / "yash_auth.sqlite3"
USERS_JSON = DATA / "users.json"
SESSIONS = {}
AUTH_LOCK = threading.RLock()
SESSION_COOKIE = "yash_session"
MAX_UPLOAD = 50 * 1024 * 1024
LOCAL_ADDRS = ("127.0.0.1", "::1", "::ffff:127.0.0.1")

ALLOW_REMOTE_EXEC = os.environ.get("ALLOW_REMOTE_EXEC", "1") == "1"
AUTO_RESTART_PROCS = os.environ.get("AUTO_RESTART_PROCS", "1") == "1"
KEEPALIVE_INTERVAL = max(30, int(os.environ.get("KEEPALIVE_INTERVAL", "150")))
REQUEST_CONTEXT = threading.local()
SERVER_START_TIME = time.time()


def workspace_root(user_id=None):
    uid = user_id if user_id is not None else getattr(REQUEST_CONTEXT, "user_id", None)
    if uid is None:
        return DATA / "unassigned_workspace"
    root = DATA / "users" / str(int(uid))
    (root / "yash_files").mkdir(parents=True, exist_ok=True)
    (root / "yash_projects").mkdir(parents=True, exist_ok=True)
    return root


class UserPath:
    """Path-like workspace location resolved separately for each request thread."""
    def __init__(self, relative): self.relative = relative
    def path(self): return workspace_root() / self.relative
    def __truediv__(self, other): return self.path() / other
    def __getattr__(self, name): return getattr(self.path(), name)
    def __str__(self): return str(self.path())
    def __fspath__(self): return os.fspath(self.path())


FILES_DIR = UserPath("yash_files")
PROJECTS_DIR = UserPath("yash_projects")
CONFIG_FILE = UserPath("yash_config.json")
PROCS = {}
PLOCK = threading.Lock()


# ---------- helpers ----------

def safe_name(raw):
    name = os.path.basename(urllib.parse.unquote(raw or "")).strip()
    if name in ("", ".", "..") or len(name) > 200:
        return None
    return name


def file_path(raw):
    name = safe_name(raw)
    return FILES_DIR / name if name else None


def unique_path(name):
    target = FILES_DIR / name
    stem, ext = os.path.splitext(name)
    i = 1
    while target.exists():
        target = FILES_DIR / f"{stem}_{i}{ext}"
        i += 1
    return target


_HIDDEN_FILE_NAMES = {".ds_store", "thumbs.db", "desktop.ini", ".localized", NATIVE_LOADER_NAME}
_HIDDEN_SUFFIXES = (".tmp", ".temp", ".part", ".partial", ".bak", ".swp", ".swo", "~")
_HIDDEN_DIR_NAMES = {"__pycache__", ".git", ".svn", ".hg", "__macosx"}


def is_display_file(path):
    name = path.name
    low = name.lower()
    if name.startswith(".") or low in _HIDDEN_FILE_NAMES:
        return False
    if low.endswith(_HIDDEN_SUFFIXES) or low.endswith((".pyc", ".pyo")):
        return False
    if not path.is_file():
        return False
    return True


def visible_unique_files(directory):
    seen = set()
    result = []
    try:
        candidates = sorted(directory.iterdir(), key=lambda p: p.name.casefold())
    except OSError:
        return result
    for path in candidates:
        try:
            if not is_display_file(path):
                continue
            digest = hashlib.sha256()
            with path.open("rb") as stream:
                for chunk in iter(lambda: stream.read(1024 * 1024), b""):
                    digest.update(chunk)
            fingerprint = (path.stat().st_size, digest.digest())
            if fingerprint in seen:
                continue
            seen.add(fingerprint)
            result.append(path)
        except (OSError, PermissionError):
            continue
    return result


# ---------- 24/7 Process Supervisor ----------

def _attach_stream_reader(entry):
    def _reader():
        fd = entry["proc"].stdout.fileno()
        buf = b""
        while True:
            try:
                chunk = os.read(fd, 4096)
            except OSError:
                break
            if not chunk:
                break
            buf += chunk
            *complete, buf = buf.split(b"\n")
            for raw in complete:
                entry["lines"].append(raw.decode("utf-8", "replace").rstrip("\r"))
                if len(entry["lines"]) > 2000:
                    entry["lines"] = entry["lines"][-1500:]
            entry["partial"] = buf.decode("utf-8", "replace")
        if buf:
            entry["lines"].append(buf.decode("utf-8", "replace"))
        entry["partial"] = ""
        entry["proc"].wait()
        code = entry["proc"].returncode
        entry["code"] = code

        if AUTO_RESTART_PROCS and not entry.get("stopped_by_user"):
            if code != 0 or entry.get("always_on", True):
                restarts = entry.get("restarts", 0)
                backoff = min(20, 2 + restarts)
                entry["restarts"] = restarts + 1
                entry["lines"].append(
                    f"[24/7 supervisor] Process exited (code={code}). Auto-restarting (#{entry['restarts']}) in {backoff}s..."
                )
                time.sleep(backoff)
                if not entry.get("stopped_by_user"):
                    try:
                        next_proc = subprocess.Popen(
                            entry["args"], cwd=entry["cwd"], env=entry["env"],
                            stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                            bufsize=0
                        )
                        entry["proc"] = next_proc
                        entry["code"] = None
                        _attach_stream_reader(entry)
                        return
                    except Exception as exc:
                        entry["lines"].append(f"[24/7 supervisor] Restart failed: {exc}")

        entry["done"] = True
        save_active_state(entry.get("owner_id"))

    threading.Thread(target=_reader, daemon=True).start()


def spawn(name, kind, args, cwd, env=None, owner_id=None, target_meta=None, always_on=True):
    uid = owner_id if owner_id is not None else getattr(REQUEST_CONTEXT, "user_id", None)
    run_env = env or dict(os.environ, PYTHONUNBUFFERED="1")
    proc = subprocess.Popen(
        args, cwd=str(cwd),
        env=run_env,
        stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
        bufsize=0
    )
    pid = uuid.uuid4().hex[:8]
    entry = {
        "pid": pid,
        "name": name,
        "kind": kind,
        "proc": proc,
        "args": list(args),
        "cwd": str(cwd),
        "env": run_env,
        "owner_id": uid,
        "lines": [],
        "partial": "",
        "done": False,
        "code": None,
        "stopped_by_user": False,
        "restarts": 0,
        "always_on": always_on,
        "started_at": int(time.time()),
        "meta": target_meta or {},
    }
    with PLOCK:
        PROCS[pid] = entry
    _attach_stream_reader(entry)
    save_active_state(uid)
    return pid


def owned_process(pid):
    e = PROCS.get(pid)
    uid = getattr(REQUEST_CONTEXT, "user_id", None)
    return e if e and e.get("owner_id") == uid else None


def kill_pid(pid):
    e = owned_process(pid)
    if not e or e["done"]:
        return False
    e["stopped_by_user"] = True
    e["always_on"] = False
    try:
        e["proc"].kill()
    except Exception:
        pass
    e["done"] = True
    save_active_state(e.get("owner_id"))
    return True


def kill_all_scripts():
    uid = getattr(REQUEST_CONTEXT, "user_id", None)
    count = sum(1 for pid, e in list(PROCS.items())
                if e.get("owner_id") == uid and e["kind"] == "script" and kill_pid(pid))
    save_active_state(uid)
    return count


def send_input(pid, text):
    e = owned_process(pid)
    if not e or e["done"]:
        return False
    try:
        e["proc"].stdin.write((text + "\n").encode("utf-8"))
        e["proc"].stdin.flush()
        return True
    except (BrokenPipeError, OSError, ValueError):
        return False


# ---------- Persistent 24/7 State & Default Workloads ----------

def _user_config_path(uid):
    return workspace_root(uid) / "yash_config.json"


def read_config(uid=None):
    cfg_path = _user_config_path(uid) if uid is not None else CONFIG_FILE.path()
    try:
        return json.loads(cfg_path.read_text(encoding="utf-8"))
    except (OSError, ValueError):
        return {}


def write_config(cfg, uid=None):
    cfg_path = _user_config_path(uid) if uid is not None else CONFIG_FILE.path()
    cfg_path.parent.mkdir(parents=True, exist_ok=True)
    cfg_path.write_text(json.dumps(cfg, ensure_ascii=False, indent=2), encoding="utf-8")


def save_active_state(uid=None):
    target_uid = uid if uid is not None else getattr(REQUEST_CONTEXT, "user_id", None)
    if target_uid is None:
        return
    with PLOCK:
        active = [
            e["meta"] for e in PROCS.values()
            if e.get("owner_id") == target_uid and not e.get("done") and not e.get("stopped_by_user") and e.get("meta")
        ]
    cfg = read_config(target_uid)
    cfg["active_247"] = active
    write_config(cfg, target_uid)


def get_default():
    d = read_config().get("default")
    if not isinstance(d, dict) or not d.get("name"):
        return None
    return d


def clear_default():
    cfg = read_config()
    cfg.pop("default", None)
    write_config(cfg)


def set_default(raw):
    name = safe_name(raw)
    if not name:
        return None, "Naam galat hai"
    if (name.endswith(".py") or name.lower().endswith(".so")) and (FILES_DIR / name).is_file():
        d = {"kind": "file", "name": name}
    elif (PROJECTS_DIR / name).is_dir():
        d = {"kind": "project", "name": name}
    elif name.lower().endswith(".zip") and (PROJECTS_DIR / Path(name).stem).is_dir():
        d = {"kind": "project", "name": Path(name).stem}
    else:
        return None, "Sirf saved .py / .so file ya zip project default ho sakti hai (pehle upload karein)"
    cfg = read_config()
    cfg["default"] = d
    write_config(cfg)
    return d, None


def start_default():
    d = get_default()
    if not d:
        return None, "Koi default set nahi hai"
    prefix = d["name"] + "/"
    uid = getattr(REQUEST_CONTEXT, "user_id", None)
    for e in PROCS.values():
        if (e.get("owner_id") == uid and not e["done"] and e["kind"] == "script"
                and (e["name"] == d["name"] or e["name"].startswith(prefix))):
            return {"pid": e["pid"], "name": e["name"], "already": True}, None
    if d["kind"] == "project":
        info, err = host_project(d["name"])
        if info:
            info["already"] = False
        return info, err
    if d["name"].lower().endswith(".so"):
        info, err = run_so_file(d["name"])
        if info:
            info["already"] = False
        return info, err
    p = FILES_DIR / d["name"]
    if not p.is_file():
        return None, "Default file ab maujood nahi hai"
    pid = spawn(d["name"], "script", [sys.executable, "-u", str(p)], FILES_DIR,
                target_meta={"type": "file", "name": d["name"]})
    return {"pid": pid, "name": d["name"], "already": False}, None


def resume_all_247_workloads():
    users_base = DATA / "users"
    if not users_base.exists():
        return
    for user_dir in sorted(users_base.iterdir()):
        if not user_dir.is_dir() or not user_dir.name.isdigit():
            continue
        uid = int(user_dir.name)
        REQUEST_CONTEXT.user_id = uid
        try:
            cfg = read_config(uid)
            items = list(cfg.get("active_247") or [])
            default_item = cfg.get("default")
            if isinstance(default_item, dict) and default_item.get("name"):
                mapped = {"type": default_item.get("kind", "file"), "name": default_item["name"]}
                if mapped not in items:
                    items.append(mapped)

            for item in items:
                kind = item.get("type")
                name = item.get("name")
                if not name:
                    continue
                if kind == "project":
                    info, err = host_project(name)
                    if info:
                        print(f"  [24/7 boot] Resumed project for user {uid}: {info['name']}")
                elif kind == "file":
                    if name.lower().endswith(".so"):
                        info, err = run_so_file(name)
                        if info:
                            print(f"  [24/7 boot] Resumed .so module for user {uid}: {name}")
                    else:
                        p = FILES_DIR / name
                        if p.is_file():
                            spawn(name, "script", [sys.executable, "-u", str(p)], FILES_DIR,
                                  owner_id=uid, target_meta={"type": "file", "name": name})
                            print(f"  [24/7 boot] Resumed script for user {uid}: {name}")
        except Exception as exc:
            print(f"  [24/7 boot] Resume warning for user {uid}: {exc}")
        finally:
            REQUEST_CONTEXT.user_id = None


# ---------- zip projects & Android .so native module runner ----------

def unique_dir(base_name):
    target = PROJECTS_DIR / base_name
    i = 1
    while target.exists():
        target = PROJECTS_DIR / f"{base_name}_{i}"
        i += 1
    return target


def extract_zip(zip_path, dest):
    dest.mkdir(parents=True, exist_ok=True)
    root = dest.resolve()
    with zipfile.ZipFile(zip_path) as zf:
        for info in zf.infolist():
            target = (root / info.filename).resolve()
            if target != root and root not in target.parents:
                continue
            if info.is_dir():
                target.mkdir(parents=True, exist_ok=True)
            else:
                target.parent.mkdir(parents=True, exist_ok=True)
                with zf.open(info) as src_f, open(target, "wb") as out_f:
                    shutil.copyfileobj(src_f, out_f)


def find_entry(root):
    candidates = []
    for dirpath, dirnames, filenames in os.walk(root):
        parts = Path(dirpath).relative_to(root).parts
        if len(parts) > 2:
            dirnames[:] = []
            continue
        for name in filenames:
            if name in ENTRY_NAMES:
                candidates.append((len(parts), ENTRY_NAMES.index(name), Path(dirpath) / name))
    return min(candidates)[2] if candidates else None


def find_native_so_files(root):
    found = []
    for dirpath, dirnames, filenames in os.walk(root):
        dirnames[:] = [d for d in dirnames if d.lower() not in _HIDDEN_DIR_NAMES and not d.startswith(".")]
        parts = Path(dirpath).relative_to(root).parts
        if len(parts) > 3:
            continue
        for fname in sorted(filenames, key=str.casefold):
            if fname.lower().endswith(NATIVE_EXTS):
                found.append(Path(dirpath) / fname)
    return found


def _prepare_native_so_runner(so_path, work_dir):
    loader_path = Path(work_dir) / NATIVE_LOADER_NAME
    so_resolved = str(so_path.resolve())
    mod_stem = re.sub(r"[^A-Za-z0-9_]", "_", so_path.stem.split(".")[0]) or "adi_native_mod"
    loader_code = f"""#!/usr/bin/env python3
import ctypes
import importlib.machinery
import importlib.util
import os
import sys
import time

SO_PATH = {so_resolved!r}
MOD_NAME = {mod_stem!r}
print(f"[native-so] Module: {{SO_PATH}}", flush=True)
print(f"[native-so] Arch: {{os.uname().machine}} | Python: {{sys.version.split()[0]}}", flush=True)

loaded = False
for candidate_name in (MOD_NAME, "adi_native_mod"):
    try:
        spec = importlib.machinery.ExtensionFileLoader(candidate_name, SO_PATH)
        mod_spec = importlib.util.spec_from_loader(candidate_name, spec)
        mod = importlib.util.module_from_spec(mod_spec)
        spec.exec_module(mod)
        print(f"[native-so] Loaded as Python extension ({{candidate_name}}).", flush=True)
        for fn_name in ("main", "run", "start", "serve", "bot"):
            fn = getattr(mod, fn_name, None)
            if callable(fn):
                print(f"[native-so] Running {{fn_name}}()...", flush=True)
                fn()
                loaded = True
                break
        if not loaded:
            loaded = True
        break
    except Exception as py_exc:
        print(f"[native-so] Extension loader ({{candidate_name}}): {{py_exc}}", flush=True)

if not loaded:
    try:
        lib = ctypes.CDLL(SO_PATH)
        print(f"[native-so] Loaded via ctypes.CDLL: {{lib}}", flush=True)
        for sym in ("main", "run", "start", "init", "entry", "JNI_OnLoad"):
            fn = getattr(lib, sym, None)
            if fn is not None:
                print(f"[native-so] Calling native symbol '{{sym}}'...", flush=True)
                if sym != "JNI_OnLoad":
                    fn()
                break
        loaded = True
    except Exception as c_exc:
        print(f"[native-so] Native load failed: {{c_exc}}", flush=True)
        sys.exit(1)

print("[native-so] 24/7 native host active.", flush=True)
try:
    while True:
        time.sleep(3600)
except KeyboardInterrupt:
    print("[native-so] Stopped.", flush=True)
"""
    loader_path.write_text(loader_code, encoding="utf-8")
    return loader_path


def run_so_file(name):
    safe = safe_name(name)
    if not safe or not safe.lower().endswith(".so"):
        return None, "Sirf .so files run ho sakti hain"
    p = FILES_DIR / safe
    if not p.is_file():
        return None, "File not found"
    loader = _prepare_native_so_runner(p, FILES_DIR)
    pid = spawn(safe, "script", [sys.executable, "-u", str(loader)], FILES_DIR,
                target_meta={"type": "file", "name": safe})
    return {"pid": pid, "name": safe}, None


def host_project(name):
    root = PROJECTS_DIR / (safe_name(name) or "")
    if not root.is_dir():
        return None, "Project nahi mila"
    entry = find_entry(root)
    so_files = find_native_so_files(root) if not entry else []
    if not entry and not so_files:
        return None, "Is project me server.py / app.py / main.py ya .so module nahi mila"
    prefix = root.name + "/"
    uid = getattr(REQUEST_CONTEXT, "user_id", None)
    for e in PROCS.values():
        if e.get("owner_id") == uid and not e["done"] and e["kind"] == "script" and e["name"].startswith(prefix):
            return {"pid": e["pid"], "name": e["name"], "already": True}, None
    py = shlex.quote(sys.executable)
    if entry:
        steps = []
        req = root / "requirements.txt"
        if req.is_file():
            steps.append(f"echo 'Installing requirements...'; {py} -m pip install -q -r {shlex.quote(str(req))}")
        steps.append(f"exec {py} -u {shlex.quote(entry.name)}")
        shell = " ; ".join(steps)
        label = f"{root.name}/{entry.relative_to(root)}"
        pid = spawn(label, "script", ["sh", "-c", shell], entry.parent,
                    target_meta={"type": "project", "name": root.name})
        return {"pid": pid, "name": label, "already": False}, None

    chosen_so = so_files[0]
    loader = _prepare_native_so_runner(chosen_so, chosen_so.parent)
    label = f"{root.name}/{chosen_so.relative_to(root)}"
    pid = spawn(label, "script", [sys.executable, "-u", str(loader)], chosen_so.parent,
                target_meta={"type": "project", "name": root.name})
    return {"pid": pid, "name": label, "already": False}, None


def install_requirements_cmd(raw_req=None):
    req_name = safe_name(raw_req) if raw_req else ""
    candidates = []
    if req_name:
        candidates.append(FILES_DIR / req_name)
    else:
        candidates.extend([
            FILES_DIR / "requirement.txt",
            FILES_DIR / "requirements.txt",
            workspace_root() / "requirement.txt",
            workspace_root() / "requirements.txt",
            DIR / "requirement.txt",
            DIR / "requirements.txt",
        ])

    target = None
    for cand in candidates:
        try:
            if cand.is_file():
                target = cand.resolve()
                break
        except OSError:
            continue

    if not target:
        return None, "requirement.txt (ya requirements.txt) nahi mila. Pehle upload karein."

    py = shlex.quote(sys.executable)
    cmd = f"echo 'Installing from {target.name}...' ; {py} -m pip install -u -r {shlex.quote(str(target))}"
    pid = spawn(
        f"pip install -r {target.name}",
        "script",
        ["sh", "-c", cmd],
        target.parent,
        always_on=False,
    )
    return {"pid": pid, "name": f"pip install -r {target.name}", "file": str(target)}, None


# ---------- 24/7 Keepalive Loop ----------

def start_keepalive_loop():
    def _ping_worker():
        time.sleep(8)
        while True:
            try:
                external_url = (
                    os.environ.get("KEEPALIVE_URL")
                    or os.environ.get("RENDER_EXTERNAL_URL")
                    or ""
                ).strip().rstrip("/")
                targets = [f"http://127.0.0.1:{PORT}/healthz"]
                if external_url:
                    targets.append(f"{external_url}/healthz")
                for url in targets:
                    try:
                        req = urllib.request.Request(url, headers={"User-Agent": "ADI-247-KeepAlive/2.0"})
                        with urllib.request.urlopen(req, timeout=12) as resp:
                            resp.read(64)
                    except Exception:
                        pass
            except Exception:
                pass
            time.sleep(KEEPALIVE_INTERVAL)

    threading.Thread(target=_ping_worker, daemon=True).start()


# ---------- multi-user authentication ----------
def auth_db():
    DATA.mkdir(parents=True, exist_ok=True)
    db = sqlite3.connect(AUTH_DB)
    db.row_factory = sqlite3.Row
    db.execute("CREATE TABLE IF NOT EXISTS users (id INTEGER PRIMARY KEY, full_name TEXT NOT NULL, username TEXT NOT NULL UNIQUE, email TEXT NOT NULL UNIQUE, salt BLOB NOT NULL, password_hash BLOB NOT NULL, created_at INTEGER NOT NULL)")
    db.commit()
    return db


def password_hash(password, salt=None):
    salt = salt or secrets.token_bytes(16)
    return salt, hashlib.pbkdf2_hmac("sha256", password.encode(), salt, 310000)


def public_user(row):
    return {"id": row["id"], "fullName": row["full_name"], "username": row["username"], "email": row["email"]}


def sync_users_json():
    DATA.mkdir(parents=True, exist_ok=True)
    db = auth_db()
    try:
        rows = db.execute(
            "SELECT id, full_name, username, email, created_at FROM users ORDER BY id"
        ).fetchall()
        users = [
            {
                "id": row["id"],
                "fullName": row["full_name"],
                "username": row["username"],
                "email": row["email"],
                "createdAt": row["created_at"],
            }
            for row in rows
        ]
        payload = {"total_users": len(users), "users": users}
    finally:
        db.close()

    temp = USERS_JSON.with_name(USERS_JSON.name + ".tmp")
    temp.write_text(json.dumps(payload, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    try:
        os.chmod(temp, 0o600)
    except OSError:
        pass
    os.replace(temp, USERS_JSON)
    try:
        os.chmod(USERS_JSON, 0o600)
    except OSError:
        pass
    return payload["total_users"]


def session_user(handler):
    cookie = handler.headers.get("Cookie", "")
    token = None
    for part in cookie.split(";"):
        k, _, v = part.strip().partition("=")
        if k == SESSION_COOKIE:
            token = v
    with AUTH_LOCK:
        item = SESSIONS.get(token) if token else None
    if not item:
        return None
    if item["expires"] < time.time():
        with AUTH_LOCK:
            SESSIONS.pop(token, None)
        return None
    return item


def create_session(handler, row):
    token, csrf = secrets.token_urlsafe(32), secrets.token_urlsafe(24)
    with AUTH_LOCK:
        SESSIONS[token] = {"user_id": row["id"], "csrf": csrf, "expires": time.time() + 86400 * 30}
    REQUEST_CONTEXT.user_id = row["id"]
    workspace_root(row["id"])
    is_https = handler.headers.get("X-Forwarded-Proto", "").lower() == "https" or IS_RENDER
    secure_flag = "; Secure" if is_https else ""
    handler._cookie(f"{SESSION_COOKIE}={token}; Path=/; HttpOnly; SameSite=Strict{secure_flag}; Max-Age=2592000")
    return {"user": public_user(row), "csrfToken": csrf}


def require_auth(handler, csrf=False):
    item = session_user(handler)
    if not item:
        handler._json(401, {"error": "Please sign in to continue"})
        return False
    if csrf and not hmac.compare_digest(str(handler.headers.get("X-CSRF-Token", "")), item["csrf"]):
        handler._json(403, {"error": "Invalid security token. Refresh and try again."})
        return False
    return True


def find_user(identifier):
    db = auth_db()
    try:
        return db.execute("SELECT * FROM users WHERE lower(username)=lower(?) OR lower(email)=lower(?)", (identifier, identifier)).fetchone()
    finally:
        db.close()


def migrate_legacy_workspace():
    marker = DATA / "yash_multiuser_migrated"
    if marker.exists():
        return
    db = auth_db()
    try:
        row = db.execute("SELECT id FROM users ORDER BY id LIMIT 1").fetchone()
    finally:
        db.close()
    if row:
        root = workspace_root(row["id"])
        for old_name, new_name in (("yash_files", "yash_files"), ("yash_projects", "yash_projects")):
            old = DATA / old_name
            new = root / new_name
            if old.exists():
                for item in old.iterdir():
                    target = new / item.name
                    if not target.exists():
                        try:
                            shutil.move(str(item), str(target))
                        except OSError:
                            pass
        for old_name in ("yash_config.json",):
            old = DATA / old_name
            target = root / old_name
            if old.exists() and not target.exists():
                try:
                    shutil.move(str(old), str(target))
                except OSError:
                    pass
    marker.write_text("done", encoding="utf-8")


# ---------- HTTP ----------

class Handler(http.server.BaseHTTPRequestHandler):
    server_version = "ADI-247"

    def log_message(self, fmt, *args):
        first = str(args[0]) if args else ""
        if (
            "/api/output/" in first
            or "/api/procs" in first
            or "/api/default" in first
            or "/healthz" in first
            or "/ping" in first
        ):
            return
        try:
            msg = fmt % args
        except Exception:
            msg = f"{fmt} {args}"
        sys.stderr.write("  • %s\n" % msg)

    def _cookie(self, value):
        self._extra_cookie = value

    def _send(self, code, body=b"", ctype="application/json"):
        if isinstance(body, str):
            body = body.encode("utf-8")
        self.send_response(code)
        self.send_header("Content-Type", ctype)
        self.send_header("Content-Length", str(len(body)))
        self.send_header("X-Content-Type-Options", "nosniff")
        self.send_header("Referrer-Policy", "same-origin")
        self.send_header("X-Frame-Options", "DENY")
        self.send_header("Cache-Control", "no-store, no-cache, must-revalidate")
        self.send_header("Pragma", "no-cache")
        if getattr(self, "_extra_cookie", None):
            self.send_header("Set-Cookie", self._extra_cookie)
            self._extra_cookie = None
        self.end_headers()
        self.wfile.write(body)

    def _json(self, code, obj):
        self._send(code, json.dumps(obj), "application/json; charset=utf-8")

    def _body(self):
        n = int(self.headers.get("Content-Length", 0) or 0)
        return self.rfile.read(n) if n > 0 else b""

    def _json_body(self):
        try:
            return json.loads(self._body() or b"{}")
        except ValueError:
            return {}

    def _can_exec(self):
        return ALLOW_REMOTE_EXEC or (self.client_address[0] in LOCAL_ADDRS)

    def _split(self):
        path, _, query = self.path.partition("?")
        return path, urllib.parse.parse_qs(query)

    def _safe(self, fn):
        try:
            item = session_user(self)
            REQUEST_CONTEXT.user_id = item["user_id"] if item else None
            fn()
        except Exception as e:
            import traceback
            traceback.print_exc()
            try:
                self._json(500, {"error": "Server error: " + str(e)})
            except Exception:
                pass

    def do_HEAD(self):
        path, _ = self._split()
        if path in ("/healthz", "/ping"):
            self.send_response(200)
            self.send_header("Content-Type", "application/json; charset=utf-8")
            self.send_header("Cache-Control", "no-store, no-cache, must-revalidate")
            self.end_headers()
            return
        self._safe(self._get)

    def do_GET(self):
        self._safe(self._get)

    def do_POST(self):
        self._safe(self._post)

    def do_DELETE(self):
        self._safe(self._delete)

    def _get(self):
        path, qs = self._split()

        if path in ("/healthz", "/ping"):
            active_count = sum(1 for e in PROCS.values() if not e.get("done"))
            return self._json(200, {
                "ok": True,
                "mode": "24/7",
                "uptime_sec": int(time.time() - SERVER_START_TIME),
                "active_processes": active_count
            })

        if path in ("/", "/index.html"):
            page = DIR / "index.html"
            if not page.exists():
                return self._json(404, {"error": "index.html nahi mila"})
            return self._send(200, page.read_bytes(), "text/html; charset=utf-8")

        if path.startswith("/api/") and path != "/api/auth/me" and not require_auth(self):
            return

        if path == "/api/auth/me":
            item = session_user(self)
            if not item:
                return self._json(401, {"error": "Not signed in"})
            db = auth_db()
            try:
                row = db.execute("SELECT * FROM users WHERE id=?", (item["user_id"],)).fetchone()
            finally:
                db.close()
            if not row:
                return self._json(401, {"error": "Account not found"})
            return self._json(200, {"user": public_user(row), "csrfToken": item["csrf"]})

        if path == "/api/system":
            usage = shutil.disk_usage(DATA)
            mem = {}
            try:
                vals = {}
                for line in Path("/proc/meminfo").read_text().splitlines():
                    k, v = line.split(":", 1)
                    vals[k] = int(v.strip().split()[0]) * 1024
                total = vals.get("MemTotal", 0)
                avail = vals.get("MemAvailable", 0)
                used = total - avail
                if total:
                    mem = {"total": total, "used": used, "percent": round(used * 100 / total, 1)}
            except Exception:
                pass
            try:
                load = list(os.getloadavg())
            except (AttributeError, OSError):
                load = []
            cpu = None
            try:
                import psutil
                cpu = psutil.cpu_percent(interval=0.05)
            except Exception:
                pass
            stored = sum(p.stat().st_size for p in FILES_DIR.iterdir() if p.is_file()) if FILES_DIR.exists() else 0
            return self._json(200, {
                "cpu": cpu,
                "cores": os.cpu_count() or 1,
                "load": load,
                "memory": mem or None,
                "stored": stored,
                "uptime": int(time.time() - SERVER_START_TIME),
                "disk": {"total": usage.total, "free": usage.free, "percent": round((usage.used / usage.total) * 100, 1) if usage.total else 0}
            })

        if path == "/api/files":
            items = [{"name": p.name, "size": p.stat().st_size}
                     for p in visible_unique_files(FILES_DIR)]
            return self._json(200, {"files": items})

        if path.startswith("/api/file/"):
            p = file_path(path[len("/api/file/"):])
            if not p or not p.is_file():
                return self._json(404, {"error": "File not found"})
            ctype = mimetypes.guess_type(p.name)[0] or "application/octet-stream"
            return self._send(200, p.read_bytes(), ctype)

        if path == "/api/projects":
            out = []
            for d in sorted(PROJECTS_DIR.iterdir(), key=lambda p: p.name.casefold()):
                if d.is_dir() and not d.name.startswith(".") and d.name.lower() not in _HIDDEN_DIR_NAMES:
                    e = find_entry(d)
                    so_list = find_native_so_files(d) if not e else []
                    entry_label = (
                        str(e.relative_to(d)) if e
                        else (f"{so_list[0].relative_to(d)} (native .so)" if so_list else None)
                    )
                    out.append({"name": d.name, "entry": entry_label})
            return self._json(200, {"projects": out})

        if path == "/api/procs":
            running = [{
                "pid": pid,
                "name": e["name"],
                "kind": e["kind"],
                "restarts": e.get("restarts", 0),
                "alwaysOn": bool(e.get("always_on", True))
            } for pid, e in list(PROCS.items()) if e.get("owner_id") == REQUEST_CONTEXT.user_id and not e["done"]]
            return self._json(200, {"procs": running})

        if path.startswith("/api/output/"):
            e = owned_process(path[len("/api/output/"):])
            if not e:
                return self._json(404, {"error": "Process not found"})
            try:
                since = max(0, int(qs.get("since", ["0"])[0]))
            except ValueError:
                since = 0
            lines = e["lines"][since:]
            return self._json(200, {"lines": lines, "next": since + len(lines),
                                    "partial": e["partial"], "done": e["done"],
                                    "code": e["code"], "name": e["name"],
                                    "restarts": e.get("restarts", 0)})

        if path == "/api/default":
            return self._json(200, {"default": get_default()})

        self._json(404, {"error": "Not found"})

    def _post(self):
        path, _ = self._split()
        if path == "/api/auth/signup":
            body = self._json_body()
            name = str(body.get("fullName", "")).strip()
            username = str(body.get("username", "")).strip()
            email = str(body.get("email", "")).strip().lower()
            password = str(body.get("password", ""))
            if (not name or len(name) > 80
                    or not re.fullmatch(r"[A-Za-z][A-Za-z0-9_.-]{2,23}", username)
                    or not re.fullmatch(r"[^@\s]{1,64}@[^@\s]+\.[^@\s]{2,24}", email)
                    or len(password) < 8 or len(password) > 128
                    or not re.search(r"[A-Za-z]", password) or not re.search(r"\d", password)
                    or not body.get("terms")):
                return self._json(400, {"error": "Check your name, username, email, password (8+ chars with letters & numbers), and terms."})
            db = auth_db()
            try:
                salt, digest = password_hash(password)
                try:
                    db.execute("INSERT INTO users(full_name,username,email,salt,password_hash,created_at) VALUES(?,?,?,?,?,?)",
                               (name, username, email, salt, digest, int(time.time())))
                    db.commit()
                except sqlite3.IntegrityError:
                    return self._json(409, {"error": "Username or email already exists."})
                row = db.execute("SELECT * FROM users WHERE username=?", (username,)).fetchone()
                sync_users_json()
                return self._json(201, create_session(self, row))
            finally:
                db.close()

        if path == "/api/auth/login":
            body = self._json_body()
            row = find_user(str(body.get("identifier", "")).strip())
            password = str(body.get("password", ""))
            if not row:
                return self._json(401, {"error": "Invalid username/email or password."})
            _, digest = password_hash(password, row["salt"])
            if not hmac.compare_digest(digest, row["password_hash"]):
                return self._json(401, {"error": "Invalid username/email or password."})
            return self._json(200, create_session(self, row))

        if path == "/api/auth/forgot":
            body = self._json_body()
            row = find_user(str(body.get("identifier", "")).strip())
            if row:
                code = f"{secrets.randbelow(1000000):06d}"
                with AUTH_LOCK:
                    SESSIONS["reset:" + str(row["id"])] = {"code": code, "expires": time.time() + 900}
                print(f"\n  [PASSWORD RESET] Account {row['username']} code: {code} (valid 15 minutes)\n", flush=True)
            return self._json(200, {"message": "If the account exists, a reset code has been printed in the ADI server logs."})

        if path == "/api/auth/reset":
            body = self._json_body()
            row = find_user(str(body.get("identifier", "")).strip())
            code = str(body.get("code", ""))
            password = str(body.get("password", ""))
            if not row or len(password) < 8 or len(password) > 128:
                return self._json(400, {"error": "Invalid reset request."})
            with AUTH_LOCK:
                reset = SESSIONS.get("reset:" + str(row["id"]))
            if not reset or reset["expires"] < time.time() or not hmac.compare_digest(reset["code"], code):
                return self._json(400, {"error": "Reset code is invalid or expired."})
            salt, digest = password_hash(password)
            db = auth_db()
            try:
                db.execute("UPDATE users SET salt=?,password_hash=? WHERE id=?", (salt, digest, row["id"]))
                db.commit()
            finally:
                db.close()
            with AUTH_LOCK:
                SESSIONS.pop("reset:" + str(row["id"]), None)
                SESSIONS.clear()
            self._cookie(f"{SESSION_COOKIE}=; Path=/; HttpOnly; SameSite=Strict; Max-Age=0")
            return self._json(200, {"reset": True})

        if path.startswith("/api/auth/") and path not in ("/api/auth/logout", "/api/auth/profile", "/api/auth/password"):
            return self._json(404, {"error": "Not found"})

        if not require_auth(self, csrf=True):
            return

        if path == "/api/auth/logout":
            cookie = self.headers.get("Cookie", "")
            for part in cookie.split(";"):
                k, _, v = part.strip().partition("=")
                if k == SESSION_COOKIE:
                    with AUTH_LOCK:
                        SESSIONS.pop(v, None)
            self._cookie(f"{SESSION_COOKIE}=; Path=/; HttpOnly; SameSite=Strict; Max-Age=0")
            return self._json(200, {"loggedOut": True})

        if path == "/api/auth/profile":
            body = self._json_body()
            name = str(body.get("fullName", "")).strip()
            email = str(body.get("email", "")).strip().lower()
            item = session_user(self)
            if not name or len(name) > 80 or not re.fullmatch(r"[^@\s]{1,64}@[^@\s]+\.[^@\s]{2,24}", email):
                return self._json(400, {"error": "Enter a valid name and email."})
            db = auth_db()
            try:
                try:
                    db.execute("UPDATE users SET full_name=?,email=? WHERE id=?", (name, email, item["user_id"]))
                    db.commit()
                except sqlite3.IntegrityError:
                    return self._json(409, {"error": "Email is already in use."})
                row = db.execute("SELECT * FROM users WHERE id=?", (item["user_id"],)).fetchone()
                sync_users_json()
                return self._json(200, {"user": public_user(row)})
            finally:
                db.close()

        if path == "/api/auth/password":
            body = self._json_body()
            item = session_user(self)
            db = auth_db()
            try:
                row = db.execute("SELECT * FROM users WHERE id=?", (item["user_id"],)).fetchone()
                _, old = password_hash(str(body.get("current", "")), row["salt"])
                new = str(body.get("newPassword", ""))
                if not hmac.compare_digest(old, row["password_hash"]) or len(new) < 8 or len(new) > 128:
                    return self._json(400, {"error": "Current password incorrect or new password invalid."})
                salt, digest = password_hash(new)
                db.execute("UPDATE users SET salt=?,password_hash=? WHERE id=?", (salt, digest, row["id"]))
                db.commit()
                current_cookie = next((part.strip().partition("=")[2] for part in self.headers.get("Cookie", "").split(";") if part.strip().startswith(SESSION_COOKIE + "=")), None)
                with AUTH_LOCK:
                    for key in list(SESSIONS):
                        if key.startswith("reset:") or (key != current_cookie):
                            SESSIONS.pop(key, None)
                return self._json(200, {"updated": True})
            finally:
                db.close()

        if path == "/api/upload":
            name = safe_name(self.headers.get("X-Filename", ""))
            if not name:
                return self._json(400, {"error": "Bad filename"})
            length = int(self.headers.get("Content-Length", 0) or 0)
            if length > MAX_UPLOAD:
                return self._json(413, {"error": "File 50 MB se badi hai"})
            target = unique_path(name)
            remaining = length
            with open(target, "wb") as f:
                while remaining > 0:
                    chunk = self.rfile.read(min(65536, remaining))
                    if not chunk:
                        break
                    f.write(chunk)
                    remaining -= len(chunk)
            resp = {"saved": target.name, "size": target.stat().st_size,
                    "project": None, "entry": None}
            if target.suffix.lower() == ".zip":
                try:
                    proj = unique_dir(target.stem)
                    extract_zip(target, proj)
                    entry = find_entry(proj)
                    so_list = find_native_so_files(proj) if not entry else []
                    resp["project"] = proj.name
                    if entry:
                        resp["entry"] = str(entry.relative_to(proj))
                    elif so_list:
                        resp["entry"] = f"{so_list[0].relative_to(proj)} (native .so)"
                    else:
                        resp["entry"] = None
                except zipfile.BadZipFile:
                    resp["error"] = "Zip file kharab hai"
            return self._json(200, resp)

        if path.startswith("/api/run/"):
            if not self._can_exec():
                return self._json(403, {"error": "Remote execution disabled on this server"})
            name = safe_name(path[len("/api/run/"):])
            if not name or not (name.endswith(".py") or name.lower().endswith(".so")):
                return self._json(400, {"error": "Sirf .py ya .so files run ho sakti hain"})
            p = FILES_DIR / name
            if not p.is_file():
                return self._json(404, {"error": "File not found"})
            if name.lower().endswith(".so"):
                info, err = run_so_file(name)
                if err:
                    return self._json(400, {"error": err})
                return self._json(200, info)
            pid = spawn(name, "script", [sys.executable, "-u", str(p)], FILES_DIR,
                        target_meta={"type": "file", "name": name})
            return self._json(200, {"pid": pid, "name": name})

        if path.startswith("/api/host/"):
            if not self._can_exec():
                return self._json(403, {"error": "Not allowed"})
            info, err = host_project(urllib.parse.unquote(path[len("/api/host/"):]))
            if err:
                return self._json(400, {"error": err})
            return self._json(200, info)

        if path.startswith("/api/send/"):
            if not self._can_exec():
                return self._json(403, {"error": "Not allowed"})
            pid = path[len("/api/send/"):]
            ok = send_input(pid, str(self._json_body().get("text", "")))
            if not ok:
                return self._json(404, {"error": "Process chal nahi rahi"})
            return self._json(200, {"sent": True})

        if path.startswith("/api/kill/"):
            if not self._can_exec():
                return self._json(403, {"error": "Not allowed"})
            return self._json(200, {"killed": kill_pid(path[len("/api/kill/"):])})

        if path in ("/api/pip-install", "/api/cmd/pip-install"):
            if not self._can_exec():
                return self._json(403, {"error": "Not allowed"})
            body = self._json_body()
            req_file = body.get("file") or body.get("filename") or body.get("req")
            info, err = install_requirements_cmd(req_file)
            if err:
                return self._json(400, {"error": err})
            return self._json(200, info)

        if path == "/api/cmd":
            if not self._can_exec():
                return self._json(403, {"error": "Not allowed"})
            body = self._json_body()
            cmd_text = str(body.get("cmd") or body.get("command") or "").strip()
            if cmd_text in ("pip install -r requirement.txt", "pip install -r requirements.txt", "install-req"):
                req_arg = "requirements.txt" if "requirements.txt" in cmd_text else ("requirement.txt" if "requirement.txt" in cmd_text else None)
                info, err = install_requirements_cmd(req_arg)
                if err:
                    return self._json(400, {"error": err})
                return self._json(200, info)
            return self._json(400, {"error": "Unsupported command. Try: pip install -r requirement.txt"})

        if path == "/api/killall":
            if not self._can_exec():
                return self._json(403, {"error": "Not allowed"})
            return self._json(200, {"killed": kill_all_scripts()})

        if path == "/api/default":
            if not self._can_exec():
                return self._json(403, {"error": "Not allowed"})
            body = self._json_body()
            if body.get("clear") or not str(body.get("name", "")).strip():
                clear_default()
                return self._json(200, {"default": None})
            d, err = set_default(str(body.get("name", "")))
            if err:
                return self._json(400, {"error": err})
            return self._json(200, {"default": d})

        if path == "/api/default/start":
            if not self._can_exec():
                return self._json(403, {"error": "Not allowed"})
            info, err = start_default()
            if err:
                return self._json(400, {"error": err})
            return self._json(200, info)

        self._json(404, {"error": "Not found"})

    def _delete(self):
        path, _ = self._split()
        if not require_auth(self, csrf=True):
            return
        if not path.startswith("/api/file/"):
            return self._json(404, {"error": "Not found"})
        p = file_path(path[len("/api/file/"):])
        if not p or not p.is_file():
            return self._json(404, {"error": "File not found"})
        p.unlink()
        d = get_default()
        if d and d["kind"] == "file" and d["name"] == p.name:
            clear_default()
        self._json(200, {"deleted": p.name})


class Server(http.server.ThreadingHTTPServer):
    allow_reuse_address = True
    daemon_threads = True


def cleanup():
    for entry in list(PROCS.values()):
        entry["stopped_by_user"] = True
        if not entry.get("done"):
            try:
                entry["proc"].kill()
            except Exception:
                pass


def open_browser(url):
    time.sleep(1.0)
    try:
        if os.system("command -v termux-open-url >/dev/null 2>&1") == 0:
            os.system(f'termux-open-url "{url}"')
        else:
            import webbrowser
            webbrowser.open(url)
    except Exception:
        pass


def main():
    if not (DIR / "index.html").exists():
        print("\n  [!] index.html nahi mila. yash.py aur index.html ek hi folder me rakhein.\n")
        sys.exit(1)

    print()
    print("  ⬡  ADI 24/7 - Terminal + File Host + .so Runner + 24/7 Hosting")
    print("  ────────────────────────────────────────────────────────────────")
    print(f"  Data  : {DATA}")
    print(f"  Port  : {PORT}")
    print(f"  Mode  : {'Render / Cloud (24/7)' if IS_RENDER else 'Local / Self-hosted (24/7)'}")
    print()

    atexit.register(cleanup)
    migrate_legacy_workspace()
    total_users = sync_users_json()
    print(f"  Accounts: {total_users} registered (index: {USERS_JSON})")

    threading.Thread(target=resume_all_247_workloads, daemon=True).start()
    start_keepalive_loop()

    if not IS_RENDER and os.environ.get("NO_BROWSER") != "1":
        threading.Thread(target=open_browser, args=(f"http://127.0.0.1:{PORT}",), daemon=True).start()

    try:
        Server(("0.0.0.0", PORT), Handler).serve_forever()
    except KeyboardInterrupt:
        print("\n  Stopped. Bye!\n")
    except OSError as e:
        if "Address already in use" in str(e):
            print(f"\n  [!] Port {PORT} pehle se use ho raha hai.\n")
        else:
            print(f"\n  Error: {e}\n")
        sys.exit(1)


if __name__ == "__main__":
    main()
