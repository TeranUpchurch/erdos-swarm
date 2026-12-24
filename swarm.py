"""Erdos swarm: pick an unanswered problem, re-check it, try it, referee it, repeat.

  python swarm.py run               keep going until you stop it (Ctrl+C, or create a file named STOP)
  python swarm.py run --problem 9   one pass on one problem
  python swarm.py watch             live view of the running agents (uses no AI)
  python swarm.py status            what has happened so far

Notes, attempts and candidates are pushed to the public GitHub repo after each problem, marked unverified.
Nothing is submitted to any other site. Proofs that survive the referees land in candidates/ for you to read.
"""
import json, os, re, shutil, subprocess, sys, threading, time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

import check

ROOT = Path(os.environ.get("ERDOS_HOME") or Path(__file__).resolve().parent)
CFG = json.loads((ROOT / "config.json").read_text(encoding="utf-8"))
STATE, WORK, CAND, STOP = ROOT / "state", ROOT / "work", ROOT / "candidates", ROOT / "STOP"
LOG, USAGE = STATE / "attempts.jsonl", STATE / "usage.json"
PYLIBS = [p for p in (r"F:\lefttosolve\pylib", r"F:\lefttosolve\pylib2") if os.path.isdir(p)]
RECHECK = 600  # seconds between usage checks while paused
probe_lock = threading.Lock()
lock, stopping, busy, children = threading.RLock(), threading.Event(), set(), set()

S, ARR = {"type": "string"}, {"type": "array", "items": {"type": "string"}}
def schema(**props):
    return {"type": "object", "properties": props, "required": list(props), "additionalProperties": False}
SCHEMAS = {
    "prior_art": schema(verdict={"enum": ["open", "answered_or_claimed", "unsure"]}, evidence=ARR, not_checked=ARR,
                        known_results=ARR, literature=ARR, open_steps=ARR, failed_approaches=ARR, tractability={"type": "integer", "minimum": 1, "maximum": 5}, attack=S),
    "solver": schema(result={"enum": ["full", "partial", "none"]}, direction={"enum": ["proved", "disproved", "neither"]}, summary=S, weakest_step=S),
    "verifier": schema(verdict={"enum": ["correct", "gap", "wrong"]}, issues=ARR, summary=S),
    "researcher": schema(verdict={"enum": ["open", "answered_or_claimed", "unsure"]}, evidence=ARR, findings=ARR, similar_problems=ARR,
                         techniques=ARR, ideas=ARR, not_checked=ARR),
}
SCHEMAS["focus_solver"] = schema(**SCHEMAS["solver"]["properties"], ideas_left={"type": "boolean"})
# The agent that reads the web cannot run code; the agents that run code have no web tools.
TOOLS = {
    "prior_art": ("Read,Glob,Grep,WebSearch,WebFetch", ["Read", "Glob", "Grep", "WebSearch", "WebFetch"]),
    "solver": ("Read,Write,Edit,Glob,Grep,Bash", ["Bash(python *)"]),
    "verifier": ("Read,Write,Edit,Glob,Grep,Bash", ["Bash(python *)"]),
}
TOOLS["researcher"], TOOLS["focus_solver"] = TOOLS["prior_art"], TOOLS["solver"]
PROMPTS = {"focus_solver": ["solver.md", "focus.md"]}  # roles whose system prompt joins several files


class LimitReached(Exception):
    pass


def say(msg):
    line = time.strftime("%m-%d %H:%M ") + msg
    with lock:
        print(line, flush=True)
        with open(STATE / "swarm.log", "a", encoding="utf-8") as f:
            f.write(line + "\n")


# ---------- live view ----------
ACTIVE, active, here = STATE / "active.json", {}, threading.local()


def stage(name=None, doing=""):
    """Note what this worker is on. A new stage restarts its clock; no name clears it."""
    n = getattr(here, "n", None)
    with lock:
        if name is None:
            active.pop(n, None)
        elif n is not None:
            active[n] = {"problem": n, "stage": name, "since": time.time(), "doing": doing}


def describe(event):
    """An agent's latest tool call in a few words, or None."""
    text = None
    for b in (event.get("message") or {}).get("content") or [] if event.get("type") == "assistant" else []:
        if isinstance(b, dict) and b.get("type") == "tool_use":
            i = b.get("input") or {}
            what = i.get("description") or i.get("query") or i.get("url") or i.get("file_path") or i.get("command") or i.get("pattern") or ""
            text = re.sub(r"\s+", " ", "%s: %s" % (b.get("name"), what))[:200]
    return text


def doing(event):
    text = describe(event)
    with lock:
        if text and getattr(here, "n", None) in active:
            active[here.n]["doing"] = text


def from_logs():
    """Agents seen in the log files, for a swarm started before the live view existed."""
    hist, found = history(), {}
    for f in WORK.rglob("*.log.jsonl"):
        n, at = int(f.relative_to(WORK).parts[0]), f.stat().st_mtime
        if time.time() - at > 1800 or (n in hist and hist[n][-1]["at"] > at) or at < found.get(n, {"at": 0})["at"]:
            continue
        text = ""
        for line in f.read_text(encoding="utf-8", errors="replace").splitlines()[-60:]:
            try:
                text = describe(json.loads(line)) or text
            except ValueError:
                pass
        found[n] = {"problem": n, "stage": f.name.split(".")[0].replace("_", "-") + " agent", "since": f.stat().st_ctime, "doing": text, "at": at}
    return list(found.values())


def heartbeat():
    while True:
        with lock:
            text = json.dumps({"at": time.time(), "workers": CFG["workers"], "paused_until": paused_until(), "active": list(active.values())})
        try:
            write(ACTIVE, text)
        except OSError:
            pass  # the viewer had the file open; the next beat gets it
        time.sleep(2)


def view():
    try:
        a = json.loads(ACTIVE.read_text(encoding="utf-8"))
    except (OSError, ValueError):
        a = {"at": 0, "active": [], "workers": CFG["workers"], "paused_until": 0}
    clock = lambda t: time.strftime("%a %b %d %H:%M", time.localtime(t))
    alive = time.time() - a["at"] < 15
    if not alive:
        a["active"] = from_logs()
    out = ["ERDOS SWARM   " + time.strftime("%H:%M:%S"), ""]
    if a["active"] and not alive:
        out.append("RUNNING (read from the agents' logs)   %d active in the last 30 min" % len(a["active"]))
    elif not alive:
        out.append("NOT RUNNING. Start it with: python swarm.py run")
    elif a["paused_until"]:
        out.append("PAUSED at your plan limit until %s. Agents already running will finish." % clock(a["paused_until"] + 60))
    else:
        out.append("RUNNING   %d of %d workers busy" % (len(a["active"]), a["workers"]))
    if USAGE.exists():
        w = json.loads(USAGE.read_text(encoding="utf-8"))["windows"]
        out.append("Plan usage: " + "   ".join("%s %.0f%%" % ({"five_hour": "5-hour", "seven_day": "weekly"}.get(k, k), 100 * x["used"]) for k, x in w.items()))
    out.append("")
    for x in a["active"]:
        out += ["#%d  %s  (%d min)" % (x["problem"], x["stage"], (time.time() - x["since"]) / 60), "     " + (x["doing"] or "thinking"), ""]
    runs = sorted((r for rs in history().values() for r in rs), key=lambda r: r["at"])[-10:]
    out.append("LATEST RESULTS" if runs else "No results yet.")
    out += ["  %s  #%-5d %-12s %s" % (time.strftime("%m-%d %H:%M", time.localtime(r["at"])), r["problem"], r["outcome"], re.sub(r"\s+", " ", r["note"])) for r in reversed(runs)]
    out += ["  CANDIDATE to read: " + d.name for d in sorted(CAND.glob("*"))]
    return out


def watch():
    os.system("")  # turns on colour codes in older Windows consoles
    try:
        while True:
            width = shutil.get_terminal_size().columns - 1
            print("\x1b[2J\x1b[H" + "\n".join(x[:width] for x in view()), flush=True)
            time.sleep(3)
    except KeyboardInterrupt:
        pass


def write(path, text):
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.with_name(path.name + ".tmp")
    tmp.write_text(text, encoding="utf-8")
    os.replace(tmp, path)


def history():
    out = {}
    if LOG.exists():
        for line in LOG.read_text(encoding="utf-8").splitlines():
            r = json.loads(line)
            out.setdefault(r["problem"], []).append(r)
    return out


def record(n, outcome, note="", **extra):
    note = SECRET.sub("[removed]", re.sub(r"(?i)[a-z]:[\\/]+users[\\/]+[^\\/\s]+", "~", note))
    with lock, open(LOG, "a", encoding="utf-8") as f:
        f.write(json.dumps({"problem": n, "outcome": outcome, "at": time.time(), "note": note[:600], **extra}, ensure_ascii=False) + "\n")
    say("#%d %s %s" % (n, outcome, note[:160].replace("\n", " ")))
    try:
        publish("#%d: %s" % (n, outcome))
    except Exception as e:  # the work is still on disk; the next save picks it up
        say("could not save to GitHub: " + str(e)[:200])
    return outcome


# ---------- saving to the public GitHub repo ----------
SECRET = re.compile(r"gh[opsu]_\w{20}|github_pat_|sk-ant-|-----BEGIN [A-Z ]*PRIVATE KEY")
LABELS = {"candidate": "Candidate, NOT verified", "rejected": "Claimed proof, rejected by an AI referee", "partial": "Partial result, not refereed",
          "no_progress": "No progress", "blocked": "Skipped: answered or claimed elsewhere", "prior_art": "Skipped: answered, claimed or unclear",
          "unknown": "Skipped: a source was down", "error": "Error", "exhausted": "Focus problem: ideas exhausted"}


def git(*args):
    r = subprocess.run(["git", "-c", "credential.helper=", "-c", "credential.helper=!gh auth git-credential", *args], cwd=ROOT, capture_output=True,
                       text=True, encoding="utf-8", errors="replace", timeout=120, env={**os.environ, "GIT_TERMINAL_PROMPT": "0"})
    if r.returncode:
        raise RuntimeError("git %s: %s" % (args[0], (r.stderr or r.stdout).strip()))
    return r.stdout


def results_page():
    rows = ["# Results log", "", "Written by the swarm. Everything here is AI-generated. **Nothing listed is a verified solution.**", "",
            "| Problem | Latest outcome | Date (UTC) | Runs | Summary |", "|---|---|---|---|---|"]
    for n, runs in sorted(history().items()):
        x = runs[-1]
        note = re.sub(r"\s+", " ", x["note"])[:220].replace("|", "\\|")
        rows.append("| [%d](work/%d) | %s | %s | %d | %s |" % (n, n, LABELS[x["outcome"]], time.strftime("%Y-%m-%d", time.gmtime(x["at"])), len(runs), note))
    return "\n".join(rows) + "\n"


def publishable():
    """Notes, proofs and small scripts. Raw agent logs and big data stay on this PC."""
    home = re.compile("[\\\\/]+".join(re.escape(p) for p in Path.home().parts[1:]), re.I)
    for top in (WORK, CAND):
        for f in top.rglob("*") if top.exists() else []:
            if not f.is_file() or f.is_symlink() or f.suffix not in (".md", ".json", ".py", ".txt", ".csv", ".lean", ".tex") or f.stat().st_size > 1_000_000:
                continue
            text = f.read_text(encoding="utf-8", errors="replace")
            if SECRET.search(text) or home.search(text):
                say("not publishing %s: it mentions a key or your user folder" % f.relative_to(ROOT))
                continue
            yield f.relative_to(ROOT).as_posix()


def publish(message):
    if not (ROOT / ".git").exists():
        return
    with lock:
        write(ROOT / "RESULTS.md", results_page())
        files = ["RESULTS.md", *(["state/attempts.jsonl"] if LOG.exists() else []), *publishable()]
        ignored = subprocess.run(["git", "check-ignore", "--stdin", "-z"], cwd=ROOT, input="\0".join(files).encode("utf-8"),
                                 capture_output=True, timeout=120).stdout.decode("utf-8", "replace").split("\0")
        files = [f for f in files if f not in set(ignored)]  # e.g. downloaded repos under work/*/external
        for i in range(0, len(files), 100):
            git("add", "--", *files[i:i + 100])
        if git("diff", "--cached", "--name-only").strip():
            git("commit", "-q", "-m", message)
        git("push", "-q", "origin", "HEAD:main")


# ---------- plan usage ----------
def save_usage(info):
    windows = {k: {"used": w["utilization"], "resets": w["resetsAt"]}
               for k, w in (info.get("unifiedWindows") or {}).items() if "utilization" in w and "resetsAt" in w}
    if info.get("rateLimitType") and info.get("status") == "rejected":
        windows[info["rateLimitType"]] = {"used": 1.0, "resets": info.get("resetsAt") or time.time() + 3600}
    if windows:
        with lock:
            write(USAGE, json.dumps({"at": time.time(), "windows": windows}))


def paused_until(five_hour=None):
    """Time to wait for, or 0. Unknown usage counts as fine; the first call reports the real numbers."""
    if not USAGE.exists():
        return 0
    limits = {"five_hour": five_hour or CFG["five_hour_stop"], "seven_day": CFG["weekly_stop"]}
    w = json.loads(USAGE.read_text(encoding="utf-8"))["windows"]
    return max([x["resets"] for k, x in w.items() if x["resets"] > time.time() and x["used"] >= limits.get(k, CFG["weekly_stop"])] or [0])


def wait_for_budget(five_hour=None):
    told = 0
    while not halted():
        until = paused_until(five_hour)
        if not until:
            return True
        if until != told:
            say("plan usage is at your limit; pausing until " + time.strftime("%a %b %d %H:%M", time.localtime(until + 60)))
            told = until
        stopping.wait(min(60, max(1, until + 60 - time.time())))
        with probe_lock:  # the plan may have been reset early, so look again now and then
            if not halted() and paused_until(five_hour) and time.time() - USAGE.stat().st_mtime > RECHECK:
                os.utime(USAGE)
                try:
                    probe(required=False)
                except Exception as e:
                    say("could not re-check plan usage: " + str(e)[:150])
    return False


def probe(required=True):
    """One tiny Haiku call, because every call reports how much of the plan is used."""
    env = {k: v for k, v in os.environ.items() if not k.startswith("CLAUDE") and k != "ANTHROPIC_API_KEY"}
    cmd = CFG["claude_cmd"] + ["-p", "Reply with only: ok", "--model", "haiku", "--output-format", "stream-json", "--verbose",
                               "--tools", "", "--strict-mcp-config", "--setting-sources", "project", "--no-session-persistence"]
    cmd[0] = shutil.which(cmd[0]) or cmd[0]
    r = subprocess.run(cmd, cwd=STATE, env=env, stdin=subprocess.DEVNULL, capture_output=True, text=True, encoding="utf-8", timeout=180)
    seen = False
    for line in r.stdout.splitlines():
        if '"rate_limit_event"' in line:
            save_usage(json.loads(line)["rate_limit_info"])
            seen = True
    if not seen and required:
        sys.exit("Could not read your plan usage from Claude, so not starting. Output: " + (r.stdout + r.stderr)[-400:])


def halted():
    if STOP.exists():
        stopping.set()
    return stopping.is_set()


# ---------- running an agent ----------
def kill(p):
    if os.name == "nt":
        subprocess.run(["taskkill", "/PID", str(p.pid), "/T", "/F"], capture_output=True)
    else:
        p.kill()


def prompt_file(role):
    parts = PROMPTS.get(role, [role + ".md"])
    if len(parts) == 1:
        return ROOT / "prompts" / parts[0]
    out = STATE / ("%s.md" % role)
    out.write_text("\n\n".join((ROOT / "prompts" / x).read_text(encoding="utf-8") for x in parts), encoding="utf-8")
    return out


def agent(role, folder, task):
    cfg, (tools, allowed) = CFG["roles"][role], TOOLS[role]
    env = {k: v for k, v in os.environ.items() if not k.startswith("CLAUDE") and k not in ("ANTHROPIC_API_KEY", "GH_TOKEN", "GITHUB_TOKEN")}
    env.update(PYTHONUTF8="1", PYTHONPATH=os.pathsep.join(PYLIBS))
    cmd = CFG["claude_cmd"] + [
        "-p", "--model", cfg["model"], "--output-format", "stream-json", "--verbose",
        "--append-system-prompt-file", str(prompt_file(role)),
        "--json-schema", json.dumps(SCHEMAS[role]), "--max-budget-usd", str(cfg["max_usd"]),
        "--tools", tools, "--allowedTools", *allowed,
        "--disallowedTools", "WebFetch(domain:erdosproblems.com)", "WebFetch(domain:www.erdosproblems.com)",
        "--permission-mode", "acceptEdits", "--strict-mcp-config", "--setting-sources", "project", "--no-session-persistence"]
    cmd[0] = shutil.which(cmd[0]) or cmd[0]
    p = subprocess.Popen(cmd, cwd=folder, env=env, stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, encoding="utf-8", errors="replace")
    children.add(p)
    timer = threading.Timer(cfg["timeout_min"] * 60, kill, [p])
    timer.start()
    result, rejected, tail = None, False, ""
    try:
        p.stdin.write(task)
        p.stdin.close()
        with open(folder / (role + ".log.jsonl"), "a", encoding="utf-8") as log:
            for line in p.stdout:
                log.write(line)
                tail = line[:300]
                try:
                    j = json.loads(line)
                except ValueError:
                    continue
                if j.get("type") == "rate_limit_event":
                    info = j.get("rate_limit_info") or {}
                    save_usage(info)
                    rejected = rejected or info.get("status") == "rejected"
                elif j.get("type") == "assistant":
                    doing(j)
                elif j.get("type") == "result":
                    result = j
        p.wait()
    finally:
        timer.cancel()
        children.discard(p)
    out = (result or {}).get("structured_output")
    if isinstance(out, dict) and not result.get("is_error"):
        return out
    if halted():
        raise KeyboardInterrupt
    if rejected or paused_until():
        raise LimitReached
    raise RuntimeError("%s gave no result: %s" % (role, (result or {}).get("subtype") or (result or {}).get("result") or tail))


# ---------- one problem ----------
def status_check(n, folder):
    r = check.check(n)
    write(folder / "status.json", json.dumps(r, indent=1, ensure_ascii=False))
    return r


def attempt(n):
    here.n = n
    stage("1/5 status check", "searching the trackers")
    try:
        return focus_round(n) if n in CFG.get("focus", []) else pipeline(n)
    finally:
        stage()


def pipeline(n):
    folder = WORK / str(n)
    folder.mkdir(parents=True, exist_ok=True)
    r = status_check(n, folder)
    if r["verdict"] == "BLOCKED":
        return record(n, "blocked", "; ".join(b["text"] for b in r["blocks"]))
    if r["verdict"] == "UNKNOWN":
        return record(n, "unknown", "could not read " + ", ".join(r["failed_sources"]))
    write(folder / "statement.md", "# Erdős Problem %d\n\n%s\n\nStatement: T. F. Bloom, https://www.erdosproblems.com/%d, via Erdős Ledger.\n"
          % (n, check.ledger_index()[n]["statement"], n))

    say("#%d clear on every tracker, %d leads to read" % (n, len(r["leads"])))
    stage("2/5 prior-art agent")
    pa = agent("prior_art", folder, "Review the prior art for Erdős Problem %d. Start with statement.md and status.json." % n)
    write(folder / "prior_art.md", "# Prior art for Erdős Problem %d\n\n%s" % (n, "\n".join(
        "## %s\n%s\n" % (k.replace("_", " "), "\n".join("- " + x for x in v) if isinstance(v, list) else v) for k, v in pa.items())))
    if pa["verdict"] != "open":
        return record(n, "prior_art", pa["verdict"] + ": " + "; ".join(pa["evidence"][:3]))
    if pa["tractability"] < 2:
        return record(n, "no_progress", "skipped, no plausible line of attack: " + pa["attack"])

    if not wait_for_budget():
        raise KeyboardInterrupt
    old = folder / "proof.md"
    if old.exists():
        old.replace(folder / ("proof.%d.md" % time.time()))
    say("#%d attempting: %s" % (n, pa["attack"][:140]))
    stage("3/5 solver")
    s = agent("solver", folder, "Work on Erdős Problem %d. Start with statement.md, prior_art.md and notes.md if it exists." % n)
    if s["result"] == "none":
        return record(n, "no_progress", s["summary"])
    if s["result"] == "partial":
        return record(n, "partial", s["summary"])
    if not old.exists():
        return record(n, "error", "solver said full but wrote no proof.md")
    return referee(n, folder, s)


def focus_round(n):
    """One round on a focus problem: fresh targeted research, then a long solver run that builds on everything so far."""
    folder = WORK / str(n)
    folder.mkdir(parents=True, exist_ok=True)
    r = status_check(n, folder)
    if r["verdict"] == "BLOCKED":
        return record(n, "blocked", "; ".join(b["text"] for b in r["blocks"]))
    if r["verdict"] == "UNKNOWN":
        return record(n, "unknown", "could not read " + ", ".join(r["failed_sources"]))
    rounds = sum(x["outcome"] in ("no_progress", "partial", "rejected") for x in history().get(n, []))
    notes = folder / "research.md"
    heads = re.findall(r"^# Research round (\d+)", notes.read_text(encoding="utf-8"), re.M) if notes.exists() else []
    if heads and int(heads[-1]) == rounds + 1:  # this round's research is done; the limit cut off its solver
        say("#%d focus round %d: research already done, going straight to the solver" % (n, rounds + 1))
    else:
        stage("2/5 research round %d" % (rounds + 1))
        if not wait_for_budget(CFG.get("focus_start_max")):
            raise KeyboardInterrupt
        say("#%d focus round %d: researching the current obstacle and similar problems" % (n, rounds + 1))
        res = agent("researcher", folder, "Research round %d for Erdős Problem %d. Start with statement.md, notes.md, partial.md and research.md." % (rounds + 1, n))
        with open(notes, "a", encoding="utf-8") as f:
            f.write("\n\n# Research round %d (%s)\n\n%s" % (rounds + 1, time.strftime("%Y-%m-%d %H:%M"), "\n".join(
                "## %s\n%s\n" % (k.replace("_", " "), "\n".join("- " + x for x in v) if isinstance(v, list) else v) for k, v in res.items())))
        if res["verdict"] == "answered_or_claimed":
            return record(n, "prior_art", "answered_or_claimed: " + "; ".join(res["evidence"][:3]))
    if not wait_for_budget(CFG.get("focus_start_max")):  # a solver needs about 25% of the 5-hour window
        raise KeyboardInterrupt
    old = folder / "proof.md"
    if old.exists():
        old.replace(folder / ("proof.%d.md" % time.time()))
    stage("3/5 focus solver, round %d" % (rounds + 1))
    s = agent("focus_solver", folder, "Focus round %d on Erdős Problem %d. Start with statement.md, notes.md, partial.md, research.md and prior_art.md. "
              "This round started at %s and is cut off at %s (local time): to see the time, print it from a script."
              % (rounds + 1, n, time.strftime("%H:%M"), time.strftime("%H:%M", time.localtime(time.time() + CFG["roles"]["focus_solver"]["timeout_min"] * 60))))
    if s["result"] == "full":
        if not old.exists():
            return record(n, "error", "solver said full but wrote no proof.md")
        return referee(n, folder, s)
    outcome = record(n, s["result"] == "partial" and "partial" or "no_progress", "focus round %d: %s" % (rounds + 1, s["summary"]))
    recent = [x["outcome"] for x in history().get(n, []) if x["outcome"] in ("no_progress", "partial", "rejected")][-3:]
    if not s["ideas_left"] or recent == ["no_progress"] * 3:
        record(n, "exhausted", "no promising untried idea left after round %d" % (rounds + 1))
    return outcome


def referee(n, folder, s):
    say("#%d claims a full answer (%s); sending it to the referees" % (n, s["direction"]))
    reports = []
    for i in range(CFG["verifiers"]):
        room = folder / ("referee-%d-%d" % (time.time(), i + 1))
        room.mkdir()
        for f in folder.iterdir():  # the referee sees the statement, proof and scripts, never the notes
            if f.is_file() and (f.name in ("statement.md", "proof.md") or f.suffix in (".py", ".csv", ".txt", ".cnf")):
                shutil.copy(f, room)
        if not wait_for_budget():
            raise KeyboardInterrupt
        stage("4/5 referee %d of %d" % (i + 1, CFG["verifiers"]))
        v = agent("verifier", room, "Referee proof.md against statement.md.")
        write(room / "report.json", json.dumps(v, indent=1, ensure_ascii=False))
        reports.append(v)
        if v["verdict"] != "correct":
            with open(folder / "notes.md", "a", encoding="utf-8") as f:
                f.write("\n\n## Referee rejected a claimed full answer (%s)\n%s\n%s\n" % (v["verdict"], v["summary"], "\n".join("- " + x for x in v["issues"])))
            return record(n, "rejected", v["summary"])
    stage("5/5 final status check", "searching the trackers again")
    r = status_check(n, folder)  # someone may have posted an answer meanwhile
    late = "" if r["verdict"] == "CLEAR" else "\n**Status changed while working: %s.** See status.json.\n" % r["verdict"]
    dest = CAND / ("%d-%d" % (n, time.time()))
    dest.mkdir(parents=True)
    for f in folder.iterdir():
        if f.is_file() and not f.name.endswith(".log.jsonl"):
            shutil.copy(f, dest)
    write(dest / "READ-ME-FIRST.md", """# UNVERIFIED candidate answer to Erdős Problem %d (%s)
%s
Two AI referees found no error. **That is not proof.** It needs a human expert or a Lean proof before anyone calls this solved.

Before sharing it:
1. Read the forum thread by hand: https://www.erdosproblems.com/%d (the swarm may not open that site).
2. Run `python check.py %d` again.
3. Look hardest at the step the author trusted least: %s

Author's summary: %s
""" % (n, s["direction"], late, n, n, s["weakest_step"], s["summary"]))
    return record(n, "candidate", s["summary"], folder=dest.relative_to(ROOT).as_posix())


# ---------- choosing problems ----------
def due(n, hist):
    runs = hist.get(n)
    if not runs:
        return True
    if any(r["outcome"] == "candidate" for r in runs):
        return False
    if sum(r["outcome"] in ("no_progress", "partial", "rejected") for r in runs) >= CFG["max_attempts_per_problem"]:
        return False
    return time.time() - runs[-1]["at"] > CFG["cooldown_days"][runs[-1]["outcome"]] * 86400


def take():
    with lock:
        hist = history()
        active = [n for n in CFG.get("focus", []) if not {"exhausted", "candidate", "blocked", "prior_art"} & {x["outcome"] for x in hist.get(n, [])}]
        for n in active:  # focus problems come first and skip the cooldowns
            if n not in busy:
                busy.add(n)
                return n
        if CFG.get("focus_only") and len(active) >= CFG["workers"]:
            return None  # every worker has a focus problem; once one is exhausted, its worker goes back to the queue
    q = check.queue(CFG["exclude"])
    with lock:
        hist = history()
        ready = [n for n in q if n not in busy and due(n, hist)]
        ready.sort(key=lambda n: n in hist)  # untried first; the sort keeps the queue order otherwise
        if ready:
            busy.add(ready[0])
            return ready[0]


def worker(_):
    fails = 0
    while wait_for_budget():
        n = None
        try:
            n = take()
            if n is None:
                say("nothing is due; looking again in an hour")
                stopping.wait(3600)
                continue
            outcome = attempt(n)
            fails = fails + 1 if outcome == "unknown" else 0
        except LimitReached:
            say("#%s stopped by the plan limit; it will be picked up again" % n)
        except KeyboardInterrupt:
            return
        except Exception as e:
            fails += 1
            msg = "%s: %s" % (type(e).__name__, str(e)[:300])
            record(n, "error", msg) if n else say(msg)
        finally:
            with lock:
                busy.discard(n)
        if fails:
            stopping.wait(min(3600, 60 * 2 ** fails))  # back off when a site or the CLI is down


def single_instance():
    f = open(STATE / "run.lock", "a+")
    try:
        if os.name == "nt":
            import msvcrt
            f.seek(0)
            msvcrt.locking(f.fileno(), msvcrt.LK_NBLCK, 1)
        else:
            import fcntl
            fcntl.flock(f, fcntl.LOCK_EX | fcntl.LOCK_NB)
    except OSError:
        sys.exit("The swarm is already running.")
    return f


def run(problem=None):
    held = single_instance()
    if STOP.exists():
        sys.exit("A file named STOP is here. Delete it to start.")
    probe()
    threading.Thread(target=heartbeat, daemon=True).start()
    if problem:
        if not wait_for_budget():
            return
        return attempt(problem)
    say("starting %d workers; Ctrl+C to stop" % CFG["workers"])
    with ThreadPoolExecutor(CFG["workers"]) as ex:
        jobs = [ex.submit(worker, i) for i in range(CFG["workers"])]
        try:
            while not all(j.done() for j in jobs):
                time.sleep(1)
                if halted():
                    for p in list(children):
                        kill(p)
        except KeyboardInterrupt:
            stopping.set()
            for p in list(children):
                kill(p)
    say("stopped")
    held.close()


def status():
    hist = history()
    last = {n: r[-1] for n, r in hist.items()}
    counts = {}
    for r in last.values():
        counts[r["outcome"]] = counts.get(r["outcome"], 0) + 1
    print("Problems looked at: %d   %s" % (len(hist), "  ".join("%s %d" % x for x in sorted(counts.items()))))
    if USAGE.exists():
        for k, w in json.loads(USAGE.read_text(encoding="utf-8"))["windows"].items():
            print("Usage %s: %.0f%%, resets %s" % (k, 100 * w["used"], time.strftime("%a %b %d %H:%M", time.localtime(w["resets"]))))
    for n, r in sorted(last.items(), key=lambda x: x[1]["at"])[-15:]:
        print("  #%-5d %-12s %s" % (n, r["outcome"], r["note"][:110].replace("\n", " ")))
    for d in sorted(CAND.glob("*")) if CAND.exists() else []:
        print("CANDIDATE to read:", d)


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf-8")
    STATE.mkdir(parents=True, exist_ok=True)
    a = sys.argv[1:]
    if a == ["status"]:
        status()
    elif a == ["watch"]:
        watch()
    elif a == ["run"]:
        run()
    elif len(a) == 3 and a[:2] == ["run", "--problem"]:
        run(int(a[2]))
    else:
        print(__doc__)
