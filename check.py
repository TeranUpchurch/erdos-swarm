"""Is an Erdos problem still unanswered and unclaimed? Uses no AI tokens.

  python check.py 9          full check of one problem
  python check.py --list     the candidate queue from the bulk sources

BLOCKED = some source says solved, claimed or being worked on right now.
UNKNOWN = a required source could not be read. Never treated as clear.
CLEAR   = nothing found; "leads" still have to be read by the prior-art agent.
"""
import json, os, re, subprocess, sys, threading, time, urllib.parse
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

ROOT = Path(__file__).resolve().parent
CACHE = ROOT / ".cache"
UA = "erdos-status-check/1.0"
BULK_HOURS = 6
OPEN_STATES = {"open", "falsifiable", "verifiable", "decidable"}
RAW = "https://raw.githubusercontent.com/"
_locks, _guard = {}, threading.Lock()
_gh_lock, _gh_last = threading.Lock(), [0.0]


class NotFound(Exception):
    pass


def fetch(url, timeout=20, tries=2):
    """Uses curl: Python on Windows can pick an expired root from the system store. curl still verifies TLS."""
    for i in range(tries):
        r = subprocess.run(["curl", "-sSL", "--compressed", "-m", str(timeout), "-A", UA, "-w", "\n%{http_code}", url],
                           capture_output=True, timeout=timeout + 10)
        body, _, code = r.stdout.decode("utf-8", "replace").rpartition("\n")
        if r.returncode == 0 and code == "200":
            return body
        if code == "404":
            raise NotFound(url)
        if i < tries - 1:
            time.sleep(3)
    raise RuntimeError("HTTP %s %s" % (code, r.stderr.decode("utf-8", "replace").strip()[:120]))


def gh(*args):
    r = subprocess.run(["gh", "api", *args], capture_output=True, text=True, encoding="utf-8", timeout=60)
    if r.returncode:
        raise RuntimeError("gh: " + r.stderr.strip()[:150])
    return r.stdout


def gh_search(kind, q):
    """GitHub allows 30 searches a minute, shared by everything on this account. Space them out, and wait if limited."""
    for i in range(3):
        with _gh_lock:
            time.sleep(max(0, 2.2 - (time.time() - _gh_last[0])))
            _gh_last[0] = time.time()
            try:
                return json.loads(gh("-X", "GET", "search/" + kind, "-f", "q=" + q, "-f", "per_page=30"))["items"]
            except RuntimeError as e:
                if i == 2 or not re.search(r"rate limit|HTTP 429|HTTP 403", str(e)):
                    raise
                time.sleep(25)


def cached(name, producer):
    with _guard:
        lock = _locks.setdefault(name, threading.Lock())
    with lock:
        f = CACHE / name
        if f.exists() and time.time() - f.stat().st_mtime < BULK_HOURS * 3600:
            return f.read_text(encoding="utf-8")
        text = producer()
        CACHE.mkdir(exist_ok=True)
        tmp = f.with_suffix(".tmp")
        tmp.write_text(text, encoding="utf-8")
        os.replace(tmp, f)
        return text


# ---------- bulk sources ----------
def ledger_index():
    items = json.loads(cached("ledger.json", lambda: fetch("https://erdosledger.com/api/problems")))["items"]
    return {int(x["id"]): x for x in items}


def community_db():
    text = cached("problems.yaml", lambda: fetch(RAW + "teorth/erdosproblems/main/data/problems.yaml"))
    out = {}
    for b in re.split(r"(?m)^- number: ", text)[1:]:
        def state(key):
            m = re.search(r"(?m)^  %s:\n    state: \"([^\"]*)\"" % key, b)
            return m.group(1) if m else ""
        def num(key):
            m = re.search(r"(?m)^    %s: (\d+)" % key, b)
            return int(m.group(1)) if m else 0
        prize = re.search(r'(?m)^  prize: "([^"]*)"', b)
        out[int(re.match(r'"?(\d+)', b).group(1))] = {
            "status": state("status"), "informal": state("informal_status"), "formalized": state("formalized"),
            "posts": num("posts"), "proof_claims": num("proof_claims"), "prize": prize.group(1) if prize else "no"}
    return out


def daily_board():
    html = cached("board.html", lambda: fetch("https://erdosproblemaday.com/board"))
    return {int(n): s.split(" · ")[0].strip() for n, s in re.findall(r'title="#(\d+): ([^"]*)"', html)}


def plasma_paths():
    tree = cached("plasma_paths.txt", lambda: gh(
        "repos/plasma-ai/erdos/git/trees/main?recursive=1", "--jq",
        r'if .truncated then error("truncated") else .tree[].path | select(test("^wiki/problems/[^/]+/E[0-9]+/")) end'))
    return tree.split()


def bulk_block(n, ledger, db, board):
    """Reasons the bulk data alone rules a problem out."""
    why = []
    l, d, b = ledger.get(n), db.get(n), board.get(n)
    if not l or not d or not b:
        return ["missing from a bulk source"]
    if l["group"] != "open":
        why.append("Erdos Ledger: " + l["status"])
    if d["informal"] not in OPEN_STATES or d["status"] not in OPEN_STATES:
        why.append("erdosproblems database: " + d["status"])
    if d["proof_claims"]:
        why.append("erdosproblems.com forum: %d proof claim(s)" % d["proof_claims"])
    if b not in OPEN_STATES:
        why.append("erdosproblemaday: " + b)
    return why


def queue(exclude=()):
    """Bulk-clear problems, most neglected first."""
    with ThreadPoolExecutor(3) as ex:
        ledger, db, board = [f.result() for f in [ex.submit(g) for g in (ledger_index, community_db, daily_board)]]
    if min(len(ledger), len(db), len(board)) < 1000:
        raise RuntimeError("a bulk source looks incomplete; not trusting it")
    ns = [n for n in ledger if n not in exclude and not bulk_block(n, ledger, db, board)]
    def score(n):
        d = db[n]
        return (d["posts"] + (10 if d["prize"] != "no" else 0), n)
    return sorted(ns, key=score)


# ---------- per-problem sources; each returns [(level, text, url)] ----------
def mentions(text, n):
    return re.search(r"erd[oöő]+s[^0-9\n]{0,24}0*%d(?!\d)" % n, text or "", re.I)


def src_bulk(n):
    return [("claimed", w, "") for w in bulk_block(n, ledger_index(), community_db(), daily_board())]


def src_ledger(n):
    d = json.loads(fetch("https://erdosledger.com/api/problems/%d" % n))
    out = []
    if d["group"] != "open":
        out.append(("settled", "Ledger status " + d["status"], d["canonical"]))
    for c in d.get("claims") or []:
        dead = c.get("status") in ("withdrawn", "rejected", "refuted")
        out.append(("lead" if dead or c.get("scope") == "partial" else "claimed", "Ledger claim (%s, %s, %s): %s by %s" % (
            c.get("status"), c.get("claim"), c.get("scope"), c.get("title"), ", ".join(c.get("authors") or [])), d["canonical"]))
    for r in d.get("reports") or []:
        out.append(("lead", "Ledger report %s, %s (%s): %s" % (
            r.get("date"), r.get("people"), r.get("part"), (r.get("result") or "")[:300]), r.get("url") or ""))
    return out


def src_plasma(n):
    paths = [p for p in plasma_paths() if "/E%04d/" % n in p]
    page = next(p for p in paths if re.search(r"/E\d+/_index\.md$", p))
    text = fetch(RAW + "plasma-ai/erdos/main/" + page)
    url = "https://erdosproblems.ai/problems/%d" % n
    get = lambda k: (re.search(r"(?m)^%s: *(\S+)" % k, text) or [None, "?"])[1]
    status, claim, out = get("status"), get("claim"), []
    if status != "open" or claim not in ("none", "partial"):
        out.append(("claimed", "plasma-ai/erdos: status %s, claim %s" % (status, claim), url))
    return out + [("lead", "plasma-ai claim page " + p.rsplit("/claims/")[-1], RAW + "plasma-ai/erdos/main/" + p)
                  for p in paths if "/claims/" in p and not p.endswith("_index.md")][:12]


def src_lefttosolve(n):
    j = json.loads(fetch("https://lefttosolve.com/api/problems?q=" + urllib.parse.quote("Erdos%d.erdos_%d" % (n, n))))
    items = [x for x in j["items"] if x["id"].startswith("Erdos%d." % n) or re.fullmatch(r"erdos-%d(\..*)?" % n, x["id"])]
    out = []
    for x in items:
        main = ".variants." not in x["id"] and ".variant." not in x["id"]
        url = "https://lefttosolve.com/p/" + x["id"]
        flags = [k for k in ("solved", "claimed", "pending", "liveAgents") if x.get(k)]
        if flags and main and x.get("kind") != "warmup":
            out.append(("active" if flags == ["liveAgents"] else "claimed", "Left to Solve %s: %s" % (x["id"], ", ".join(flags)), url))
        elif flags:
            out.append(("lead", "Left to Solve variant %s: %s" % (x["id"], ", ".join(flags)), url))
    return out


def src_formal_conjectures(n):
    path = "google-deepmind/formal-conjectures/main/FormalConjectures/ErdosProblems/%d.lean" % n
    try:
        text = fetch(RAW + path)
    except NotFound:
        return []
    out = []
    for m in re.finditer(r"@\[category research solved((?:(?!@\[).)*?)\]\s*(?:theorem|lemma) +(\S+)", text, re.S):
        name = m.group(2)
        main = re.fullmatch(r"erdos_%d(\.parts\..*|\.[ivx]+)?" % n, name)
        out.append(("settled" if main else "lead", "formal-conjectures marks %s solved" % name, "https://github.com/" + path.replace("/main/", "/blob/main/")))
    return out


REPOS = ("lefttosolve2/open-math-agents google-deepmind/formal-conjectures TheJustinSunPrize/awards "
         "1337isnot1337/solved-conjectures teorth/erdosproblems the-omega-institute/trureturing "
         "plasma-ai/erdos PrincipiaMathOrg/math-solutions")


def src_github_prs(n):
    scope, seen, out = " ".join("repo:" + r for r in REPOS.split()), set(), []
    for phrase in ('"erdos_%d"' % n, '"Erdős Problem %d"' % n, '"Erdos %d"' % n):
        for x in gh_search("issues", phrase + " " + scope):
            if x["html_url"] in seen or not mentions(x["title"] + "\n" + (x["body"] or ""), n):
                continue
            seen.add(x["html_url"])
            merged = (x.get("pull_request") or {}).get("merged_at")
            state = "merged" if merged else x["state"]
            out.append(("lead", "GitHub %s: %s (%s)" % (state, x["title"][:140], x["created_at"][:10]), x["html_url"]))
    return out[:20]


def src_github_repos(n):
    out = []
    for x in gh_search("repositories", "erdos %d in:name,description" % n):
        if mentions(x["full_name"] + "\n" + (x["description"] or ""), n):
            out.append(("lead", "GitHub repo %s: %s" % (x["full_name"], (x["description"] or "")[:200]), x["html_url"]))
    return out[:20]


def src_catalogues(n):
    out = []
    for name, url in (("solved-conjectures", RAW + "1337isnot1337/solved-conjectures/main/CONTENTS.md"),
                      ("openai-math", RAW + "openai/math/main/CONTENTS.md")):
        text = cached(name + ".md", lambda: fetch(url))
        out += [("lead", name + " catalogue: " + line.strip()[:260], url) for line in text.splitlines() if mentions(line, n)][:4]
    return out


def src_palomar(n):
    j = json.loads(fetch("https://data.palomar-registry.org/api/v1/results?q=erdos%20" + str(n)))
    return [("lead", "Palomar: " + str(e.get("title") or e.get("abstract"))[:240], "https://data.palomar-registry.org/api/v1/results?q=erdos%20" + str(n))
            for e in j["entries"] if mentions(json.dumps(e, ensure_ascii=False), n)][:6]


def src_datacite(n):
    j = json.loads(fetch("https://api.datacite.org/dois?page%5Bsize%5D=50&query=" + urllib.parse.quote('"Erdos Problem %d"' % n), 30, 1))
    out = []
    for x in j["data"]:
        a = x["attributes"]
        t = " ".join(y.get("title", "") for y in a["titles"])
        if mentions(t, n):
            out.append(("lead", "DataCite/Zenodo %s: %s" % (a["created"][:10], t[:200]), a.get("url") or ""))
    return out[:12]


def src_arxiv(n):
    x = fetch("https://export.arxiv.org/api/query?max_results=15&search_query=" + urllib.parse.quote('all:"Erdos problem %d" OR all:"Erdos problem #%d"' % (n, n)), 15, 1)
    if "<feed" not in x:
        raise RuntimeError("arXiv did not return a feed")
    out = []
    for e in re.findall(r"<entry>(.*?)</entry>", x, re.S):
        g = lambda k: re.sub(r"\s+", " ", re.search(r"<%s>(.*?)</%s>" % (k, k), e, re.S).group(1)).strip()
        if mentions(g("title") + "\n" + g("summary"), n):
            out.append(("lead", "arXiv %s: %s" % (g("published")[:10], g("title")), g("id")))
    return out


def src_hexagon(n):
    j = json.loads(fetch("https://hexagonmath.org/api/v1/works?per_page=50&q=erdos%20" + str(n)))
    return [("lead", "hexagonmath: " + str(w.get("title"))[:200], "https://hexagonmath.org/api/v1/works/%s" % w.get("id"))
            for w in j["works"] if mentions(json.dumps(w, ensure_ascii=False), n)][:8]


REQUIRED = {"bulk": src_bulk, "ledger": src_ledger, "plasma": src_plasma, "lefttosolve": src_lefttosolve,
            "formal_conjectures": src_formal_conjectures, "github_prs": src_github_prs, "github_repos": src_github_repos}
OPTIONAL = {"catalogues": src_catalogues, "palomar": src_palomar, "datacite": src_datacite, "arxiv": src_arxiv, "hexagon": src_hexagon}


def check(n):
    sources = {**REQUIRED, **OPTIONAL}
    found, failed = [], {}
    with ThreadPoolExecutor(len(sources)) as ex:
        jobs = {k: ex.submit(f, n) for k, f in sources.items()}
        for k, j in jobs.items():
            try:
                found += [{"source": k, "level": a, "text": b, "url": c} for a, b, c in j.result()]
            except Exception as e:
                failed[k] = "%s: %s" % (type(e).__name__, str(e)[:160])
    blocks = [f for f in found if f["level"] != "lead"]
    verdict = "BLOCKED" if blocks else "UNKNOWN" if set(failed) & set(REQUIRED) else "CLEAR"
    return {"problem": n, "verdict": verdict, "checked_at": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
            "blocks": blocks, "leads": [f for f in found if f["level"] == "lead"], "failed_sources": failed}


def main():
    sys.stdout.reconfigure(encoding="utf-8")
    if sys.argv[1:] == ["--list"]:
        q = queue(json.loads((ROOT / "config.json").read_text(encoding="utf-8"))["exclude"])
        print(len(q), "problems pass the bulk filter:\n" + ", ".join(map(str, q)))
        return
    for n in map(int, sys.argv[1:]):
        t = time.time()
        r = check(n)
        print("#%d %s  (%.0fs)" % (n, r["verdict"], time.time() - t))
        for f in r["blocks"] + r["leads"]:
            print("  [%s] %s\n      %s" % (f["level"], f["text"], f["url"]))
        for k, v in r["failed_sources"].items():
            print("  [not read] %s: %s" % (k, v))


if __name__ == "__main__":
    main()
