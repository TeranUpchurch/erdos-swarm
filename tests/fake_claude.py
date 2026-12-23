"""Stands in for the claude command: answers according to FAKE_PLAN in the test's home folder."""
import json, os, sys, time
from pathlib import Path
a = sys.argv
role = "probe" if "--append-system-prompt-file" not in a else Path(a[a.index("--append-system-prompt-file") + 1]).stem
sys.stdin.read()
plan = json.loads((Path(os.environ["ERDOS_HOME"]) / "plan.json").read_text())
def rate(used, status="allowed"):
    print(json.dumps({"type": "rate_limit_event", "rate_limit_info": {"status": status, "rateLimitType": "five_hour", "resetsAt": time.time() + 500,
          "unifiedWindows": {"five_hour": {"utilization": used, "resetsAt": time.time() + 500}}}}))
step = plan.get(role, "ok")
if step == "limit":
    rate(1.0, "rejected"); sys.exit(1)
rate(plan.get("used", 0.1))
if step == "crash":
    print("boom"); sys.exit(1)
if role in ("solver", "focus_solver") and step["result"] == "full":
    Path("proof.md").write_text("proof"); Path("notes.md").write_text("private notes")
if role == "verifier":
    assert not Path("notes.md").exists() and Path("proof.md").exists()
if role != "probe":
    print(json.dumps({"type": "result", "is_error": False, "structured_output": step}))
