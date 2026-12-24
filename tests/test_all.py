"""python tests/test_all.py   (offline, no AI usage)"""
import json, os, shutil, sys, tempfile, time, unittest
from pathlib import Path
SRC = Path(__file__).resolve().parent.parent
HOME = Path(tempfile.mkdtemp(prefix="erdos-test-"))
os.environ["ERDOS_HOME"] = str(HOME)
sys.path.insert(0, str(SRC))
shutil.copytree(SRC / "prompts", HOME / "prompts")
cfg = json.loads((SRC / "config.json").read_text())
cfg["claude_cmd"] = [sys.executable, str(SRC / "tests" / "fake_claude.py")]
(HOME / "config.json").write_text(json.dumps(cfg))
import check, swarm
swarm.STATE.mkdir()

PA = dict(verdict="open", evidence=[], not_checked=[], known_results=[], literature=[], open_steps=[], failed_approaches=[], tractability=3, attack="x")
FULL = dict(result="full", direction="proved", summary="s", weakest_step="w")
OK = dict(verdict="correct", issues=[], summary="fine")
CLEAR = {"verdict": "CLEAR", "leads": [], "blocks": [], "failed_sources": {}}


class Pipeline(unittest.TestCase):
    n = 100
    def go(self, status=CLEAR, **plan):
        Pipeline.n += 1
        swarm.USAGE.unlink(missing_ok=True)
        (HOME / "plan.json").write_text(json.dumps({"prior_art": PA, "solver": FULL, "verifier": OK, **plan}))
        check.check = lambda n: status
        check.ledger_index = lambda: {self.n: {"statement": "Is it?"}}
        return swarm.attempt(self.n)

    def test_candidate(self):
        self.assertEqual(self.go(), "candidate")
        d = HOME / swarm.history()[self.n][-1]["folder"]
        self.assertTrue((d / "proof.md").exists() and "not proof" in (d / "READ-ME-FIRST.md").read_text(encoding="utf-8"))
        self.assertFalse(swarm.due(self.n, swarm.history()))
    def test_referee_rejects(self):
        self.assertEqual(self.go(verifier=dict(verdict="gap", issues=["step 2"], summary="bad")), "rejected")
        self.assertIn("step 2", (swarm.WORK / str(self.n) / "notes.md").read_text(encoding="utf-8"))
    def test_blocked(self):
        self.assertEqual(self.go(status={**CLEAR, "verdict": "BLOCKED", "blocks": [{"text": "solved"}]}, prior_art="crash"), "blocked")
    def test_source_down_is_not_clear(self):
        self.assertEqual(self.go(status={**CLEAR, "verdict": "UNKNOWN", "failed_sources": {"ledger": "x"}}, prior_art="crash"), "unknown")
    def test_answered_and_unsure_stop(self):
        for v in ("answered_or_claimed", "unsure"):
            self.assertEqual(self.go(prior_art={**PA, "verdict": v}, solver="crash"), "prior_art")
    def test_hopeless_skipped(self):
        self.assertEqual(self.go(prior_art={**PA, "tractability": 1}, solver="crash"), "no_progress")
    def test_none(self):
        self.assertEqual(self.go(solver={**FULL, "result": "none"}), "no_progress")
        self.assertFalse(swarm.due(self.n, swarm.history()))
    def test_limit_is_not_an_attempt(self):
        with self.assertRaises(swarm.LimitReached):
            self.go(solver="limit")
        self.assertNotIn(self.n, swarm.history())
        self.assertGreater(swarm.paused_until(), time.time())
    def test_crash(self):
        with self.assertRaises(RuntimeError):
            self.go(solver="crash")
    def test_focus(self):
        RES = dict(verdict="open", evidence=[], findings=["paper"], similar_problems=[], techniques=[], ideas=["idea"], not_checked=[])
        def go(n, **plan):
            swarm.busy.clear()
            swarm.CFG["focus"] = [n]
            (HOME / "plan.json").write_text(json.dumps({"prior_art": "crash", "researcher": RES, "verifier": OK, **plan}))
            check.check = lambda n: CLEAR
            check.ledger_index = lambda: {n: {"statement": "Is it?"}}
            return swarm.attempt(n)
        try:
            self.assertEqual(go(900, focus_solver={**FULL, "ideas_left": True}), "candidate")
            self.assertEqual(go(901, focus_solver={**FULL, "result": "partial", "ideas_left": True}), "partial")
            self.assertIn("paper", (swarm.WORK / "901" / "research.md").read_text(encoding="utf-8"))
            swarm.busy.clear()
            self.assertEqual(swarm.take(), 901)  # still a focus problem: no cooldown
            with open(swarm.WORK / "901" / "research.md", "a", encoding="utf-8") as f:
                f.write("\n# Research round 2 (now)\n")  # done before a limit cut-off: not redone
            self.assertEqual(go(901, researcher="crash", focus_solver={**FULL, "result": "none", "ideas_left": True}), "no_progress")
            self.assertEqual(go(901, focus_solver={**FULL, "result": "none", "ideas_left": False}), "no_progress")
            self.assertEqual(swarm.history()[901][-1]["outcome"], "exhausted")
            self.assertEqual(go(902, researcher={**RES, "verdict": "answered_or_claimed"}, focus_solver="crash"), "prior_art")
        finally:
            swarm.CFG["focus"] = []
            swarm.busy.clear()
    def test_live_view(self):
        swarm.here.n = 62
        swarm.stage("3/5 solver")
        swarm.doing({"type": "assistant", "message": {"content": [{"type": "tool_use", "name": "Bash", "input": {"command": "python x.py"}}]}})
        beat = {"at": time.time(), "workers": 2, "paused_until": 0, "active": list(swarm.active.values())}
        swarm.ACTIVE.write_text(json.dumps(beat))
        text = "\n".join(swarm.view())
        for want in ("RUNNING   1 of 2", "#62  3/5 solver", "Bash: python x.py"):
            self.assertIn(want, text)
        swarm.stage()
        self.assertEqual(swarm.active, {})
        swarm.ACTIVE.write_text(json.dumps({**beat, "at": 0}))
        log = swarm.WORK / "63" / "solver.log.jsonl"
        log.parent.mkdir(parents=True, exist_ok=True)
        log.write_text(json.dumps({"type": "assistant", "message": {"content": [{"type": "tool_use", "name": "Read", "input": {"file_path": "notes.md"}}]}}))
        self.assertIn("Read: notes.md", "\n".join(swarm.view()))
        real, swarm.from_logs = swarm.from_logs, lambda: []
        try:
            self.assertIn("NOT RUNNING", "\n".join(swarm.view()))
        finally:
            swarm.from_logs = real
    def test_publish(self):
        import subprocess
        bare = HOME / "remote.git"
        subprocess.run(["git", "init", "-q", "--bare", str(bare)], check=True)
        for c in (["init", "-q", "-b", "main"], ["config", "user.name", "t"], ["config", "user.email", "t@example.invalid"], ["remote", "add", "origin", str(bare)]):
            swarm.git(*c)
        try:
            d = swarm.WORK / "999"
            d.mkdir(parents=True, exist_ok=True)
            (d / "notes.md").write_text("fine")
            (d / "leak.md").write_text("token gh" + "p_" + "a" * 36)
            (d / "path.md").write_text("see " + str(Path.home() / "x"))
            (d / "solver.log.jsonl").write_text("{}")
            swarm.record(999, "partial", r"a | b C:\Users\Someone\x")
            self.assertNotIn("Someone", swarm.LOG.read_text(encoding="utf-8"))
            names = subprocess.run(["git", "--git-dir", str(bare), "ls-tree", "-r", "--name-only", "main"], capture_output=True, text=True).stdout.split()
            self.assertIn("work/999/notes.md", names)
            self.assertIn("RESULTS.md", names)
            for bad in ("leak.md", "path.md", "solver.log.jsonl"):
                self.assertNotIn("work/999/" + bad, names)
        finally:
            (HOME / ".git").rename(HOME / "old.git")
    def test_early_reset_is_noticed(self):
        (HOME / "plan.json").write_text(json.dumps({"used": 0.01}))
        swarm.save_usage({"unifiedWindows": {"five_hour": {"utilization": 0.96, "resetsAt": time.time() + 99999}}})
        os.utime(swarm.USAGE, (0, 0))
        real, swarm.stopping.wait = swarm.stopping.wait, lambda s: None
        try:
            self.assertTrue(swarm.wait_for_budget())
        finally:
            swarm.stopping.wait = real
        self.assertFalse(swarm.paused_until())
    def test_usage_threshold(self):
        for used, paused in ((0.79, False), (0.96, True)):
            swarm.save_usage({"unifiedWindows": {"seven_day": {"utilization": used, "resetsAt": time.time() + 99}}})
            self.assertEqual(bool(swarm.paused_until()), paused)
        swarm.save_usage({"unifiedWindows": {"seven_day": {"utilization": 0.96, "resetsAt": time.time() - 1}}})
        self.assertFalse(swarm.paused_until())


class Checker(unittest.TestCase):
    real = staticmethod(check.check)
    def verdict(self, req, opt=lambda n: []):
        check.REQUIRED, check.OPTIONAL = {"a": req}, {"b": opt}
        return Checker.real(1)["verdict"]
    def boom(self, n):
        raise RuntimeError
    def test_verdicts(self):
        self.assertEqual(self.verdict(lambda n: []), "CLEAR")
        self.assertEqual(self.verdict(lambda n: [("lead", "", "")]), "CLEAR")
        self.assertEqual(self.verdict(lambda n: [], self.boom), "CLEAR")
        self.assertEqual(self.verdict(self.boom), "UNKNOWN")
        self.assertEqual(self.verdict(self.boom, lambda n: [("claimed", "", "")]), "BLOCKED")
    def test_mentions(self):
        for t, y in (("Erdős Problem #97", 1), ("erdos-97-x", 1), ("Erdos97.erdos_97", 1), ("Erdos problem 970", 0), ("Erdos 1097", 0)):
            self.assertEqual(bool(check.mentions(t, 97)), bool(y), t)


if __name__ == "__main__":
    try:
        unittest.main(exit=False)
    finally:
        shutil.rmtree(HOME, ignore_errors=True)
