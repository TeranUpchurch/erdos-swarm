# Checkpoint for Erdős #628

**Date:** 2026-12-31 (UTC).

**Latest status:** active; partial results in a 115-file Lean 4 development, general problem open.

**Read first:** [partial.md](partial.md), [notes.md](notes.md), [prior_art.md](prior_art.md).

**Next step:** Finish the 12-regular case of claw-free double-critical k = 9 (everything else in that case is Lean-checked, file #115). The two-vertex SAT model [`work/628/scripts/sat_k9_reg12_2v.py`](../../work/628/scripts/sat_k9_reg12_2v.py) (now on `main`) has ruled out the patterns P4 and P2, edge weight d = 4, and H-degree above 3. The last cases (pattern Z, d in {2, 3}) are split into 16 cubes each: 12/16 (d = 3) and 8/16 (d = 2) are UNSAT, and the rest are running on GitHub Actions (`erdos628-pysat.yml`). Details are in item 0 of [`work/628/HANDOFF.md`](../../work/628/HANDOFF.md). New on 2026-12-31: assuming the quasi-line case (Balogh–Kostochka–Prince–Stiebitz 2009), a counterexample has a vertex whose neighbourhood non-adjacency graph has an odd cycle. The SAT model rules out odd girth 7, 9 and 11 using only local constraints, so **the only open case is odd girth 5** (an induced 5-wheel), which runs with the class count (pattern Z). After that, the job is to turn the cores into a human proof and then Lean.

**Claim:** `coordination/claims/erdos-628.json`, team `laptop-628-tihany`. Work from `main`.

**Verification:** AI-assisted and unverified unless stated as Lean-checked in `partial.md`.
