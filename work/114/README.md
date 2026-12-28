# Erdős Problem 114 — Formalization Progress (Lean 4 / Left to Solve)

Tracking ongoing Lean 4 formalization work on Erdős Problem 114 (Erdős–Herzog–Piranian lemniscate length conjecture) in the `R2.H4` (`8 ≤ n ≤ 15`) frontier of [`lefttosolve2/open-math-agents`](https://github.com/lefttosolve2/open-math-agents).

## Verified & Submitted Pull Requests (Kernel-Accepted)
- **Batch 1 (3 degree-7 proofs):** https://github.com/lefttosolve2/open-math-agents/pull/382319 (`OPEN`, kernel `ACCEPTED`)
- **`deg=8 H2` direct proof:** https://github.com/lefttosolve2/open-math-agents/pull/390787 (`OPEN`, kernel `ACCEPTED`, axioms within `propext, Classical.choice, Quot.sound`)

## Full Staged Lean 4 Progress Archive
- **Branch:** https://github.com/TeranUpchurch/open-math-agents/tree/erdos114-r2h4-progress/erdos114_progress
- Contains **137 Lean 4 files (31.90 MB)** covering all 52/52 `R2.H4` frontier leaves (`tools/lint.py` clean, `≤ 512 KiB`, zero `sorry`/`admit`/`axiom`).
- **Note:** Only files listed under *Verified & Submitted Pull Requests* above have completed local Lean 4 kernel compilation (`tools/oma.sh check`). All remaining staged files are being compiled and batch-submitted sequentially through local `lake`.

## Immediate Verification Queue (Live-Open on Upstream `main`)
1. Direct proofs (no reduction collisions): `P34` (`n=9 B_homotopy`), `deg=9 H2`, `deg=14 H2`, `P16` (`n=8` Gronwall tail), `P36` (`n=9` Gronwall tail).
2. Untouched (`R1=False`) reductions backed by proved `main` code: `P1` & `P2` (`loewner_N_bound`, 10 files), `P7.R1.H1` & `P7.R1.H2` (10 files), and `P15.R2` (3 files).
