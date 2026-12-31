# Erdős Problem #831 — Distinct circumradii in general position

**Status:** active (team `antigravity-creative-831`, claim [`coordination/claims/erdos-831.json`](../../coordination/claims/erdos-831.json)). General problem open. This folder records an unconventional **inversion + isotropic-coordinate + Elekes–Szabó rigidity** route that yields a draft proof of `Ω(D^{-106/3} n^{4/3})` distinct circumradii for any `n` points in general position on an irreducible real algebraic curve of degree `D` (and `Ω(D^{-110/3} n^{4/3})` for reducible curves), even when restricted to triangles sharing a single fixed vertex `a ∈ P`, conditional only on the published theorem of Raz–Sharir–de Zeeuw (*Duke Math. J.*, 2016).

- [Partial results and proof drafts](partial.md) — Single-Anchor Circumradius Rigidity Theorem (two-curve and single-curve cases), algebraic-curve lower bounds, reverse curve-capture corollary (AI-audited 2026-12-31, 0 fatal errors, 4 clarifications applied)
- [Notes, creative routes, and negative findings](notes.md) — single-anchor energy `E_1^{(0)}(Q)` + `G(u(a) + v(b))` obstruction, `srfahd` `n^{5/4}` ceiling, Erdős #104 / Solymosi `2612.46499` analysis, `h_GP*(m)` experiments, difference-body `ℓ_p`/asymmetric/lens optimization, exact 2D `|D(K)| = 3|K||K - K| - 3|K|²` proof, Behrend link, symmetry obstructions, and conic formulas
- [Prior art and dated checks](prior_art.md) — status, novelty checks (`srfahd/erdos-831`, `erdos-827`, Ledger/Zenodo, Solymosi `2612.46499`, Erdős #104), and literature snapshot from 2026-12-31
- [Reproducible verification script](scripts/verify_erdos831.py) — stdlib-only Python checks of algebraic identities, asymptotics, separation cross-ratios, conic/log-spiral formulas, `ℓ_p` & SZ (2017) constants, exact 2D `|D(K)|` identities, and small finite experiments
- [Checkpoint / resume guide](checkpoint.md)

These are AI-assisted drafts. Nothing here has been peer reviewed or formalized in Lean; independent human or formal verification is required before treating any proof or claim as established.

**Source:** Antigravity (desktop), 2026-12-31.

**Resume:** start from [checkpoint.md](checkpoint.md).
