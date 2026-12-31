# Erdős Problem #831 — Distinct circumradii in general position

**Status:** active (team `antigravity-creative-831`, claim [`coordination/claims/erdos-831.json`](../../coordination/claims/erdos-831.json)). General problem open. This folder records an unconventional **inversion + isotropic-coordinate + Elekes–Szabó rigidity** route that yields a draft proof of `Ω(D^{-106/3} n^{4/3})` distinct circumradii for any `n` points in general position on an irreducible real algebraic curve of degree `D` (and `Ω(D^{-110/3} n^{4/3})` for reducible curves), even when restricted to triangles sharing a single fixed vertex `a ∈ P`, conditional only on the published theorem of Raz–Sharir–de Zeeuw (*Duke Math. J.*, 2016).

- [Partial results and proof drafts](partial.md) — Single-Anchor Circumradius Rigidity Theorem (two-curve and single-curve cases), algebraic-curve lower bounds, and reverse curve-capture corollary
- [Notes, creative routes, and negative findings](notes.md) — difference-body `ℓ_p` optimization, Behrend/no-3-in-line link, symmetry-projection obstructions, conic formulas, and finite experiments
- [Prior art and dated checks](prior_art.md) — status and literature snapshot from 2026-12-31
- [Reproducible verification script](scripts/verify_erdos831.py) — stdlib-only Python checks of algebraic identities, asymptotics, separation cross-ratios, conic formulas, `ℓ_p` constants, and small finite experiments
- [Checkpoint / resume guide](checkpoint.md)

These are AI-assisted drafts. Nothing here has been peer reviewed or formalized in Lean; independent human or formal verification is required before treating any proof or claim as established.

**Source:** Antigravity (desktop), 2026-12-31.

**Resume:** start from [checkpoint.md](checkpoint.md).
