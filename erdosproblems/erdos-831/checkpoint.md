# Checkpoint for Erdős #831 (distinct circumradii)

**Date:** 2026-12-31 (UTC). **Claim:** [`coordination/claims/erdos-831.json`](../../coordination/claims/erdos-831.json), team `antigravity-creative-831`, status `active`.

**Target:** Estimate `h(n)`, the minimum number of distinct circumradii determined by `n` points in `ℝ²` in general position. Creative route: fix one vertex `a = (0, 0)`, invert in the unit circle (`R(0, p₁, p₂) = 1 / (2 d(0, \overline{p₁* p₂*}))`), and classify all degenerate algebraic curve pairs in isotropic coordinates `(Z, W)` to invoke Raz–Sharir–de Zeeuw (2016).

- **Done (Part 1 — Creative route & draft theorem):**
  - Screened open unclaimed problems; verified `#831` is CLEAR (`check.py 831`, Ledger, `formal-conjectures/831.lean`, PR `#261603`, `coordination/claims/`).
  - Verified exact statements of Theorems 1.1–1.3 in `arXiv:1504.05012v1` (RSdZ 2016) and Theorems 1.1–1.2 in `arXiv:1308.0177v4` (Pach–de Zeeuw 2017).
  - Drafted complete proof of the **Single-Anchor Circumradius Rigidity Theorem** (Theorem 1), **Theorem 2** (`Ω(D^{-106/3} n^{4/3})` single-curve and `Ω_D(min(m^{2/3} n^{2/3}, m², n²))` two-curve bounds), and **Corollaries 1–2** in [partial.md](partial.md).
- **Done (Part 2 — Audit & novelty check, 2026-12-31):**
  - Line-by-line AI audit of [partial.md](partial.md): zero fatal bugs found; 4 minor wording/rigor clarifications applied (Pair 1a `c < 0`, Case II-B Case 1 `μ₁, μ₂` sign, Theorem 2 small-`m, n` threshold and `deg(F) ≤ 9 D²` constructible-complement proof). Lean/`elan` is not installed/accessible in this environment.
  - Full novelty check against `srfahd/erdos-831` (`comparison.md`, `incidence.md`, `SUBMISSION.md`, refs `6zu3bg` & `phr8fb`), `srfahd/erdos-827/thresholds.md`, and `erdosledger.com/api/problems/831` (9 reports incl. Yi Yu's three Dec 2026 Zenodo deposits `24706262`, `24738666`, `24738671`): **0 overlap** ([prior_art.md](prior_art.md) §4).
- **Done (Part 3 — General #831 lower & upper bounds, 2026-12-31):**
  - Replaced `srfahd`'s unreviewed incidence theorems with published **Sharir–Zahl (2017)** Theorem 1.3 (`arXiv:1604.07877`, confirmed via web summaries) inside `srfahd`'s `nested.md`/`thresholds.md` framework: `d = 66/205`, `W = 556/205`, `u₀ = 59/205`, **`h(n) ≳ n^{212/205} ≈ n^{1.03415}`** (all auxiliary and lower-degree exponents `< 3`; still depends on unreviewed `nested.md` and `incidences.md` §2). Recorded `J`-jet `p ≥ √M₃` trap and degree `d = 1..6` polynomial-graph `E_max = 24..35` barrier.
  - Explored single-anchor general-position `h_GP*(m)` (exact log-spiral formula, 12 curves, unconstrained and strict-GP SA) and rejected `A = C` and convex-hull tangent ideas.
  - Tested 19 asymmetric/truncated/non-convex 1D bodies, 2D lens `K_L`, and sparse subsampling — `B₂^d` (`M₂ = 3√3/2`) beat all.
  - Proved exact self-contained 2D theorem `|D(K)| = 3|K||K - K| - 3|K|²` (so `|D(K)|/|K|² = 9` for every centrally symmetric convex body in `ℝ²`, and `9 ≤ |D(K)|/|K|² ≤ 15` universally; strictly 2D since `B₂³ ≈ 26.50 < 27`, `B₂⁴ ≈ 77.19 < 81`).
- **Checks:** [`scripts/verify_erdos831.py`](scripts/verify_erdos831.py) extended with SZ (2017) exponent checks, `E_max`, log-spiral identity, exact `B₂²` Steiner integral (`9.000000000000`), and deterministic polygon Simpson checks for `|D(K)| = 3|K||K - K| - 3|K|²` — run and passed (`ALL CHECKS PASSED`).

**Unresolved / next steps:**
1. **Human referee check / Lean 4 formalization** of [partial.md](partial.md) (in an environment with Lean installed) and the 2D `|D(K)|` proposition in [notes.md](notes.md).
2. **Verify full PDF of Sharir–Zahl (2017)** (`arXiv:1604.07877`) and audit or replace `srfahd/erdos-827` `nested.md` and `incidences.md` §2 to determine whether `h(n) ≳ n^{212/205}` can be grounded purely in published theorems.
3. **Push conics beyond `n^{4/3}`:** Exploit `4R² = ∏(1 + (a+b)²)` on the parabola and `∏|ab + 1/(ab)|` on the hyperbola (varying all three vertices simultaneously).
4. **Non-translation upper bounds / Behrend barrier:** Explore whether any non-translational construction beats `4√b ≈ 3.9085`.

**Caveat:** AI-assisted research draft; nothing here is peer reviewed or Lean-verified. Theorem 2 and Corollaries 1–2 depend on published RSdZ (2016); the `212/205` calculation additionally relies on SZ (2017) (full PDF hypotheses unchecked) and unreviewed `srfahd/erdos-827` `nested.md` / `incidences.md` §2. `erdosproblems.com` was not fetched.
