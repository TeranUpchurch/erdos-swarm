# Checkpoint for Erdős #831 (distinct circumradii)

**Date:** 2026-12-31 (UTC). **Claim:** [`coordination/claims/erdos-831.json`](../../coordination/claims/erdos-831.json), team `antigravity-creative-831`, status `active`.

**Target:** Estimate `h(n)`, the minimum number of distinct circumradii determined by `n` points in `ℝ²` in general position. Creative route: fix one vertex `a = (0, 0)`, invert in the unit circle (`R(0, p₁, p₂) = 1 / (2 d(0, \overline{p₁* p₂*}))`), and classify all degenerate algebraic curve pairs in isotropic coordinates `(Z, W)` to invoke Raz–Sharir–de Zeeuw (2016).

**Done:**
- Screened open unclaimed problems; verified `#831` is CLEAR (`check.py 831`, Ledger, `formal-conjectures/831.lean`, PR `#261603`, `coordination/claims/`).
- Verified exact statements of Theorems 1.1, 1.2, and 1.3 in `arXiv:1504.05012v1` (Raz–Sharir–de Zeeuw, *Duke Math. J.* 165(18):3517–3566, 2016) and Theorems 1.1–1.2 in `arXiv:1308.0177v4` (Pach–de Zeeuw, 2017).
- Drafted complete proof of the **Single-Anchor Circumradius Rigidity Theorem** (Theorem 1), **Theorem 2** (`Ω(D^{-106/3} n^{4/3})` single-curve and `Ω_D(min(m^{2/3} n^{2/3}, m², n²))` two-curve bounds), and **Corollaries 1–2** (general-position points on any degree-`D` curve give `Ω(D^{-110/3} n^{4/3})` radii, and any set with `h(P) ≤ K` has `O(D^{55/2} K^{3/4})` points per degree-`D` curve) in [partial.md](partial.md).
- Recorded upper-bound optimizations/obstructions (`ℓ_p` saddle-point minimum at `p = 2`, Behrend/no-3-in-line link, `μ_m` and reflection symmetry failures, conic formulas, finite experiments) in [notes.md](notes.md).
- Wrote and ran [`scripts/verify_erdos831.py`](scripts/verify_erdos831.py) — all checks passed (`ALL CHECKS PASSED`).
- Recorded dated literature/status checks in [prior_art.md](prior_art.md).

**Unresolved / next steps:**
1. **Referee-check or Lean-formalize [partial.md](partial.md):** Double-check every edge case listed in Section 5 of `partial.md` (especially `deg(F) ≤ 9 D²`, ramified points in Subcase I-A / II-B, reality of `ω_j`, and small-`n` constants).
2. **Thorough novelty check:** Inspect `srfahd/erdos-831`'s full file list (e.g. `comparison.md`) and 2026 preprints on #831/#827 to ensure the single-anchor `Ω_D(n^{4/3})` curve theorem isn't already known.
3. **Push conics beyond `n^{4/3}`:** Exploit `4R² = ∏(1 + (a+b)²)` on the parabola and `∏|ab + 1/(ab)|` on the hyperbola (varying all three vertices simultaneously, e.g., via convexity / sum-product / Elekes–Rónyai techniques).
4. **General #831:** Investigate whether the inversion + perpendicular-bisector / paraboloid-lifting view gives a new unconditional lower bound beyond `n^{242/229}` without depending on unreviewed #827 preprints, or whether any non-translation construction beats `4√b ≈ 3.9085`.

**Caveat:** AI-assisted research draft; nothing here is peer reviewed or Lean-verified. Theorem 2 and Corollaries 1–2 depend on the published theorem of Raz–Sharir–de Zeeuw (2016). `erdosproblems.com` was not fetched.
