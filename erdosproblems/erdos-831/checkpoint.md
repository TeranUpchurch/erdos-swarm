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
  - Audited `srfahd/erdos-827/nested.md` and `incidences.md` (corrected attribution: `nested.md` already uses **Sharir–Zahl 2017** for `h(n) ≳ n^{212/205}`, and `incidences.md` gets `T² ≪ n^{169/34 + ε} L` → `n^{35/34}`). Analyzed structural ceilings: `m = 4` hard-caps at `n^{5/4} = 1.25` even for `I(r, w) = O(w + r)`; `S = D^β` hits `r^{2/3}w^{2/3} > 3` at `β = 1` (`24/23`). Recorded `J`-jet `p ≥ √M₃` trap and polynomial-graph `E_max = 24..35` barrier.
  - Reframed general #831 via the single-anchor energy `E_1^{(0)}(Q)` (`9 ∑ m_R² ≤ n ∑ E_1^{(0)}(Q_x)`, `O(m^{3-c}) ⇒ h(n) = Ω(n^{1+c})`), proved `d(0, \overline{ab}) ≠ G(u(a) + v(b))` locally for `C¹` diffeomorphisms, mapped the 3 equivalent views (concentric circles in `B_0`, sinusoids, `ℝ × S¹` translates), tested sharpness barriers and finite sets, and checked late-2026 unit-circle literature (**Solymosi** `arXiv:2612.46499v1`, **Erdős #104** `M_3(n) = o(n²)`, `A + B` dual barrier at `k = √N`).
  - Explored `h_GP*(m)` (exact log-spiral formula, 12 curves, unconstrained and strict-GP SA), rejected `A = C` and convex-hull tangent ideas, and recorded Guth–Katz `Ω(n² / log n)` congruence-class bound + `Green–Tao` cylinder curvature obstruction.
  - Tested 19 asymmetric/truncated/non-convex 1D bodies, 2D lens `K_L`, and sparse subsampling — `B₂^d` (`M₂ = 3√3/2`) beat all.
  - Proved exact self-contained 2D theorem `|D(K)| = 3|K||K - K| - 3|K|²` (`|D(K)|/|K|² = 9` for every centrally symmetric convex body in `ℝ²`, `9 ≤ |D(K)|/|K|² ≤ 15` universally; strictly 2D since `B₂³ ≈ 26.50 < 27`, `B₂⁴ ≈ 77.19 < 81`).
- **Checks:** [`scripts/verify_erdos831.py`](scripts/verify_erdos831.py) — all checks passed (`ALL CHECKS PASSED`), including new `S = D^β`, `m = 2, 3, 4`, `E = 8 + 3q`, thin-annulus `ε`, `u_j = cos θ_j`, and modular-parabola `E_1^{(0)}` checks.

**Unresolved / next steps:**
1. **Attack `E_1^{(0)}(Q) = O(m^{3 - c})` (or the 2D inverse theorem in [notes.md](notes.md) §7)** — the cleanest path past `srfahd`'s `n^{5/4}` ceiling toward `h(n) = Ω(n^{1+c})` or `Ω(n^{2-o(1)})`.
2. **Verify `srfahd/erdos-827` `incidences.md` §2 (`35/34`) and `nested.md` (`212/205`)** plus full PDF of `arXiv:1604.07877` (SZ 2017) for a published-incidence-only general lower bound.
3. **Human referee check / Lean 4 formalization** of [partial.md](partial.md), the 2D `|D(K)|` proposition, and the `G(u(a) + v(b))` lemma in [notes.md](notes.md).
4. **Push conics beyond `n^{4/3}`** or find non-translation upper bounds merging non-congruent triangles.

**Caveat:** AI-assisted research draft; nothing here is peer reviewed or Lean-verified. Theorem 2 and Corollaries 1–2 depend on published RSdZ (2016); `212/205` and `35/34` depend on SZ (2017) (full PDF hypotheses unchecked) and unreviewed `srfahd/erdos-827` notes. `erdosproblems.com` was not fetched.
