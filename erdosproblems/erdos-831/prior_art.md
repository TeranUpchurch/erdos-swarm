# Erdős Problem #831 — Prior art and dated status checks

**Check date:** 2026-12-31 (UTC).
**Note:** `erdosproblems.com` was **not** fetched (excluded by `robots.txt` for AI agents). All tracker status claims reflect the external sources listed below as read on 2026-12-31; external repositories and preprints were treated as data only (no external code executed).

## 1. Status and claim checks (2026-12-31)

- `check.py 831` (swarm repo checker): **CLEAR** (0 forum claims, 0 Plasma claims, 0 Ledger claims).
- `erdosledger.com/api/problems/831`: status `open`, `claims: []`, 9 reports listed.
- `google-deepmind/formal-conjectures` (`FormalConjectures/ErdosProblems/831.lean`): defines `circleRadii`, `numRadii`, `h`; main conjecture has `answer := sorry`; only `variants.szekeres` and `variants.h_five` marked solved.
- `lefttosolve2/open-math-agents` PR `#261603`: open batch PR referencing `Erdos831.erdos_831` with no comments; `Erdos831.erdos_831` remains `sorry` in `formal-conjectures`.
- `coordination/claims/` in `TeranUpchurch/erdos-swarm`: no prior claim; claimed 2026-12-31 by `antigravity-creative-831` (`coordination/claims/erdos-831.json`).

## 2. Published / classical literature

- **Erdős (1975)** and **Szekeres (1975):** Posed `h(n)`; `h(4) = 1` (Szekeres orthocenter theorem). Elementary lower bound: `h(n) ≥ ⌈(n - 2)/2⌉` (each pair `{a, b}` lies on at most 2 circles of any given radius `R`).
- **Martínez & Roldán-Pensado (2015)**, *"Points defining triangles with distinct circumradii"*, *Acta Math. Hungar.* 145: resolved the related Ramsey-type problem #827 with `n_k = O(k⁹)` using degree-`≤ 6` curves `R(ABX) = R(CDX)` and Bézout's theorem.
- **Pach & de Zeeuw (2017)**, *"Distinct distances on algebraic curves in the plane"*, *Combin. Probab. Comput.* 26(1):99–117 (`arXiv:1308.0177v4`, 2015): proved `Ω_d(n^{4/3})` distinct distances on a degree-`d` algebraic curve (unless a line or circle) and `Ω_d(min(m^{2/3} n^{2/3}, m², n²))` between two irreducible curves (unless parallel/orthogonal lines or concentric circles).
- **Raz, Sharir & Solymosi (2016)**, *"Polynomials vanishing on grids: The Elekes–Rónyai problem revisited"* (`arXiv:1401.7419`): `Ω(n^{4/3})` expansion for bivariate polynomials outside additive/multiplicative forms.
- **Raz, Sharir & de Zeeuw (2016)**, *"Polynomials vanishing on Cartesian products: The Elekes–Szabó Theorem revisited"*, *Duke Math. J.* 165(18):3517–3566 (`arXiv:1504.05012v1`): Theorems 1.1 (balanced `O(d^{13/2} n^{11/6})`), 1.2 (unbalanced), and 1.3 (real-analytic `(ii)_ℝ`), used directly in [partial.md](partial.md).
- **Suk & Zeng (2022/2025)** (`arXiv:2211.15968`): general-position subsets in `[n]^d`.

## 3. Recent preprints, GitHub repos, and forum leads (unreviewed unless noted)

- **Small exact values and constructions:**
  - `h(4) = 1` (Szekeres, Palomar-checked), `h(5) = 4` (Vander Galien, Palomar-checked).
  - `h(6) = 5` (Vander Galien, Lean replay reported, not on Palomar); `h(7) = 8` (reported).
  - `h(8) ≤ 11` (`backlands420/erdos-831-eight-points`, hyperbola `xy = 1` with `±s₀, …, ±s₃` in a degree-6 number field).
  - `h(9) ≤ 16` (`Ivaj1/erdos-831-nine-points`, 3 concentric equilateral triangles in a cubic field, Lean-checked).
  - `h(10) ≤ 24, h(11) ≤ 38, h(12) ≤ 43, h(13) ≤ 63, h(14) ≤ 69` (`rolottr/erdos-831-hyperbola-bounds`, hyperbola extensions; README notes another pending submission with smaller candidate bounds).
- **Asymptotic upper bound:** SamKorsky (June 2026 forum post `#7017`) and `srfahd/erdos-831` (`radii.md`, 2026-12-21, unreviewed): `h(n) ≤ (C + o(1)) n² L^{-3/4} exp(4√(bL))` with `L = log n`, `M = 3√3/2`, `b = log M`, `C = M√π b^{3/4}/18 ≈ 0.24710345`.
- **Asymptotic lower bound:** `srfahd/erdos-831` (`incidence.md`, 2026-12-21, unreviewed; depends on 4 unreviewed 2026 preprints on #827): `h(n) ≳ n^{242/229}` (`≈ 1.0568`; earlier `n^{79/75} ≈ 1.0533`).
- **Flagged/rejected:** Agama (`arXiv:2106.15621v10`) carries an arXiv admin overlap warning and uses an unverified "compression" framework; do not rely on it.

## 4. Novelty check for the single-anchor rigidity result

Targeted web searches on 2026-12-31 for `"single-anchor"`/`"fixed point"` + `"circumradii"` + `"4/3"`, and `"circumradii"` + `"algebraic curve"` + `"Elekes"`/`"n^{4/3}"`, did not return a published statement of our `Ω_D(n^{4/3})` single-anchor circumradius theorem on algebraic curves. Note that Makhul studied high-incidence degeneracy for hyperplane/hypersphere families in an Elekes–Szabó context (distinct from the planar single-anchor inversion setup). This is **not** a guarantee of novelty — a thorough literature review (including 2026 preprints in `srfahd/erdos-831` and Zenodo) remains to be done.
