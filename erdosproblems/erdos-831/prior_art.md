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
- **Raz, Sharir & Solymosi (2015)**, *"On triple intersections of three families of unit circles"*, *Discrete Comput. Geom.* (`arXiv:1405.xxxx` / cited in search summaries 2026-12-31): `O(n^{11/6})` triple points for three families of `n` unit circles through three fixed points `p₁, p₂, p₃` (sharpening Elekes–Simonovits–Szabó 2009 `O(n^{2-η})` on Székely's conjecture).
- **Raz, Sharir & Solymosi (2016)**, *"Polynomials vanishing on grids: The Elekes–Rónyai problem revisited"* (`arXiv:1401.7419`): `Ω(n^{4/3})` expansion for bivariate polynomials outside additive/multiplicative forms.
- **Raz, Sharir & de Zeeuw (2016)**, *"Polynomials vanishing on Cartesian products: The Elekes–Szabó Theorem revisited"*, *Duke Math. J.* 165(18):3517–3566 (`arXiv:1504.05012v1`): Theorems 1.1 (balanced `O(d^{13/2} n^{11/6})`), 1.2 (unbalanced), and 1.3 (real-analytic `(ii)_ℝ`), used directly in [partial.md](partial.md).
- **Sharir & Zahl (2017)**, *"Cutting Algebraic Curves into Pseudo-segments and Applications"*, *J. Combin. Theory Ser. A* 150:1–35 (`arXiv:1604.07877`): Theorem 1.1 (`O_D(n^{3/2} log^{O_D(1)} n)` pseudo-segment cuts) and Theorem 1.3 (`I(P, C) = O_ε(m^{2s/(5s-4)} n^{(5s-6)/(5s-4)+ε} + m^{2/3} n^{2/3} + m + n)` for `s`-dimensional families of bounded-degree algebraic plane curves; exact formula confirmed via web summaries on 2026-12-31 — full PDF definition of "$s$-dimensional family" should be verified locally before treating the `212/205` substitution in [notes.md](notes.md) as complete).
- **Suk & Zeng (2022/2025)** (`arXiv:2211.15968`): general-position subsets in `[n]^d`.

## 3. Recent preprints, GitHub repos, and forum leads (unreviewed unless noted)

- **Small exact values and constructions:**
  - `h(4) = 1` (Szekeres, Palomar-checked), `h(5) = 4` (Vander Galien, Palomar-checked).
  - `h(6) = 5` (Vander Galien, Lean replay reported, not on Palomar); `h(7) = 8` (reported).
  - `h(8) ≤ 11` (`backlands420/erdos-831-eight-points`, hyperbola `xy = 1` with `±s₀, …, ±s₃` in a degree-6 number field).
  - `h(9) ≤ 16` (`Ivaj1/erdos-831-nine-points`, 3 concentric equilateral triangles in a cubic field, Lean-checked).
  - `h(10) ≤ 24, h(11) ≤ 38, h(12) ≤ 43, h(13) ≤ 63, h(14) ≤ 69` (`rolottr/erdos-831-hyperbola-bounds`, hyperbola extensions; README notes another pending submission with smaller candidate bounds).
- **Asymptotic upper bound:** SamKorsky (June 2026 forum post `#7017`) and `srfahd/erdos-831` (`radii.md`, 2026-12-21, unreviewed; `erdosproblemaday.com` pending submission **`6zu3bg`**, AI disclosure `OpenAI Codex (GPT-6)`): `h(n) ≤ (C + o(1)) n² L^{-3/4} exp(4√(bL))` with `L = log n`, `M = 3√3/2`, `b = log M`, `C = M√π b^{3/4}/18 ≈ 0.24710345`.
- **Asymptotic lower bound:** `srfahd/erdos-831` (`incidence.md` + `comparison.md`, 2026-12-21, unreviewed; `erdosproblemaday.com` pending submission **`phr8fb`**, AI disclosure `OpenAI Codex (GPT-6)`, building on `srfahd/erdos-827` commit `24fa5f07db7bd5513108485e98fcbe7063153bac` — `incidences.md` `35/34`, `nested.md` `212/205` using Sharir–Zahl 2017, `thresholds.md` `79/75`, `neighbors.md`, `cutting.md`, `triples.md`): `h(n) ≳ n^{242/229}` (`≈ 1.0568`; `212/205 ≈ 1.0341` in `nested.md`; `35/34 ≈ 1.0294` in `incidences.md`).
- **Late-2026 unit-distance and rich-unit-circle breakthroughs (checked 2026-12-31; unreviewed preprints unless published):**
  - **József Solymosi**, *"Rich unit circles and planar unit distances"*, `arXiv:2612.46499v1` (29 Dec 2026): proves `M_k(N) ≤ C_b N² / k^b` for `2 ≤ k ≤ N^{δ_b}` (`b > 2`) and `U(n) = O(n^{4/3 - c})`, `c = 1/(3.375 · 10^{149})`, via chord equations, rotations, and logarithmic height. Cites: OpenAI (May 2026, disproof of `U(n) = n^{1+o(1)}`; Sept 2026, power saving below `4/3`), Alon–Bloom–Gowers–Litt–Sawin–Shankar–Tsimerman–Wang–Wood (`arXiv:2605.20695`), Sawin (`arXiv:2605.20579`, `U(n) > n^{1.014}`), Chen–Wang (`hexagon:2611.00452v1`), and Pach–Raz–Solymosi (SoCG 2026, `arXiv:2507.15679`).
  - **Erdős #104 (`M_3(n) = o(n²)`, three-rich unit circles):** `arXiv:2612.46499v1` notes several solutions announced in December 2026 (including a `solved-conjectures` draft *"A subquadratic bound for three-rich unit circles"*, 2026-12-12, unreviewed here). If valid, `M_3(n) = o(n²)` immediately gives `h(n) ≥ C(n, 3) / M_3(n) = ω(n)`.
- **Additional 2026 Ledger deposits (`erdosledger.com/api/problems/831`, 9 reports, `claims: []`, `status: "open"`):**
  - Chucheng Xiang (2026-11-28, Palomar `PALOMAR-2026-11-28-000079` v1): Lean-checked formalization of Szekeres's orthocenter equal-circumradius uniqueness theorem.
  - Yi Yu · AI-assisted pipeline (Zenodo, Dec 2026, unreviewed): *"A Uniform Cubic Bound for Affine Regular Polygons"* (`zenodo.org/records/24706262`, 2026-12-01), *"Uniform Circumradius Multiplicity Bounds for Affine Images of Finite-Rank Circle Subgroups"* (`zenodo.org/records/24738666`, 2026-12-02), and *"A Cubic Circumradius Bound for Projective Images of Regular Polygons"* (`zenodo.org/records/24738671`). All concern affine/projective images of regular polygons or finite-rank circle subgroups, not general algebraic curves or single-anchor inversion.
- **Flagged/rejected:** Agama (`arXiv:2106.15621v10`) carries an arXiv admin overlap warning and uses an unverified "compression" framework; do not rely on it.

## 4. Novelty check for the single-anchor rigidity result

On 2026-12-31, we checked:
1. Targeted web searches for `"single-anchor"`/`"fixed point"` + `"circumradii"` + `"4/3"`, and `"circumradii"` + `"algebraic curve"` + `"Elekes"`/`"n^{4/3}"` — no published match found. (Makhul studied high-incidence degeneracy for hyperplane/hypersphere families in an Elekes–Szabó context, distinct from the planar single-anchor inversion setup.)
2. `srfahd/erdos-831` (`comparison.md` 40.7 KB, `incidence.md` 15.0 KB, `SUBMISSION.md` 8.9 KB) and `srfahd/erdos-827/thresholds.md` (9.1 KB). A case-insensitive scan of `comparison.md` returned **0 hits** for all 13 terms: `4/3`, `Elekes`, `Szabo`, `Szabó`, `de Zeeuw`, `inversion`, `single-anchor`, `fixed vertex`, `one vertex`, `circumcenter`, `conic`, `parabola`, `hyperbola`.
3. `erdosledger.com/api/problems/831` (9 reports, incl. Yi Yu's three Zenodo preprints above) — no overlap.

This is **not** an absolute guarantee of novelty (other unindexed 2026 preprints or unpublished notes could exist), so treat novelty as checked against the sources above as of 2026-12-31.
