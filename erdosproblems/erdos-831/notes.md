# Erdős Problem #831 — Creative routes, obstructions, and experiments

> **Status:** AI-assisted research notes (2026-12-31). Numerical values below are either re-verified by [`scripts/verify_erdos831.py`](scripts/verify_erdos831.py) or explicitly marked as preliminary session observations not re-run in the script.

## 1. The route that worked: inversion + polar duality + Elekes–Szabó rigidity

The standard view treats `R(p, q, r)` as a symmetric 3-variable function (leading to the 6-degree curves `R(ABX) = R(CDX)` of Martínez–Roldán-Pensado 2015 and the #827 incidence approach in `srfahd/erdos-831`). The unconventional twist tried here was to **freeze one vertex `a = (0, 0)` and invert in the unit circle**:

- `R(0, p₁, p₂) = 1 / (2 d(0, \overline{p₁* p₂*}))` turns a 3-point circumradius into a **2-point line-to-origin distance**.
- In polar-dual line coordinates `ℓ(t) : x cos t + y sin t = L(t)`, `d(0, ℓ(t₁) ∩ ℓ(t₂))² = (L(t₁)² + L(t₂)² - 2 L(t₁) L(t₂) cos(t₁ - t₂)) / sin²(t₁ - t₂)`.
- Testing the Blaschke–Bol / additive-form invariant `H(t₁, t₂) = ∂₁ ∂₂ log|∂₁ f / ∂₂ f|` (and the equivalent cross-ratio `r(t₁, s₁) r(t₂, s₂) / (r(t₁, s₂) r(t₂, s₁)) - 1` where `r = ∂₁ log g / ∂₂ log g`) across ~20 single curves and ~15 pairs revealed **only** lines not through `0`, circles centered at `0`, and circles through `0` (and pairs of concentric circles centered at `0`) vanish.
- Rewriting `g = -(Z₁ W₂ - W₁ Z₂)² / (4(Z₁ - Z₂)(W₁ - W₂))` in isotropic coordinates `(Z, W)` turned the separation condition `d₁ log g / ω₁ = d₂ log g / ω₂` into the global meromorphic identity `(*)` in [partial.md](partial.md), whose poles at `Z₁ = Z₂`, `W₁ = W₂`, and `Z₁/W₁ = Z₂/W₂` completely classify all degenerate pairs without differential-equation casework.

## 2. Exact conic circumradius formulas (re-verified)

For points parameterized on the three standard conics:
- **Parabola** `(t, t²)`:
  $$4 R^2 = \bigl(1 + (a+b)^2\bigr)\bigl(1 + (a+c)^2\bigr)\bigl(1 + (b+c)^2\bigr).$$
  No 4 concyclic `⟺` no 4 distinct parameters sum to `0`.
- **Rectangular hyperbola** `(t, 1/t)`:
  $$4 R^2 = \left|ab + \frac{1}{ab}\right|\left|ac + \frac{1}{ac}\right|\left|bc + \frac{1}{bc}\right|.$$
  Closed under orthocenters: `H(t₁, t₂, t₃) = (-1/(t₁t₂t₃), -t₁t₂t₃)`. No 4 concyclic `⟺` no 4 distinct parameters satisfy `t₁ t₂ t₃ t₄ = 1`.
- **Ellipse** `(A cos t, B sin t)`:
  $$A^2 B^2 R^2 = g(t_1 + t_2)\, g(t_1 + t_3)\, g(t_2 + t_3), \qquad g(σ) = \frac{A^2 + B^2}{2} - \frac{A^2 - B^2}{2} \cos σ.$$
  No 4 concyclic `⟺` no 4 distinct parameters sum to `0 (mod 2π)`.

**Next creative idea (pushing conics past `n^{4/3}`):** On the parabola, `f(a, b, c) = ∏(1 + (a+b)²)`. On the hyperbola, with `x_i = log|t_i|`, `f = ∏(2 cosh(x_i + x_j))`. Notice the single-anchor result only freezes `a`; varying `a` simultaneously gives a symmetric `3`-variable sum-of-pairs formula whose factors `log(1 + u²)` / `log cosh(u)` are strictly convex (near `0`) or strictly concave (`log(1+u²)` for `|u| > 1`). Convex-sum-product / Elekes–Rónyai methods for `h(x+y) + h(x+z) + h(y+z)` might push conics from `n^{4/3}` toward `n^{3/2}` or `n^{2-ε}`.

Note also: taking `{(±2^i, ±2^{-i}) : 0 ≤ i ≤ m-1}` on `xy = 1` gives an elementary, explicit general-position set (no 4 multiply to `1` since all exponents are `≥ 0` and at least two are `≥ 1`). Verified counts in Python: `n = 8 → 16`, `n = 10 → 30`, `n = 12 → 50`, `n = 14 → 77` distinct radii (worse than `backlands420`/`rolottr`, which use algebraic parameters to induce extra collisions: `h(8) ≤ 11`, `h(10) ≤ 24`, `h(12) ≤ 43`, `h(14) ≤ 69`). Asymptotically this family yields `Θ(n³)` radii.

## 3. Upper-bound routes tried and why they hit walls (obstructions)

The current best reported upper bound (`srfahd/erdos-831`, `radii.md`, 2026-12-21, unreviewed; building on SamKorsky June 2026) is:
$$h(n) \le (C + o(1)) \frac{n^2}{L^{3/4}} \exp\bigl(4\sqrt{bL}\bigr), \qquad L = \log n,\; M_2 = \frac{3\sqrt{3}}{2},\; b = \log M_2 \approx 0.954771,\; 4\sqrt{b} \approx 3.908496,\; C \approx 0.24710346.$$
(Note: our script confirms `b = 0.954771`, `4√b = 3.908496`, `C = 0.24710346`.) It projects a locally thinned thick spherical shell `R² - t² ≤ |y|² ≤ R²` in a random covolume-1 lattice `Λ ⊂ ℝ^d` (`d ≈ 1 + 2√(L/b)`) to `ℝ²`.

We tried several weird ways to beat `4√b ≈ 3.9085` or the `n²` factor, and found clean obstructions for each:

1. **Pure-translation barrier:** For any subset `S` of an abelian group, the triple-difference body `D(S) = {(y - x, z - x) : x, y, z ∈ S}` satisfies `|D(S)| ≥ |S|²` (fix `x`). Thus pure translation-invariant projections `P : ℝ^d → ℝ²` can never beat `h(n) = Ω(n²)`.

2. **Optimizing the convex body `K ⊂ ℝ^d` (`M(K) = lim (|D(K)| / |K|²)^{1/d}`):**
   - Cube `[0, 1]^d`: exact `|D|/|K|² = 3^d`, `M = 3` (discrete `[0, L-1]^d`: `(3L² - 3L + 1)^d`).
   - Simplex `Δ_d`: exact `|D(Δ_d)|/|Δ_d|² = C(3d, d)`, `M = 27/4 = 6.75`.
   - `ℓ₁` cross-polytope: exact `M₁ = 27/8 = 3.375` (verified via `I₂(1) = 6`).
   - `ℓ_p` balls (`p ∈ [1, ∞]`): via the exact radial-polar saddle-point formula `M_p = (3/2)^{2/p} I₂(p) / (2 Γ(1+1/p))²` (`I₂(p) = ∫ e^{-min_x(|x|^p + |x+u|^p + |x+v|^p)} du dv`), `M_p` has a sharp minimum at **`p = 2`**:
     `M_{1.0} = 3.37500`, `M_{1.5} = 2.67061`, `M_{1.9} = 2.59957`, **`M_{2.0} = 2.59808`**, `M_{2.1} = 2.59922`, `M_{3.0} = 2.64710`, `M_{4.0} = 2.70248` (re-verified in `verify_erdos831.py`; preliminary session checks also gave `M_{10} ≈ 2.8529`, `M_{20} ≈ 2.9206`).
   - Cube + ball Minkowski sum `[-a, a]^d + B_d(√d)` (preliminary analytic check): strictly increases from `M₂` (`a = 0`) to `3` (`a → ∞`).
   - Non-convex test `∑(e^{x_i²} - 1) ≤ d` (preliminary fine-grid check): `M ≤ 2.7449` vs `2.6481` for `∑ x_i²` on the same grid (an earlier coarse script falsely reported `< 2.42` due to tail truncation — discarded).
   - **Takeaway:** `B₂^d` (and hence `M₂ = 3√3/2`, `4√b ≈ 3.9085`) appears optimal among single symmetric translation-projection bodies.

3. **Dense no-3-in-line in `[0, L-1]^d` ↔ Behrend's 3-AP constant:**
   Any no-3-in-line subset of `[0, L-1]^d` of size `L^{d-1}` would yield `h(n) ≤ n² exp(2√(2 log 3) √log n)` (`2√(2 log 3) ≈ 2.964608 < 3.908496`), **and** via base-`2L` digits would yield a 3-AP-free subset of `[1, N]` of size `N exp(-2√(log 2) √log N)` (`2√(log 2) ≈ 1.665109` vs Behrend's 1946 constant `2√(2 log 2) ≈ 2.354820`). So beating Behrend's exponent automatically lurks behind improving the shell via discrete no-3-in-line! (Preliminary greedy runs in `[0, L-1]^d` saw sizes relative to `L^{d-1}` decreasing: `(d, L) = (4, 3) → 33`, `(4, 4) → 69`, `(4, 5) → 120`.)

4. **Extra discrete symmetry in `ℝ^d → ℝ²` projections fails by forced concyclic quads:**
   - `ℤ[ω]^k` (`μ₃`-invariant) with `ℂ`-linear projection: since `1 + 2ω = i√3 ∈ ℤ[ω]`, every shell point lies in `Θ(R^{d-4} t⁴) ≫ 1` concyclic `1 × √3` rectangles for `d ≥ 5`. Analogous forced regular `m`-gons kill `μ_m` for all `m ≥ 3` (`μ₄`: squares).
   - Reflection `R₁(x', x'') = (x', -x'')` with `P = (α₁ · x', α₂ · x'')`: for `d_- ≥ 2`, fibers produce vertical collinear triples; for `d_- = 1` (even with irrational shift removing `x₁' = x₂'`), horizontal slices force `Θ(R^{d-3} t⁴) ≫ 1` concyclic isosceles trapezoids `(x₁', y₁), (x₁' + 4w, y₁), (x₁' + w, y₃), (x₁' + 3w, y₃)`.

5. **Other failed upper-bound experiments (preliminary):**
   - Product of 3D elliptic paraboloids `S₁^k ⊂ [0, p-1]^{3k}`: genuinely no 3 collinear (shared `λ` across blocks), size `p^{2k}`, but gives `O(n³)` radii, not `o(n² exp(…))`.
   - Quadratic mod `p` paraboloid `(x, Q(x) mod p)` for `d ≥ 4`: Chevalley–Warning forces `p^{d-2}` isotropic vectors `Q(v) ≡ 0 (mod p)`. (Finite check mod `2^k` in `ℝ⁴` saw `168` bad direction hits at `M=4`, `4736` at `M=8`.)
   - Multi-shell congruence thinning (`|y|² ∈ [R² - Kp, R²], |y|² ≡ R² (mod p)`): optimizes at `p = 1` (recovers `srfahd`). Random subset of `K` exact integer spheres in `[R² - T, R²]`: `K² T^{(d-3)/2} ≪ R`, maximized at `K = T` (recovers `srfahd`).
   - Concentric equilateral triangles `[1, 2, 4, 8]` with `θ = 0`: initially looked like `h(12) ≤ 29`, caught as invalid (4 collinear per ray and 27 concyclic quads; drop from 38 to 29 came from orthocenter coincidence `H(1, 4ω, 4ω²) = 2`!). Generic angles `[0, 0.3, 0.7]` gave `30/84` (valid) and `[0, 0.4, 0.8, 1.2]` gave `76/220` (valid).

## 4. Finite curve/grid experiments

Re-verified in `scripts/verify_erdos831.py` — distinct squared distances `d(0, \overline{uv})²` for `u, v ∈ [1, k]²` (`m = k²`):

| `k` | `m = k²` | Distinct `d(0, \overline{uv})²` | Noncollinear pairs | `log|D| / log m` |
| --- | ---: | ---: | ---: | ---: |
| 4 | 16 | 31 | 112 | 1.239 |
| 6 | 36 | 129 | 605 | 1.356 |
| 8 | 64 | 374 | 1968 | 1.424 |
| 10 | 100 | 901 | 4861 | 1.477 |

*(Preliminary extended runs not re-run in the script: `k = 12 → 1780 / 10152`, `k = 14 → 3251 / 18917`, `k = 16 → 5453 / 32352`, `log|D|/log m = 1.552` and rising — consistent with a true exponent `> 4/3`, possibly `2` up to logs! Also preliminary `[1, L]²` full circumradii gave `L=5 → 48`, `L=10 → 988`, `L=15 → 5831`, `L=20 → 20246` (`0.1265 n²`).)*

## 5. General lower-bound explorations (Part 3A, 2026-12-31)

1. **Replacing `srfahd`'s unreviewed incidence theorems with published Sharir–Zahl (2017) *(attribution corrected 2026-12-31)*:**
   *Note:* After inspecting `srfahd/erdos-827/nested.md` and `incidences.md` (commit `24fa5f07db7bd5513108485e98fcbe7063153bac`, 2026-12-21), we confirmed that `srfahd`'s `nested.md` **already** substitutes **Sharir–Zahl (2017)** Theorem 1.3 (`arXiv:1604.07877`, *J. Combin. Theory Ser. A* 150:1–35) for `s = 8` (`I(r, w) = O_ε(r^{4/9} w^{17/18 + ε} + r^{2/3} w^{2/3} + r + w)`) into the `H^7`-label Hölder balance (`S = D^{1/3}`) to get `h(n) ≳ n^{212/205}` (and `incidences.md` gets `T² ≪ n^{169/34 + ε} L`, i.e., `h(n) ≳ n^{35/34}`, without motion chambers). Re-verifying those exponents in `scripts/verify_erdos831.py`:
   $$d = \frac{66}{205} \approx 0.32195, \quad W = n^{556/205}, \quad u_0 = n^{59/205}, \quad h(n) \gtrsim n^{2 - 3d} = n^{212/205} \approx n^{1.03415}$$
   (and `∑ m_R^2 ≲ n^{1018/205}`). All auxiliary terms are strictly below `3`: `H = 1, P' = 1` gives `33089/11070 ≈ 2.98907`; `r^{2/3} w^{2/3}` gives `544/205 ≈ 2.65366`; `r` gives `337/205 ≈ 1.64390`; `w` gives `556/205 ≈ 2.71220`; horizontal overlap `W/D` gives `997/369 ≈ 2.70190`; and lower-degree components `(s, j) = (7, 0), (6, 1), (5, 2)` give `1159/410 ≈ 2.82683`, `581/205 ≈ 2.83415`, `233/82 ≈ 2.84146` using `SZ(s)` (or `601/246`, `522/205`, `3259/1230` using `srfahd`'s `I`).
   - **Caveat:** `nested.md` and `incidences.md` §2 remain unreviewed, and the full PDF of `arXiv:1604.07877` should be checked locally to confirm its exact "`s`-dimensional family" hypotheses match the comparison-sextic families.

2. **Generalized `J`-jet / `k`-point cascade & polynomial-graph barrier (negative findings):**
   - A `J`-jet cascade parameter check reproduced `srfahd` at `J = 3, k = 6` (`E = 20, d = 72/229, h(n) ≥ n^{242/229}`). At `J = 4, k = 8`, the naive table printed `E = 20.255` (`1.05932`), **rejected** because it assumed `p ≥ M₃` instead of the valid 3-uniform hypergraph bound `p ≥ √M₃`.
   - Testing degree-`d` polynomial graphs on `[1, L] × [1, L^α]` (`d = 1..6`, `w ≥ r^{4/3}`) gave worst-case `E_max = (7 - d)α + 8 + d(d+1)/2`: `d = 1 → 30`, `d = 2 → 24` (`α_min = 2.6, w = r^{4/3}`), `d = 3 → 26`, `d = 4 → 30`, `d = 5 → 33`, `d = 6 → 35` (re-verified in `scripts/verify_erdos831.py`), so `I ≲ r^{8/E} w^{(E-1)/E}` fails on general families for `E > 24`.

3. **Single-anchor general-position quantity `h_GP*(m)` (heuristic / preliminary):**
   Define `h_GP*(m) := min |{d(0, \overline{uv}) : u, v ∈ Q}|` over `m`-point sets `Q` with `{0} ∪ Q` in general position (`h(n) ≥ h_GP*(n - 1)`). Each radius `R` corresponds to a circle centered at `0` tangent to `≤ 2` incident lines per point (`arccos(R/r_u) ± arccos(R/r_v) = θ_v - θ_u (mod 2π)`).
   - Exact log-spiral formula (`r = e^{cθ}`, re-verified in `scripts/verify_erdos831.py`): `4 R(0, p(θ₁), p(θ₂))² = 2 e^{c(θ₁ + θ₂)} (cosh(cΔ) - cos Δ) / sin² Δ` (`Δ = θ₂ - θ₁`).
   - Across 12 general-position curves/spirals (`m = 16, 30`: parabola AP, hyperbola `2^i`, line `x = 1`, log/Archimedean/Fermat/hyperbolic spirals, phyllotaxis, `e^x`, `sin x`, `x^{1.5}`), `log|D| / log m` ranged from `1.189` (`x = 1, y = √(2^i - 1)`, `57/435` at `m = 30`) to `1.786` (`435/435`); only a non-GP circle dropped below `1` (`15/435`, `0.796`).
   - Unconstrained simulated annealing collapsed directly onto circles (`m = 6: 6/15, min_conc = 0.0000`; `m = 8: 8/28, min_conc = 0.0000`; `m = 10: 20/45, min_conc = 0.0001`). With strict-GP penalties (2% cluster tolerance — **heuristic only, not exact collisions**), SA found `8/15` (`m = 6`) and `16/28` (`m = 8`).

4. **Other rejected lower-bound leads:**
   - Sharing one vertex (`A = C`) gives degree-4 curves `γ_{b,d} : |x - d|²(x × b)² = |x - b|²(x × d)²`, but fixing `A` restricts `r_R(x) ≤ 2`, defeating naive Cauchy–Schwarz.
   - Convex-hull vertex tangent bound `h(n) ≥ n - 2` fails: both tangents from `v₀` can enter the same half-plane, and acute/obtuse triangles on the same hull edge can share a radius.
   - Paraboloid lifting `p ↦ (x, y, x² + y²)` reformulates `R(p, q, r) = R` as the plane through the 3 lifted points being tangent to `Π_R : z = x² + y² - R²` (noted for future exploration).

## 6. Additional upper-bound tests and exact 2D convex-body theorem (Part 3B, 2026-12-31)

1. **Asymmetric, truncated, non-convex, and 2D-lens bodies (preliminary numerical checks):**
   Testing `M(ψ)` on a discretized 1D grid (sanity check `B₂ [-4, 4]`: `2.59781` vs exact `2.59808`), every tested alternative was strictly worse than `B₂`: `cosh(x) - 1` (`2.63181`), `x² + 0.5x⁴` (`2.64348`), asymmetric quadratic `c = 4` (`2.74353`) and `c = 0.25` (`2.75151`), `exp(x) - 1` (`3.32922`), `x²/(1 + 0.2x²)` (`3.34472`), `log(1 + x²)` (`3.69977`), `ℓ_{0.5}` (`4.91873`), `x² + x` on `[0, 4]` (`5.14666`), half `ℓ_p` (`3.68355` at `p = 4` up to `11.01466` at `p = 0.5`). (Truncated `B₂ [-0.5, 0.5]` showed `3.17446 > 3.00` due to coarse discretization.) A 2D lens family `K_L = {∑ ||v_j||_L² ≤ k}` increased monotonically from `a = 0` (`2.5832`, MC) to `a = 2.0` (`2.6172`). Sparse random subsampling `S ⊂ Λ ∩ B₂^d(R)` also still minimizes at `β = 0` (`srfahd`), and typical triangles (`s = 2/3, √3`) fail to beat `s = 1` (`3√3/2`) because `n(1 - s)^{d/2} ≫ 1` at `s = 0.99`.

2. **Exact planar triple-difference identity (draft proof, self-contained):**
   **Proposition.** *For every compact convex set `K ⊂ ℝ²`, letting `D(K) = {(y - x, z - x) : x, y, z ∈ K}`,*
   $$|D(K)| = 3 |K|\, |K - K| - 3 |K|^2.$$
   *Consequently, `|D(K)| / |K|² = 9` for **every** centrally symmetric convex body `K ⊂ ℝ²` (`|K - K| = 4|K|`), and `9 ≤ |D(K)| / |K|² ≤ 15` for all planar convex bodies (Brunn–Minkowski and Rogers–Shephard, attained by centrally symmetric bodies and triangles).*

   *Proof (convex polygons; general `K` by Hausdorff continuity).* Let `K` have edges `e_j` of length `ℓ_j` and outward unit normals `n_j`. Then `∑_j ℓ_j n_j = 0`, `∑_j ℓ_j h_K(n_j) = 2|K|`, so `∑_j ℓ_j (h_K(n_j) - ⟨x, n_j⟩) = 2|K|` for all `x ∈ K`. Also `|K - K| = 2|K| + 2V(K, -K)` with `2V(K, -K) = ∑_j ℓ_j h_{-K}(n_j)`, and `H_i := h_K(n_i) + h_{-K}(n_i)` satisfies `∑_i ℓ_i H_i = |K - K|`.

   For `u ∈ K - K`, write `L_u = K ∩ (K - u)`. Then `(u, v) ∈ D(K) ⟺ v ∈ K - L_u`, so by Fubini and mixed areas:
   $$|D(K)| = \int_{K-K} \bigl(|K| + |L_u| + 2V(K, -L_u)\bigr)\, du = |K||K - K| + |K|^2 + \int_{K-K} 2V(K, -L_u)\, du.$$
   Write `2V(K, -L_u) = ∑_i ℓ_i h_{-L_u}(n_i)` and note `h_K(n_i) + h_{-L_u}(n_i) = max_{x ∈ L_u} (h_K(n_i) - ⟨x, n_i⟩) ∈ [0, H_i]`. Letting `K_{i,t} := K ∩ {⟨x, n_i⟩ ≤ h_K(n_i) - t}`, the layer-cake identity gives:
   $$\int_{K-K} 2V(K, -L_u)\, du = \sum_i \ell_i \int_0^{H_i} |K - K_{i,t}|\, dt - 2|K||K - K|.$$
   Expand `|K - K_{i,t}| = |K| + |K_{i,t}| + 2V(K_{i,t}, -K)`:
   - `∑_i ℓ_i ∫_0^{H_i} |K| dt = |K| ∑_i ℓ_i H_i = |K||K - K|`.
   - `∑_i ℓ_i ∫_0^{H_i} |K_{i,t}| dt = ∫_K ∑_i ℓ_i (h_K(n_i) - ⟨x, n_i⟩) dx = 2|K|^2`.
   - For a.e. `t ∈ (0, H_i)`, `∂K_{i,t}` consists of the cutting chord `c_{i,t}` (normal `n_i`, length `w_i(t)`) and the segments `e_j ∩ K_{i,t}` (normal `n_j`, length `ℓ_{j,i}(t)`), so `2V(K_{i,t}, -K) = w_i(t) h_{-K}(n_i) + ∑_j ℓ_{j,i}(t) h_{-K}(n_j)`. Integrating and summing over `i` gives:
     - chord term: `∑_i ℓ_i h_{-K}(n_i) ∫_0^{H_i} w_i(t) dt = |K| · 2V(K, -K)`;
     - edge term (Fubini along `e_j`): `∑_j h_{-K}(n_j) ∫_{e_j} ∑_i ℓ_i (h_K(n_i) - ⟨x, n_i⟩) ds = 2|K| · 2V(K, -K)`.
     Total: `6|K| V(K, -K) = 3|K|(|K - K| - 2|K|)`.

   Adding all three pieces yields `∑_i ℓ_i ∫_0^{H_i} |K - K_{i,t}| dt = 4|K||K - K| - 4|K|^2`, so `∫_{K-K} 2V(K, -L_u) du = 2|K||K - K| - 4|K|^2`, and therefore `|D(K)| = 3|K||K - K| - 3|K|^2`. ∎

   Re-verified deterministically via Simpson quadrature on square, triangle, trapezoid, and asymmetric quad in `scripts/verify_erdos831.py` (plus exact Steiner integral `|D(B₂²)| / π² = (4/π) ∫_0^{π/2} sin 2θ (6θ - sin 2θ + π) dθ = 9.000000000000`), and by MC on Reuleaux triangle (`10.3765` vs `10.3728`), regular pentagon (`10.4138` exact-Fubini vs `10.4164`), house pentagon (`10.7221` vs `10.7143`), and irregular 7-gon (`11.0516` vs `11.0472`). **Scope note:** This constancy is strictly 2D — MC on higher-dimensional balls gives `B₂³: 26.50 < 27` and `B₂⁴: 77.19 < 81` — so it does **not** affect the asymptotic upper bound `M₂ = 3√3/2`.

## 7. Deep general-#831 push: single-anchor energy, Erdős #104, and structural ceilings (2026-12-31)

1. **Single-anchor distance energy `E_1^{(0)}(Q)` (main general target bypassing `srfahd`):**
   Writing `d_R(x) = #\{\{a, b\} ⊂ P \setminus \{x\} : R(x, a, b) = R\}`, we have `3 m_R = ∑_{x ∈ P} d_R(x)`, so Cauchy–Schwarz gives:
   $$9 \sum_R m_R^2 \le n \sum_{x \in P} E_1^{(0)}(Q_x), \qquad E_1^{(0)}(Q) := \sum_{t > 0} k(t)^2 = \#\bigl\{(a, b, c, e) \in Q^4 : d(0, \overline{ab}) = d(0, \overline{ce})\bigr\},$$
   where `Q_x = ι(P \setminus \{x\})` has `{0} ∪ Q_x` in general position (`|Q_x| = m = n - 1`). Trivially `k(t) ≤ m` and `E_1^{(0)}(Q) ≤ 2 m³` (giving `h(n) ≥ n/2`). Any power saving `E_1^{(0)}(Q) = O(m^{3 - c})` immediately gives **`h(n) = Ω(n^{1 + c})`** with zero `srfahd` dependencies (and `O(m^{2 + o(1)})` gives `Ω(n^{2 - o(1)})`). If `E_1^{(0)}(Q) ≥ δ m³`, then letting `T = \{t > 0 : k(t) ≥ (δ/2) m\}`, we have `|T| = Θ(δ m)` and `∑_{t ∈ T} k(t) ≥ (3/4) δ m²`.

   **Three exact equivalent views of `E_1^{(0)}(Q) ≥ δ m³`:**
   - *(Line arrangement)* In the dual arrangement `B_0 = \{ℓ_i : q_i · v = 1\}` (`m` lines, no 2 parallel, no 3 concurrent, `≤ 3` tangent to any `S(0, d)`, no 3 feet collinear, no 4 feet concyclic), `≥ (3/4) δ m²` vertices of `V(B_0)` lie on `Θ(δ m)` concentric circles `S(0, R_s)`.
   - *(Sinusoids)* In `(θ, d) ∈ S¹ × ℝ_{>0}`, `m` sinusoids `d = r_i cos(θ - θ_i)` have `≥ (3/4) δ m²` pairwise crossings on `Θ(δ m)` lines `d = t_s`.
   - *(Translated convex curve in `ℝ × S¹`)* Setting `ρ_i = log r_i, τ = log t`, the curves are translates `τ = ρ_i + log cos(θ - θ_i)` of one curve. *(In the parabola toy model `τ = (θ - θ_i)² + ρ_i`, `ρ = +θ²` mirrors the forbidden `r = c cos(θ - θ_0)` circle through `0`.)*

2. **Non-additive-translation lemma (draft proof, self-contained):**
   **Lemma.** *On no nonempty open product `U × V ⊂ (ℝ² \ \{0\})²` (`U ∩ V = ∅`) does `d(0, \overline{ab}) = G(u(a) + v(b))` hold for `C¹` diffeomorphisms `u : U → u(U) ⊂ ℝ²`, `v : V → v(V) ⊂ ℝ²` and a `C¹` function `G : u(U) + v(V) → ℝ`.* *(Unlike `|a - b|`, `a · b`, and `slope(a, b)`, which all achieve `E = Θ(m³)` on `[1, √m]²`.)*

   *Proof sketch.* For any line `ℓ` at distance `t > 0` from `0` meeting `U, V` in open segments `I, J`, `u(I) + v(J) ⊂ G^{-1}(t)`. If `u'(a₀)` and `v'(b₀)` were linearly independent at some `(a₀, b₀) ∈ I × J`, the inverse function theorem would put a nonempty open set in `G^{-1}(t)`, contradicting that `d(0, \overline{ab})` is nonconstant on every open set in `U × V`. Thus `u(I)` and `v(J)` are straight segments of equal slope. By local collineations (fundamental theorem of projective geometry), `u, v` are restrictions of `P_u, P_v ∈ PGL₃(ℝ)`. Setting `H = P_v ∘ P_u^{-1}`, for an open set of lines `L`, `L` and `H(L)` are parallel, so `H` fixes an open interval of `ℓ_∞` pointwise, hence `H(X) = λ X + c` (`λ ∈ ℝ^×`).
   - If `λ = -1`: `u(a) + v(b) = P_u(a) - P_u(b) + c`, so `G(z)` depends only on `slope(z - c)`. Picking two distinct tangents `ℓ₁, ℓ₂` to `S(0, t)` meeting at `p` forces `P_u(ℓ₁) ∥ P_u(ℓ₂)`, mapping an open set of points `p` into `ℓ_∞` — contradiction.
   - If `λ ≠ -1`: for each `ℓ` in an open interval of tangents to `S(0, t)`, `G ≡ t` along `φ(ℓ, s) = (1 + λ) P_u(a(ℓ)) + c + s v(ℓ)` (`s` in a nonempty open interval `I_ℓ`, `v(ℓ)` unit direction of `P_u(ℓ)`). Since `P_u(S(0, t))` is a nondegenerate conic, `v'(ℓ)` is independent of `v(ℓ)`, so `det(∂φ/∂ℓ, ∂φ/∂s) = det(x'(ℓ), v(ℓ)) + s det(v'(ℓ), v(ℓ))` vanishes for at most one `s`, forcing `G ≡ t` on a 2D open set — contradiction. ∎

3. **Sharpness / inverse-theorem threshold & preliminary experiments:**
   - `k` concentric regular `(m/k)`-gons give `E_1^{(0)} = Θ(m³ / k)` (`m^{3 - ε}` at `k = m^ε`, showing `|Q ∩ S(0, r)| ≤ m^{1 - 2c}` still suffices for `O(m^{3 - c})`, though `M = m^{1 - ε}` hits `m^{3 - ε}`). `k` parallel lines of size `m/k` give `Θ(m⁴ / k³)` (`m^{2.5}` at `k = m^{1/2}`).
   - Conjectural inverse theorem: `E_1^{(0)}(Q) ≥ m^{3 - ε}` (no 3 collinear with `0`) forces `≥ m^{1 - Cε}` points on a line, circle centered at `0`, or circle through `0`.
   - Preliminary Python measurements (all not re-run in `verify_erdos831.py` except modular parabola `p = 17`):
     - Non-centered circle `S((2, 0), 1)` (`m = 80`): `#d = 1581/3160`, `log E / log m = 2.001`; `S((0.5, 0), 1)` (`m = 80`): `2.001`; cardioid (`m = 79`): `2.044`; 2 circles at `(2, 0)` (`m = 80`): `2.036`; shifted `[1, 10]²` (`m = 100`): `#d = 2306`, `log E / log m = 2.414`; log-polar `9 × 9` (`m = 81`): `#d = 361`, `log E / log m = 2.690` (driven by 9 points per `S(0, r)`!).
     - Modular parabola `(x, x² mod p)` (`p = 61, m = 60`): `#d = 1751/1770`, `max_k = 3`, `log E / log m = 1.832` (primal `4R(0, p₁, p₂)²`: `1.833`); modular hyperbola `(x, x^{-1} mod p)` (`p = 61, m = 60`): `#d = 896/1770`, `log E / log m = 1.995`; annulus `360 ≤ x² + y² ≤ 400` (`m = 140`): `2.318`.
     - Strict-GP SA maximizing `E_1^{(0)}(Q)` (2% cluster tol, heuristic only): `m = 6 → E = 35` (`max_k = 4`), `m = 8 → E = 86` (`max_k = 6`).
     - Thin-annulus expansion `q_j = (1 + ε s_j) e^{i θ_j}`: `d(0, \overline{q_i q_j}) = cos Δ · (1 + ε(s_i + s_j)/2) + O(ε²)`; exact identity `u_j = cos θ_j` gives `u_1² + u_2² - 2 u_1 u_2 cos α = sin² α` (recovers forbidden circle through `0`).
     - Conic full-circumradius counts: parabola `t = 1..40 → 9878/9880`, hyperbola `t = 1..30 → 4060/4060`, `2^a 3^b` (`n = 20`) `→ 1140/1140`, ellipse AP (`n = 35`) `→ 6545/6545`.
     - Integer-grid full circumradii (`[0, L-1]²`, `L = 14, n = 196`): `#R = 4364`, `max_m = 23992` (`4R² = 130`, `r_2(130) = 16`), `E / n⁴ = 1.855`.

4. **Structural limits of `srfahd`'s framework, Erdős #104, and Solymosi (2026):**
   - **Guth–Katz congruence-class bound:** `∑_Δ m_Δ² = ∑_{g ∈ SE(2)} |P ∩ g(P)|³ ≤ n · O(n³ log n) = O(n⁴ log n)`, so every `n`-point set (even without GP!) determines `Ω(n² / log n)` distinct congruence classes of triangles. Thus beating `n² / log n` requires merging **non-congruent** triangles of equal circumradius.
   - **Hard ceiling of `srfahd`'s `F_{abcd}(x) = 0` paradigm:** With `W = n⁴ / D⁴` and `groups = q L D³` (`m = 4`), even `I(r, w) = O(w + r)` caps at `D = n^{1/4}`, **`h(n) = n^{5/4} = 1.25`** (and `J`-jet `E = 8 + 3q`: `q = 2 → 0.968`, `q = 3 → 1.021`, `q = 4 → 1.057`, `q = 5 → 1.083`, `q = 21 → 1.197`, `q = 101 → 1.238`). Pushing `S = D^β` with `SZ (2017)` gives `β = 0 → 35/34 (1.0294)`, `β = 1/3 → 212/205 (1.0341)`, `β = 1 → 24/23 (1.0435)` (already breaking `r^{2/3} w^{2/3}` at `3.014 > 3`). Hypothetically reducing pair-partition dimension `m` (with `SZ 2017`) would give `m = 3 → 58/51 (1.137)`, `m = 2 → 23/17 (1.353)`, though `(a, b) ↦ R(·, a, b)` genuinely uses `4` parameters.
   - **Erdős #104 link (`M_3(n) = o(n²)`):** Every triangle of circumradius `R` in GP yields a distinct `3`-rich circle of radius `R` (no 4 concyclic), so `m_R ≤ M_3(n)` uniformly, giving **`h(n) ≥ C(n, 3) / M_3(n)`**. Any valid proof of `M_3(n) = o(n²)` (several announced Dec 2026, unreviewed here) immediately implies `h(n) = ω(n)`; a power saving `M_3^{GP}(n) = O(n^{2 - c})` would give `h(n) = Ω(n^{1 + c})`.
   - **Why Solymosi (`arXiv:2612.46499v1`, 29 Dec 2026) doesn't directly resolve #831:** Solymosi proves `M_k(N) ≤ C_b N² / k^b` for `2 ≤ k ≤ N^{δ_b}` (`b > 2`) and `U(n) = O(n^{4/3 - c})`, `c = 1/(3.375 · 10^{149})`. It remains quadratic for fixed `k = 3`, and applying it in the **dual** direction (`P` = `n` circles, `Q_R` = `N = m_R ≈ n^{2 - c}` points, `k ≈ 3 n^{1 - c} ≈ √N`) hits the `A + B` barrier (`|A| = √N, |B| = √N ⊂ S¹` gives `√N` `√N`-rich unit circles, so `M_{√N}(N) ≥ √N`, disproving `N² / k^b` for all `b > 3` at `k = √N`).
   - **Linearized `Green–Tao` curvature obstruction & paraboloid shear:** For `p = (1 + ε τ_p) e^{i θ_p}` and `q = ε v`, `|p - q|² = 1` gives `2(1 + ε τ_p)⟨e^{i θ_p}, v⟩ - (2 τ_p + ε τ_p²) = ε |v|²`; dropping `ε` yields `n` lines `⟨e^{i θ_p}, v⟩ = τ_p` (which *can* achieve `Θ(n²)` triple points from a dual cubic `E`), while the exact `ε` term forces `δ τ_p = ½(|v|² - τ_p²)`, depending on `v`. Under the vertical shear `(O_x, O_y, z) ↦ (O_x, O_y, z - |O|²)`, paraboloids `Π_p` become planes `π_p`, parabolas `P_{ab}` become lines `L_{ab}`, and horizontal planes `z = R_i²` become translated paraboloids `w + |O|² = R_i²`.

## 8. Next weird/creative directions

1. **Attack `E_1^{(0)}(Q) = O(m^{3 - c})` (or the 2D inverse theorem above)** — bypasses `srfahd`'s `n^{5/4}` ceiling entirely and aims directly at `h(n) = Ω(n^{1 + c})` or `Ω(n^{2 - o(1)})`.
2. **Audit `srfahd/erdos-827` `incidences.md` §2 (`35/34`) and `nested.md` (`212/205`)** plus the full PDF of `arXiv:1604.07877` (SZ 2017) to confirm whether a 100% published-incidence-only proof of `h(n) ≳ n^{1.029}`–`n^{1.034}` is complete.
3. **Human referee check or Lean 4 formalization** of [partial.md](partial.md), the 6-line 2D `|D(K)|` proposition, and the `G(u(a) + v(b))` lemma above.
4. **Non-algebraic curves / conics beyond `n^{4/3}`:** Extend Rigidity Theorem 1 to convex curves, or exploit `∏(1 + (a+b)²)` / `∏ cosh(x_i + x_j)` via convexity / sum-product / Elekes–Rónyai techniques.
5. **Upper bound via non-translation embeddings:** Must merge non-congruent triangles to beat `Ω(n² / log n)` congruence classes; `B₂^d` resists every tested asymmetric/non-convex/lens perturbation.
