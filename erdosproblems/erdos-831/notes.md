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

## 5. Next weird/creative directions

1. **Formalize or referee-check [partial.md](partial.md)** — the Rigidity Theorem is short enough (~3 pages) to check line-by-line by a human or formalize the algebraic core (`(*)`, `(F)`, `(P1)–(P3)`, `(E1)`, Case I/II eliminations) in Lean 4.
2. **Non-algebraic curves / `C^∞` or convex position:** Can the Rigidity Theorem extend to **convex curves** using Blaschke–Bol / Elekes–Rónyai analogues, or to **conics beyond `n^{4/3}`** using the `∏(1 + (a+b)²)` / `∏ cosh(x_i + x_j)` structure?
3. **Multi-anchor / Guth–Katz analog:** Since `R(0, p₁, p₂) = 1 / (2 d(0, \overline{p₁* p₂*}))`, varying the anchor `a ∈ P` gives `n` families of `C(n-1, 2)` lines, each family having `Ω(1)`-incidence-like structure in `(a, p, q)`. Wait: `R(a, p, q)` equals the distance from `a` to the line `ℓ`? No, the circumcenter `O_{apq}` lies on the intersection of perpendicular bisectors `b_{ap}, b_{aq}, b_{pq}` — giving a 3D incidence problem in `(O, R)` space (spheres of radius `R` centered at `O`, i.e., paraboloid lifting `z = x² + y²` where circumcircles become **plane sections**!).
4. **Upper bound via non-translation or non-linear embeddings:** Pure translations are trapped at `Ω(n²)`. Could an algebraic variety (like a high-dimensional sphere intersection or a low-degree multiplicative-additive group action) produce a set `S ⊂ ℝ^d` with `|D(S)|` still `n² exp(c √log n)` but a strictly smaller `c < 3.9085`?
