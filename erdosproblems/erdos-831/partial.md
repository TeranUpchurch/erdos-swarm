# Erdős Problem #831 — Partial results and proof drafts

> **Verification status:** AI-assisted draft (2026-12-31). No Lean formalization (Lean/`elan` is not installed/accessible in this environment) or independent human referee check has been performed yet. A line-by-line AI audit on 2026-12-31 found zero fatal errors and applied four minor wording/rigor clarifications (Pair 1a `c < 0`, Case II-B Case 1 `μ₁, μ₂` sign, Theorem 2 small-`m, n` threshold and `deg(F) ≤ 9 D²` constructible-complement argument). Algebraic steps, asymptotic expansions, and sample cross-ratio tests were checked numerically by [`scripts/verify_erdos831.py`](scripts/verify_erdos831.py) (`ALL CHECKS PASSED`). The main expansion theorems invoke the published theorem of Raz–Sharir–de Zeeuw (*Duke Math. J.* 165(18):3517–3566, 2016; `arXiv:1504.05012`). All other bounds cited from preprints/repos are clearly marked as external and unverified here.

## Problem statement

Let `h(n)` be the maximum integer such that every set `P ⊂ ℝ²` of `n` points in general position (no three collinear, no four concyclic) determines at least `h(n)` distinct circumradii among the `C(n, 3)` triangles formed by triples of points of `P`. Estimate `h(n)`.

---

## 1. The Inversion + Isotropic-Coordinate Reformulation (elementary, proved)

Fix an anchor point `a ∈ ℝ²` and translate so `a = (0, 0)`. Let `ι(p) = p / |p|²` be inversion in the unit circle centered at `0`. For any two points `p₁, p₂ ∈ ℝ² \ {0}` not collinear with `0`, let `q_j = ι(p_j)`.

**Lemma 1 (Inversion formula).**
$$R(0, p_1, p_2) = \frac{1}{2\, d(0, \overline{q_1 q_2})}, \qquad g(q_1, q_2) := \frac{1}{4 R(0, p_1, p_2)^2} = d(0, \overline{q_1 q_2})^2 = \frac{(q_1 \times q_2)^2}{|q_1 - q_2|^2}.$$

*Proof.* Under `ι`, the circumcircle through `0, p₁, p₂` maps to the line `ℓ = \overline{q_1 q_2}`. A circle through `0` of radius `R` has diameter `2R` through `0`; its antipode at distance `2R` inverts to the foot of the perpendicular from `0` to `ℓ` at distance `1/(2R)`. Square both sides and substitute `d(0, \overline{q_1 q_2}) = |q₁ × q₂| / |q₁ - q₂|`. ∎

*(Equivalently, in perpendicular-bisector duality, the perpendicular bisectors `b_p : x · p = ½|p|²` of `0p` intersect pairwise at the circumcenters `O_{0pq}`, so `|{R(0, p, q)}| = |{|v| : v ∈ V(B_0)}|`.)*

Introduce isotropic coordinates `Z = q_x + i q_y`, `W = q_x - i q_y` on `ℂ²` (so `W = \bar{Z}` on `ℝ²`, and complex conjugation acts as `σ(Z, W) = (\bar{W}, \bar{Z})`). Then `q₁ × q₂ = (Z₁ W₂ - W₁ Z₂) / (-2i)` and `|q₁ - q₂|² = (Z₁ - Z₂)(W₁ - W₂)`, yielding:

$$g(q_1, q_2) = -\frac{(Z_1 W_2 - W_1 Z_2)^2}{4(Z_1 - Z_2)(W_1 - W_2)}. \tag{1}$$

---

## 2. Cited External Tool (published)

We use **Theorems 1.1, 1.2, and 1.3** of O. E. Raz, M. Sharir, and F. de Zeeuw, *"Polynomials vanishing on Cartesian products: The Elekes–Szabó Theorem revisited"*, *Duke Math. J.* 165(18):3517–3566 (2016) (`arXiv:1504.05012v1`).

Specifically, let `F ∈ ℝ[x, y, z]` be irreducible over `ℝ` of degree `d`, with none of `∂F/∂x, ∂F/∂y, ∂F/∂z` identically zero and `dim Z_ℝ(F) = 2`. (Note: irreducibility over `ℝ` plus `dim Z_ℝ(F) = 2` automatically implies irreducibility over `ℂ`, since if `F = G\bar{G}` with `G, \bar{G}` coprime then `Z_ℝ(F) ⊂ Z(G) ∩ Z(\bar{G})` has dimension `≤ 1`.) Then either:
- **(i\*)** For all finite sets `A, B, C ⊂ ℝ`,
  $$|Z(F) \cap (A \times B \times C)| = O\!\left(\min_{\text{cyc}}\Big\{d^{13/2}|A|^{1/2}|B|^{2/3}|C|^{2/3} + d^{17/2}|A|^{1/2}\big(|A|^{1/2} + |B| + |C|\big)\Big\}\right);$$
- **(ii)ᵣ** There is a one-dimensional subvariety `Z₀ ⊂ Z_ℝ(F)` such that for all `v ∈ Z_ℝ(F) \ Z₀`, there exist open intervals `I₁, I₂, I₃ ⊂ ℝ` and one-to-one real-analytic functions `φ_i : I_i → ℝ` with real-analytic inverses such that `v ∈ I₁ × I₂ × I₃` and for all `(x, y, z) ∈ I₁ × I₂ × I₃`,
  $$(x, y, z) ∈ Z(F) \iff φ_1(x) + φ_2(y) + φ_3(z) = 0.$$

---

## 3. Single-Anchor Circumradius Rigidity Theorem (draft proof)

**Theorem 1 (Rigidity).** Let `γ₁, γ₂ ⊂ ℝ²` be geometrically irreducible real algebraic curves, neither a line through `0 = (0, 0)`, and not both equal to the same circle through `0`. Let `q̃_j = \overline{ι(γ_j)}` be their inverted curves in `ℂ²` (coordinates `(Z, W)`), with smooth projective models `X₁, X₂`.

Suppose there exist nonempty open real-analytic arcs `U₁ ⊂ γ₁^{reg}(ℝ)`, `U₂ ⊂ γ₂^{reg}(ℝ)` (with `0 ∉ U_j`, `p₁ × p₂ ≠ 0`, and `p₁ ≠ p₂` on `U₁ × U₂`) and one-to-one real-analytic functions `α : ι(U₁) → ℝ`, `β : ι(U₂) → ℝ`, `G : J → ℝ` with real-analytic inverses such that
$$g(q_1, q_2) = G\bigl(α(q_1) + β(q_2)\bigr) \qquad \forall (q_1, q_2) ∈ ι(U₁) × ι(U₂). \tag{2}$$

Then one of the following holds:
1. `γ₁ = γ₂` is a **line not through `0`** (equivalently `γ̃₁ = γ̃₂` is a circle through `0`); or
2. `γ₁` and `γ₂` (possibly equal) are **concentric circles centered at `0`**.

*(Note: Both exceptional families genuinely satisfy (2): for `γ₁ = γ₂ = {x = d}`, `4R² = (d²+y₁²)(d²+y₂²)/d²`, so `log g = -log(d²+y₁²) - log(d²+y₂²) + log d²`; for concentric circles `r = r₁, r₂`, `g(θ₁, θ₂)` depends only on `θ₁ - θ₂`. The excluded case `γ₁ = γ₂ = circle through 0` has constant `R`.)*

### Step 0: Global meromorphic 1-forms and the fundamental identity `(*)`

Differentiating `log g(q₁, q₂) = log G(α(q₁) + β(q₂))` on `Ũ₁ × Ũ₂` (where `Ũ_j = ι(U_j)`) gives
$$\frac{d_1 \log g(q_1, q_2)}{d_2 \log g(q_1, q_2)} = \frac{dα(q_1)}{dβ(q_2)}.$$
Fix a generic point `q₂⁰ ∈ Ũ₂` with local real-analytic parameter `s` (`s = 0` at `q₂⁰`, `β'(0) ≠ 0`), and define the real meromorphic 1-form on `X₁`:
$$ω_1(q_1) := \frac{d_1 g(q_1, q_2^0)}{(\partial_s g)(q_1, q_2^0)}.$$
On `Ũ₁`, `ω₁ = β'(0)^{-1} dα`. Similarly pick generic `q₁⁰ ∈ Ũ₁` with local parameter `t` (`t = 0` at `q₁⁰`, `α'(0) ≠ 0`) and set
$$ω_2(q_2) := \frac{α'(0)}{β'(0)} \cdot \frac{d_2 g(q_1^0, q_2)}{(\partial_t g)(q_1^0, q_2)},$$
which is a nonzero real meromorphic 1-form on `X₂` equal to `β'(0)^{-1} dβ` on `Ũ₂`.

Set `u_j := dZ_j / ω_j` and `v_j := dW_j / ω_j` (meromorphic functions on `X_j`). Because `γ_j` is not a line through `0`, an isotropic line `Z = c` or `W = c` (which has at most one real point), or the line at infinity, `Z_j, W_j, m_j := Z_j / W_j` are all non-constant on `X_j`, so `u_j, v_j ≢ 0`. By reality of `ω_j`, `v_j(σ(q)) = \overline{u_j(q)}`.

On the Zariski-dense subset `Ũ₁ × Ũ₂ ⊂ X₁ × X₂`, we have `d₁ log g / ω₁ = d₂ log g / ω₂`. Computing both logarithmic derivatives from (1) yields the **global identity on `X₁ × X₂`**:
$$\frac{2(u_1 W_2 - v_1 Z_2 + W_1 u_2 - Z_1 v_2)}{Z_1 W_2 - W_1 Z_2} \;=\; \frac{u_1 + u_2}{Z_1 - Z_2} \;+\; \frac{v_1 + v_2}{W_1 - W_2}. \tag{*}$$

Also record the exact factorized coefficients of `u₁` and `v₁` in `LHS(*) - RHS(*) = 0`:
$$\mathrm{Coeff}(u_1) = \frac{Z_1 W_2 + W_1 Z_2 - 2 Z_2 W_2}{(Z_1 W_2 - W_1 Z_2)(Z_1 - Z_2)}, \qquad \mathrm{Coeff}(v_1) = -\frac{Z_1 W_2 + W_1 Z_2 - 2 Z_2 W_2}{(Z_1 W_2 - W_1 Z_2)(W_1 - W_2)}. \tag{F}$$

**Pole conditions.** For generic `Z₀, W₀ ∈ ℂ` (finite, nonzero, unramified for `Z_j, W_j`, avoiding finitely many poles of `u_j, v_j` and points with `Z_j` or `W_j ∈ {0, ∞}`):
- **(P1):** Whenever `q₁ ∈ X₁, q₂ ∈ X₂` have `Z₁(q₁) = Z₂(q₂) = Z₀` and `W₁(q₁) ≠ W₂(q₂)`, the simple pole along `{Z₁ = Z₂}` on the RHS of `(*)` must cancel, giving `u₁(q₁) + u₂(q₂) = 0`.
- **(P2):** Symmetrically, whenever `W₁(q₁) = W₂(q₂) = W₀` and `Z₁(q₁) ≠ Z₂(q₂)`, we have `v₁(q₁) + v₂(q₂) = 0`.
- **(P3):** For generic `m₀ ∈ ℂ^×`, whenever `m₁(q₁) = m₂(q₂) = m₀` and `q₁ ≠ q₂`, writing `Z₂ = λ Z₁, W₂ = λ W₁` (`λ ≠ 1`), the simple pole along `{Z₁ W₂ = W₁ Z₂}` on the LHS of `(*)` forces `h₁(q₁) + h₂(q₂) = 0`, where `h_j := u_j/Z_j - v_j/W_j = dm_j / (m_j ω_j)`.

---

### Case I: Two distinct curves (`γ₁ ≠ γ₂`, i.e., `X₁ ≠ X₂`)

Since `X₁, X₂` are distinct irreducible curves, they intersect in finitely many points. Thus for generic `Z₀ ∈ ℂ`, every pair `(q₁, q₂)` with `Z₁(q₁) = Z₂(q₂) = Z₀` has `W₁(q₁) ≠ W₂(q₂)`. Since `Z₁ : X₁ → ℙ¹` and `Z₂ : X₂ → ℙ¹` are surjective, (P1) implies `u₁` is constant on generic fibers of `Z₁`, so `u₁ = U(Z₁)` and `u₂ = -U(Z₂)` for a unique nonzero rational function `U ∈ ℂ(T)` (e.g. `U(Z₁) = (deg Z₁)^{-1} Tr_{ℂ(X₁)/ℂ(Z₁)}(u₁)`). Symmetrically, (P2) yields `v₁ = V(W₁)` and `v₂ = -V(W₂)` with `V = \overline{U}` (by reality).

Substituting into `(*)` gives:
$$\frac{2\bigl(U(Z_1) W_2 - V(W_1) Z_2 - W_1 U(Z_2) + Z_1 V(W_2)\bigr)}{Z_1 W_2 - W_1 Z_2} = \frac{U(Z_1) - U(Z_2)}{Z_1 - Z_2} + \frac{V(W_1) - V(W_2)}{W_1 - W_2}. \tag{**}$$

Letting `Z₂ → Z₁ = Z` in `(**)` (with `q₁ ∈ X₁, q₂ ∈ X₂` having `Z₁ = Z₂ = Z` and `W₁ ≠ W₂`) yields:
$$\frac{V(W_2) - V(W_1)}{W_2 - W_1} = U'(Z) - \frac{2 U(Z)}{Z}. \tag{E1}$$

#### Subcase I-A: `U` (equivalently `V`) has a finite pole `Z₀ ∈ ℂ` (possibly `0`)

Pick `q₁ ∈ X₁` with `Z₁(q₁) = Z₀` and local uniformizer `t` on `X₁`, and fix a generic `q₂ = (Z₂, W₂) ∈ X₂`. Write `U(Z₁(t)) = A t^{-a} + …` (`a ≥ 1, A ≠ 0`) and `V(W₁(t)) = B t^{-b} + …` (`B ≠ 0` if `V(W₁)` non-constant).

- If `W₁(q₁) = ∞` (say `W₁ ~ d t^{-β}`, `β ≥ 1`): in `LHS(*) - RHS(*)`, `Coeff(U(Z₁)) = -(Z₀ - Z₂)^{-1} + O(t)` and `Coeff(V(W₁)) = W₁^{-1} + O(t^{2β}) = d^{-1} t^β + O(t^{2β})`, while the `U(Z₂), V(W₂)` terms are `O(1)`. Since `a ≥ 1`, the singular terms yield either `-A/(Z₀ - Z₂) ≡ 0`, `B/d ≡ 0`, or `-A/(Z₀ - Z₂) + B/d ≡ 0` on `X₂` — all impossible since `Z₂` is non-constant.
- Thus `W₁(q₁) = W₁⁰ ∈ ℂ` is finite. By `(F)`, the singular terms of `(**)` as `t → 0` give:
  - If `a ≠ b`: `Z₀ W₂ + W₁⁰ Z₂ - 2 Z₂ W₂ ≡ 0` on `X₂`. Since isotropic lines are excluded, `Z₀, W₁⁰ ≠ 0` and `X₂` is a real **circle through `0`** (if the equation were not real, `X₂` would lie in the intersection of two distinct irreducible conics, finite).
  - If `a = b`: either `Z₀ W₂ + W₁⁰ Z₂ - 2 Z₂ W₂ ≡ 0` (circle through `0`), or `A(W₁⁰ - W₂) - B(Z₀ - Z₂) ≡ 0` (a real **line**, necessarily **not through `0`** since lines through `0` are excluded).

Swapping `X₁ ↔ X₂` (replacing `U, V` by `-U, -V`) shows that **both** `γ̃₁` and `γ̃₂` — and hence both `γ₁` and `γ₂` — are each a **line not through `0`** or a **circle through `0`**. We eliminate all three unordered pairs by checking `f_y / f_s = a(y)/b(s)` (primal `f = 4R²`) or `g_t / g_s = a(t)/b(s)` (inverted `g`) via asymptotic ratios (so constant factors are eliminated rigorously):

1. **Two distinct lines not through `0` (`γ₁, γ₂`).** Rotate and scale so `p₁(y) = (1, y)`, `p₂(s) = c(cos φ, sin φ) + s(-sin φ, cos φ)` with `c > 0`.
   - *Parallel (`sin φ = 0`, `c ∈ ℝ \ {0, 1}`):* As `y → ∞`, `f ~ y²(c²+s²)/c²`, giving `b(s)/b(s₀) = [s/(c²+s²)] / [s₀/(c²+s₀²)]`. As `s → ∞`, `f ~ s²(1+y²)`, giving `a(y)/a(y₀) = [y/(1+y²)] / [y₀/(1+y₀²)]`. Matching `s → ∞` gives `f_y/f_s = [y/(1+y²)] / [s/(c²+s²)]` identically. Thus `f` is constant along the connected curve `(1+y²)(c²+s²) = 4c²` with `y(s) = +√(4c²/(c²+s²) - 1)` for `s` between `0` and `c` (excluding `s = c`), contradicting that `f(√3, 0)` is finite while `f(y(s), s) → ∞` as `s → c` (where `y(s) → 1`, `s - cy → 0`).
   - *Intersecting (`sin φ ≠ 0`):* As `y → ∞`, `f ~ y²(c²+s²)/(c cos φ - s sin φ)²`, so `y (f_y/f_s)(y, s)` converges to a finite nonzero limit for generic `s`. As `s → ∞`, `f ~ s²(1+y²)/(cos φ + y sin φ)²`, giving `a(y)/a(y₀) = h(y)/h(y₀)` where `h(y) = d/dy log[(1+y²)/(cos φ + y sin φ)²] = O(y^{-2})` as `y → ∞`. Hence `f_y/f_s = C h(y)/b(s) = O(y^{-2})`, contradicting `y (f_y/f_s) → const ≠ 0`.

2. **One line not through `0` (`γ₁`) and one circle through `0` (`γ₂`).** Rotate so `γ₂ : p₂(θ) = R(1 + cos θ, sin θ)` (`R > 0`) and `γ₁ : p₁(y) = d e_φ + y e_φ^⊥` (`d > 0`, `e_φ = (cos φ, sin φ)`). As `y → ∞`, `f(y, θ) ~ y² sec²(θ/2 - φ)`, so `(f_θ/f_y)(y, θ) / (f_θ/f_y)(y, θ₀) → tan(θ/2 - φ)/tan(θ₀/2 - φ)`.
   - *If `sin φ ≠ 0`:* Setting `θ_* = 2φ + π` gives `b(θ_*) = ∞`, forcing `f_y(y, θ_*) ≡ 0` for all `y` (as `p₂(θ_*) = -2R sin φ · e_φ^⊥ ≠ 0` is a smooth finite point). Direct evaluation gives `f(y, θ_*) = (d²+y²)(d²+(y-s₀)²)/d²` (`s₀ = -2R sin φ ≠ 0`), which is non-constant (degree 4 in `y`), contradiction.
   - *If `sin φ = 0` (say `φ = 0`):* Expanding at `θ = π - ε` (`ε → 0⁺`) gives `log f(y, π-ε) = log[(d²+y²)²/d²] + ε(y/d - 2Ry/(d²+y²)) + O(ε²)`, so `(f_y/f_θ)(y, π-ε) → -4d / (d²+y²-2dR)`. Thus `a(y)/a(y₀) = (d²+y₀²-2dR)/(d²+y²-2dR) = O(y^{-2})` as `y → ∞`. Yet at `θ = π/2`, `y(f_y/f_θ)(y, π/2) → 2/tan(π/4) = 2 ≠ 0`, contradiction.

3. **Two distinct circles through `0` (`γ₁, γ₂`), equivalently two distinct lines not through `0` (`γ̃₁, γ̃₂`).**
   - *Parallel (`γ̃₁ : x = 1, γ̃₂ : x = c`, `c ∈ ℝ \ {0, 1}`):* `g(t, s) = (s - ct)² / ((1-c)² + (t-s)²)`. Letting `s → ∞` gives `g = 1 + 2(1-c)t/s + O(s^{-2})`, so `a(t)/a(t₀) = t₀/t`; letting `t → ∞` gives `b(s)/b(s₀) = s₀/s`; matching `s → ∞` gives `g_t/g_s = -s/t` identically. Thus `g` is constant along the ray `t = s > 0`, contradicting `g(1, 1) = 1 ≠ 4 = g(2, 2)`.
   - *Intersecting (`q₁ = p_* + t e₁, q₂ = p_* + s e₂`, `e₁ × e₂ = sin φ ≠ 0`, `d_j = p_* × e_j ≠ 0`):* `g(t, s) = N²/D` with `N = d₂ s - d₁ t + ts sin φ`, `D = t² + s² - 2ts cos φ`. Write `A(t) = d₂ + t sin φ`, `B(s) = -d₁ + s sin φ`.
     - As `s → ∞`: `g_t/g_s ~ -s² sin φ / [t(A(t) cos φ - d₁)]`, giving `a(t)/a(t₀)`.
     - As `t → ∞`: `g_t/g_s ~ -s(B(s) cos φ + d₂) / (t² sin φ)`, giving `b(s)/b(s₀)`.
     - Matching `s → ∞` forces `cos φ ≠ 0` and `g_t/g_s = -(1/cos φ) · s(B(s) cos φ + d₂) / [t(A(t) cos φ - d₁)]` identically.
     - On `N(t, s) = 0` (`s = d₁ t / A(t)`), `g_t/g_s = N_t/N_s = -d₁ d₂ / A(t)²`, whereas substituting into the RHS gives `-(d₁ d₂ / (A(t)² cos φ)) · (A(t) - d₁ cos φ)/(A(t) cos φ - d₁)`. Equating forces `A(t) sin² φ ≡ 0`, contradicting `sin φ ≠ 0`.

#### Subcase I-B: `U` and `V` have no finite poles (polynomials of equal degree `d ≥ 0`)

Write `U(Z) = a_d Z^d + …`, `V(W) = b_d W^d + …` (`a_d, b_d ≠ 0`, `b_d = \bar{a}_d`).

- **`d = 0`:** `U = a₀, V = b₀` (not both 0). `(**)` gives `a₀(W₂ - W₁) + b₀(Z₁ - Z₂) ≡ 0`, forcing `X₁ = X₂` to be the same line, contradiction.
- **`d = 1`:** `U = a₁ Z + a₀, V = b₁ W + b₀`. `(**)` simplifies to
  $$(a_1 + b_1)(Z_1 W_2 - W_1 Z_2) + 2 a_0 (W_2 - W_1) + 2 b_0 (Z_1 - Z_2) \equiv 0.$$
  - If `a₁ + b₁ ≠ 0`, setting `α = -2b₀/(a₁+b₁)` and `β = 2a₀/(a₁+b₁)` gives `(Z₁+β)(W₂-α) = (W₁-α)(Z₂+β)`, so `X₁ = X₂` is the same line through `(-β, α)`, contradiction.
  - If `a₁ + b₁ = 0` and `(a₀, b₀) ≠ (0, 0)`, then `a₀ W₂ - b₀ Z₂ = a₀ W₁ - b₀ Z₁ = const`, again forcing `X₁ = X₂` to be the same line, contradiction.
  - If `a₁ + b₁ = 0` and `a₀ = b₀ = 0`, then `U(Z) = a₁ Z, V(W) = -a₁ W` with `b₁ = \bar{a}_1 = -a₁`, i.e., `a₁ ∈ i ℝ^×`. Then `dW_j/dZ_j = -W_j/Z_j` integrates to `Z_j W_j = r_j²`, so `γ̃₁, γ̃₂` (and hence `γ₁, γ₂`) are **concentric circles centered at `0`**.
- **`d ≥ 2`:** On any branch of `X₁` with `Z₁ → ∞` or `W₁ → ∞` (with local uniformizer `t`, `Z₁ ~ c t^{-α}, W₁ ~ d₀ t^{-β}`), if `α > β ≥ 0` then `Coeff(U(Z₁)) U(Z₁) ~ a_d c^{d-1} t^{-(d-1)α}` strictly dominates all other terms in `(**)` (impossible); symmetrically `β > α` is impossible. Thus `α = β ≥ 1` on every infinite branch of `X₁` and `X₂`, and the leading `O(t^{-(d-1)α})` term gives `a_d m_j^{d-1} = b_d` for every infinite slope `m_j = lim Z_j/W_j ∈ ℂ^×`.
  Applying `(E1)` along any pair of infinite branches `(m₁, m₂)` of `(X₁, X₂)` as `Z → ∞` gives:
  $$a_d Z^{d-1} \sum_{j=0}^{d-1} \left(\frac{m_2}{m_1}\right)^j = (d - 2) a_d Z^{d-1} + O(Z^{d-2}).$$
  Since `(m₂/m₁)^{d-1} = b_d/b_d = 1`, the sum equals `d` if `m₁ = m₂` and `1` if `m₁ ≠ m₂`.
  - If `d = 2`: `m₂/m₁ = 1` forces `2 = 0`, contradiction.
  - If `d ≥ 4`: neither `d` nor `1` equals `d - 2`, contradiction.
  - If `d = 3`: we must have `m₂ = -m₁` for **every** pair `(m₁, m₂)`, so `X₁` has a single slope `m₁` at `∞` and `X₂` has a single slope `-m₁` at `∞`. Rotate so `m₁ = 1`, rescale `U, V` so `a₃ = b₃ = 1`. Writing `τ = 1/Z₁` (`Z₁ = τ^{-1}, W₁ = τ^{-1} + e₁ + …`) and keeping `q₂ ∈ X₂` generic in `(**)`: the `O(τ^{-1})` term equates `Z₂ + W₂ + const` with a degree-0 rational function `(2p W₂ - 2q Z₂)/(W₂ - Z₂)`. Clearing `W₂ - Z₂` places `X₂` in a conic `W₂² - Z₂² + C₁(W₂ - Z₂) - 2p W₂ + 2q Z₂ = 0`, which factors as `(W₂ - Z₂ - e₂)(W₂ + Z₂ - s₂) = A₂`. If `A₂ ≠ 0`, `X₂` is an irreducible hyperbola having **both** slopes `±1` at `∞`, contradicting that `X₂` has only slope `-1` at `∞`. Thus `A₂ = 0`, so `X₂` is a line of slope `-1`; symmetrically `X₁` is a line of slope `+1`. Shifting to their intersection `(z_*, w_*) ≠ (0, 0)` (`W₁' = Z₁', W₂' = -Z₂'`), the ODE `V(W) dZ = U(Z) dW` yields `V(Z') = U(Z')` and `V(-Z') = -U(Z')`, so `U(Z') = Z'³ + a₁ Z'`. Now `(E1)` at `Z = z_* + t` gives `t² + a₁ = 3t² + a₁ - 2(t³ + a₁ t)/(z_* + t)`. Regularity at `t = -z_*` forces `a₁ = -z_*²`, leaving `t² + 2z_* t - z_*² = t² - z_*²`, contradicting `z_* ≠ 0`.

This completes **Case I**.

---

### Case II: Single curve (`γ₁ = γ₂ = γ`, i.e., `X₁ = X₂ = X`)

Because `g(q₁, q₂) = g(q₂, q₁)`, swapping `q₁ ↔ q₂` in `d₁ g(q₁, q₂)/d₂ g(q₁, q₂) = ω₁(q₁)/ω₂(q₂)` yields `(ω₁(q₁)/ω₂(q₁))(ω₁(q₂)/ω₂(q₂)) = 1` on `X × X`. Setting `q₁ = q₂` gives `ω₁ = ±ω₂` identically on `X`.

#### Subcase II-A: `ω₁ = -ω₂` (difference form)

Then `g(q₁, q₂) = G(α(q₁) - α(q₂))` locally (since `β' = -α'`), so along the diagonal `q₂ → q₁`, `g(q, q) = d(0, T_q γ̃)² = G(0) = R₀²` is constant on `Ũ`.
- If `R₀ = 0`, every tangent line passes through `0`, so `γ̃` (and `γ`) is a line through `0` (excluded).
- If `R₀ > 0` and curvature vanishes identically on `Ũ`, then `γ̃` is a line at distance `R₀` from `0`, so `γ` is a circle through `0` (excluded).
- Otherwise, the tangent normal angle `θ` varies monotonically on an open sub-arc, and the support function satisfies `L(θ) ≡ ±R₀`, so `q(θ) = ±R₀(cos θ, sin θ)` lies on a circle centered at `0`. By irreducibility, `γ̃` and `γ` are **circles centered at `0`**.

#### Subcase II-B: `ω₁ = +ω₂` (sum form)

Write `ω = ω₁ = ω₂`, `u = u₁ = u₂ = dZ/ω`, `v = v₁ = v₂ = dW/ω`.

**Step 1 (Degree bound `≤ 2`).** Suppose `deg_Z(X) ≥ 3`. For generic `Z₀ ∈ ℂ`, pick three distinct points `q₁, q₂, q₃ ∈ X` with `Z(q_i) = Z₀` (hence pairwise distinct `W(q_i)`). By (P1), `u(q₁) + u(q₂) = u(q₁) + u(q₃) = u(q₂) + u(q₃) = 0`, forcing `u(q₁) = 0`, contradicting `u ≢ 0`. By (P2) and (P3) identically:
$$\deg_Z(X) \le 2, \qquad \deg_W(X) \le 2, \qquad \deg_{Z/W}(X) \le 2.$$

**Step 2 (`deg_Z(X) = 1`, equivalently `deg_W(X) = 1`).** Then `W = (aZ+b)/(cZ+d)`, so `γ̃` is a real line or real circle. Lines through `0` are excluded; lines not through `0` invert to circles through `0` (excluded); circles centered at `0` are allowed. For a circle not centered at `0` and not through `0`, rotate so `q(t) = (c + R cos t, R sin t)` (`c, R > 0, c ≠ R`). The signed distance from `0` to the chord `\overline{q(t) q(s)}` is `d(t, s) = c cos((t+s)/2) + R cos((t-s)/2)`. Then `(d_t/d_s)(0, s) = (c - R)/(c + R)` is constant in `s`, forcing `α'(s)` constant, yet `(d_t/d_s)(π/2, π/2) = 1 ≠ (c - R)/(c + R)`, contradiction.

**Step 3 (`deg_Z(X) = deg_W(X) = 2`, `deg_{Z/W}(X) ≤ 2`).** Write the defining irreducible `(2, 2)`-equation of `X` in `ℙ¹ × ℙ¹`:
$$c_{22} Z^2 W^2 + (c_{21} Z + c_{12} W) ZW + (c_{20} Z^2 + c_{11} ZW + c_{02} W^2) + (c_{10} Z + c_{01} W) + c_{00} = 0.$$
Substituting `Z = m W` yields a polynomial in `W` over `ℂ(m)` whose number of non-constant, nonzero, finite roots is `≤ 2`. Since `X` is irreducible, one of three cases holds:
1. `c_{22} = c_{21} = c_{12} = 0`: `X` is a non-circle, non-line real **conic** (`c_{20} = \bar{c}_{02} ≠ 0`).
2. `c_{00} = c_{10} = c_{01} = 0`: `X` is the **inverse of a non-circle, non-line real conic**.
3. `c_{22} = c_{00} = 0` with `c_{12} = \bar{c}_{21} ≠ 0`: `X` is a **circular cubic through `0`**.

**No-finite-asymptote lemma.** *`X` has no point `(Z₀, ∞)` with `Z₀ ∈ ℂ`.*
*Proof.* Let `t` be a local uniformizer at `q₁ = (Z₀, ∞) ∈ X`, with `Z₁ = Z₀ + c t^α + …` (`α ≥ 1`), `W₁ = d t^{-β} + …` (`β ≥ 1`), and `ω = κ t^k (1 + …) dt` (`κ ≠ 0, k ∈ ℤ`). For fixed generic `q₂ = (Z₂, W₂) ∈ X`, expanding `LHS(*) - RHS(*) = 0` gives:
- `u₁` term: `O(t^{α - 1 - k})`;
- `v₁` term: `(W₁^{-1} + O(t^{2β}))(-dβ κ^{-1} t^{-β-1-k}) = -(β/κ) t^{-k-1} (1 + O(t^β))`;
- `u₂` term: `(-2/Z₂ - 1/(Z₀ - Z₂) + O(t)) u(q₂) = [(Z₂ - 2Z₀)/(Z₂(Z₀ - Z₂))] u(q₂) + O(t)`;
- `v₂` term: `O(t^β)`.

If `k ≥ 0`, the `t^{-k-1}` term strictly dominates, contradicting `β/κ ≠ 0`. If `k = -1`, the `t⁰` term gives `[(Z₂ - 2Z₀)/(Z₂(Z₀ - Z₂))] u(q₂) = β/κ`, so `u` is a rational function of `Z` alone, contradicting `u(τ_Z(q)) = -u(q)` (since `deg_Z = 2`). If `k ≤ -2`, the `t⁰` term gives `u(q₂) ≡ 0`, contradiction. ∎

This lemma immediately eliminates **Case 3** (since `c_{12} ≠ 0` gives the finite asymptote `Z₀ = -c_{02}/c_{12}`) and **Case 2** (writing the original conic as `a Z² + b ZW + \bar{a} W² + c Z + \bar{c} W + d = 0` with `a ≠ 0`, its inverse is `a Z² + b ZW + \bar{a} W² + c Z² W + \bar{c} Z W² + d Z² W² = 0`, and letting `W → ∞` yields `d Z² + \bar{c} Z + \bar{a} = 0`, which has a finite root `Z₀ ∈ ℂ` unless `d = c = 0`, reducible as two lines through `0`).

**Eliminating Case 1 (real non-circle, non-line conic `X ≅ ℙ¹`).**
- *No finite zeros of `ω`:* Suppose `q₀ = (Z₀, W₀) ∈ ℂ²` is a zero of `ω` of order `r ≥ 1`. Since `X` is smooth, at least one of `Z₁ - Z₀, W₁ - W₀` vanishes to order `1` at `q₀`, so at least one of `u₁ = dZ₁/ω, v₁ = dW₁/ω` has a pole at `q₀`. By `(F)` (exact same argument as Subcase I-A), `X` must be a circle through `0` or a line not through `0`, contradiction.
- *Exact order `k = 0` at every point at `∞`:* Every infinite point `q_∞ ∈ X` has `Z₁ = c t^{-α} + e₁ t^{-α+1} + …`, `W₁ = d t^{-α} + e₂ t^{-α+1} + …` (`c, d ≠ 0`), with `α = 1` (two distinct points for ellipse/hyperbola) or `α = 2` (one point for parabola). Write `ω = κ t^k (1 + …) dt`, `p = -1 - k`, `λ = -α/κ ≠ 0`. In `LHS(*) - RHS(*) = 0`:
  - The `t^p` terms of `u₁` and `v₁` cancel (`λ - λ = 0`).
  - The `u₂, v₂` terms are `2(d u(q₂) - c v(q₂))/(c W₂ - d Z₂) + O(t)`.
  - If `k ≤ -1` (`p ≥ 0`), the `u₁, v₁` sum is `O(t^{p+1}) = o(1)`, so the `t⁰` term forces `d u(q₂) - c v(q₂) ≡ 0`, i.e., `d Z - c W = const`, contradicting `deg_Z(X) = 2`.
  - If `k ≥ 1`, write `u₁/Z₁ = λ t^{-k-1} + μ₁ t^{-k} + …` and `v₁/W₁ = λ t^{-k-1} + μ₂ t^{-k} + …`. Then the `O(t^{-k})` term strictly dominates the `O(1)` `u₂, v₂` terms:
    - For `α = 1` (ellipse/hyperbola), it gives `[(c W₂ + d Z₂)/(c W₂ - d Z₂)][(μ₁ - μ₂) - (d Z₂ - c W₂)/(κ cd)] ≡ 0`, simplifying to `c W₂ - d Z₂ = -κ cd (μ₁ - μ₂) = const`, contradiction.
    - For `α = 2` (parabola, rotating so `x = a y² + β y + γ` with `a > 0`, `y = 1/t`, giving `e₁/c - e₂/d = 2i/a ≠ 0`), it gives `[(W₂ + Z₂)/(W₂ - Z₂)] · (2i/(aκ)) ≡ 0`, contradiction.
  Hence `k = 0` at every point at `∞`.
- *Final contradiction via `deg(ω) = -2`:* Since `X ≅ ℙ¹` and `ω` has no zeros anywhere and no poles at `∞`, its poles are all finite (`∈ ℂ²`) and have total order `2`. Moreover, by (P1) and (P2), the deck involutions `τ_Z, τ_W ∈ PGL₂(ℂ)` satisfy `τ_Z^* ω = τ_W^* ω = -ω`, so both preserve the pole set `S` of `ω` and both preserve the infinite set `I_∞ = {q_∞}` (the poles of `Z` and `W`). Note `τ_Z ≠ τ_W` since `(Z, W)` is birational onto `X`.
  - If `|S| = 1` (double pole): place `S` at `s = ∞` in `ℙ¹`, so `ω = const · ds`. Then `τ_Z(s) = β_Z - s` and `τ_W(s) = β_W - s`. Since `S ∩ I_∞ = ∅`, `I_∞ ⊂ ℂ`: if `|I_∞| = 1` (`{s_∞}`), then `β_Z = 2s_∞ = β_W`; if `|I_∞| = 2` (`{s₁, s₂}`), then `τ_Z, τ_W` swap `s₁ ↔ s₂` (as `Z, W` have simple poles at `s₁, s₂`), giving `β_Z = s₁ + s₂ = β_W`. Either way `τ_Z = τ_W`, contradiction.
  - If `|S| = 2` (two distinct simple poles): place `S` at `{0, ∞}`, so `ω = const · ds/s`. Any involution in `PGL₂(ℂ)` negating `ds/s` has the form `s ↦ a/s` (swapping `0 ↔ ∞`). Thus `τ_Z(s) = a/s` and `τ_W(s) = b/s`. Since `I_∞ ⊂ ℂ^×`: if `I_∞ = {s_∞}` then `a = s_∞² = b`; if `I_∞ = {s₁, s₂}` then `τ_Z, τ_W` both swap `s₁ ↔ s₂`, giving `a = s₁ s₂ = b`. Either way `τ_Z = τ_W`, contradiction.

This completes **Theorem 1**. ∎

---

## 4. Main Theorems & Corollaries for Erdős #831 (draft proofs)

**Theorem 2 (Single-Anchor Distinct Circumradii on Algebraic Curves).**
Let `γ₁, γ₂ ⊂ ℝ²` be irreducible real algebraic curves of degree at most `D`, and let `a ∈ ℝ²` be a point such that neither `γ₁` nor `γ₂` is a line through `a`.
1. *(Single curve, `γ₁ = γ₂ = γ`)* Assume `γ` is not a line and not a circle (centered at or passing through `a`). For any `n` points `P ⊂ γ(ℝ)`,
   $$\bigl|\{R(a, p, q) : p, q ∈ P,\; a, p, q \text{ noncollinear}\}\bigr| = Ω(D^{-106/3} n^{4/3}).$$
2. *(Two distinct curves, `γ₁ ≠ γ₂`)* Assume `γ₁, γ₂` are not concentric circles centered at `a`. For any `P₁ ⊂ γ₁(ℝ)` of size `m` and `P₂ ⊂ γ₂(ℝ)` of size `n`,
   $$\bigl|\{R(a, p, q) : p ∈ P₁, q ∈ P₂,\; a, p, q \text{ noncollinear}\}\bigr| = Ω_D\bigl(\min\{m^{2/3} n^{2/3},\; m^2,\; n^2\}\bigr).$$

*Proof.* Translate `a = (0, 0)`. For small `m, n` relative to `D` (specifically `m` or `n < 2D² + 2D`, assuming at least one noncollinear triple `(a, p, q)` exists — automatic in (2) once `m, n ≥ D + 1`, and in (1) once `n ≥ 2` since `γ` is not a line through `a`), the claim follows by shrinking the implied constant (`h ≥ 1`, and `D^{-106/3}(2D² + 2D)^{4/3} = O(1)`). For `m, n > D²`, each `γ_j` is geometrically irreducible over `ℂ` (otherwise `γ_j = h\bar{h}` with `h, \bar{h}` distinct irreducibles of degree `D/2`, so `|γ_j(ℝ)| ≤ (D/2)² < n` by Bézout). Moreover, a geometrically irreducible curve of degree `D` has at most `C(D-1, 2) < D²` singular points, hence at most `C(D-1, 2)` isolated real points (by the implicit function theorem), so `γ_j^{reg}(ℝ)` contains a nonempty 1D real-analytic arc.

After a generic rotation so neither `γ_j` is a vertical line, project `P₁, P₂` onto the `x`-axis and retain one point per distinct `x`-coordinate, obtaining `P₁' ⊂ P₁, P₂' ⊂ P₂` with `m' = |A| ≥ m/D`, `n' = |B| ≥ n/D`. Let `C = {4 R(0, p, q)² : p ∈ P₁', q ∈ P₂', p × q ≠ 0, p ≠ q}`, `K = |C|`.

Consider the rational map `π : (γ₁ × γ₂) \ {p₁ × p₂ = 0} → ℂ³`, `(p₁, p₂) ↦ (x(p₁), x(p₂), 4 R(0, p₁, p₂)²)`. Since `γ₁ × γ₂` is irreducible over `ℂ`, `W := \overline{\mathrm{im}(π)}` is an irreducible surface defined over `ℝ` (dimension 2 since projection to `(x₁, x₂)` is dominant), cut out by a single absolutely irreducible polynomial `F(x₁, x₂, r) ∈ ℝ[x₁, x₂, r]`.
- `deg_r(F) ≤ D²` (generic `(x₁, x₂)` has `≤ D²` lifts `(p₁, p₂)`).
- `deg_{x₁}(F) ≤ 4D²` and `deg_{x₂}(F) ≤ 4D²`. Rigorously, since `im(π)` is constructible and dense in `W = Z(F)`, `W \ im(π)` lies in a proper closed subset `E ⊊ W` of dimension `≤ 1`, whose projection to `(x₂, r)` is contained in a proper curve `Q(x₂, r) = 0`. Since `F` is irreducible over `ℂ` (char `0`) and `∂F/∂x₁ ≢ 0`, both `lc_{x₁}(F)` and `Res_{x₁}(F, ∂F/∂x₁)` are nonzero polynomials in `(x₂, r)`. Choosing `(x₂⁰, r⁰) ∈ ℂ²` where `lc_{x₁}(F) · Res_{x₁}(F, ∂F/∂x₁) · Q ≠ 0` (and avoiding the finitely many `x₂` with `p₂ = (0, 0)`, `x₂² + y₂² = 0`, or `r(·, p₂)` constant on `γ₁`), `F(x₁, x₂⁰, r⁰)` has `deg_{x₁}(F)` distinct roots `x₁`, each lifting to some `(p₁, p₂) ∈ (γ₁ × γ₂) \ {p₁ × p₂ = 0}`. Each of the `≤ D` lifts `p₂` gives a degree-4 equation `r⁰(x₁y₂ - y₁x₂)² = (x₁²+y₁²)(x₂²+y₂²)((x₁-x₂)²+(y₁-y₂)²)` not vanishing identically on `γ₁`, meeting `γ₁` in `≤ 4D` points by Bézout. Thus `deg_{x₁}(F) ≤ 4D²`, symmetrically `deg_{x₂}(F) ≤ 4D²`, and `d := deg(F) ≤ deg_{x₁}(F) + deg_{x₂}(F) + deg_r(F) ≤ 9 D²`.
- `∂F/∂r ≢ 0` (projection to `(x₁, x₂)` is dominant). `∂F/∂x₁ ≢ 0` and `∂F/∂x₂ ≢ 0` (otherwise `R(0, p₁, p₂)` depends on only one variable, forcing `γ₁ = γ₂` to be a circle through `0`).
- `dim Z_ℝ(F) = 2` (on the product of smooth real arcs of `γ₁, γ₂` with `x_j' ≠ 0`, `π` is a real-analytic immersion, so `Z_ℝ(F)` contains a 2D real-analytic submanifold).

Apply Raz–Sharir–de Zeeuw (Theorems 1.2 + 1.3) to `F` and `A × B × C`. Property `(ii)_ℝ` cannot hold: the 2D image of the real-analytic arcs under `π` cannot lie in the 1D subvariety `Z₀`, so some smooth `v = π(p₁⁰, p₂⁰) ∉ Z₀` gives a local real-analytic representation `φ₁(x₁(p₁)) + φ₂(x₂(p₂)) + φ₃(4R(0,p₁,p₂)²) = 0`, contradicting Theorem 1.

Hence `(i*)` holds! Each `p₁ ∈ P₁'` has at most `D` collinear partners `p₂ ∈ P₂'` with `p₁ × p₂ = 0` (and at most `1` with `p₂ = p₁`), so `|Z(F) ∩ (A × B × C)| ≥ m'(n' - D - 1) ≥ ½ m' n'` for `n' ≥ 2D + 2`.
- In the single-curve case (`m' = n'`, `K < m'^{4/3}`):
  `½ m'² ≤ C₀(d^{13/2} K^{1/2} m'^{4/3} + d^{17/2} K^{1/2}(K^{1/2} + 2m')) ≤ 4 C₀ d^{17/2} K^{1/2} m'^{4/3}`,
  yielding `K ≥ m'^{4/3} / (64 C₀² d^{17}) = Ω(D^{-106/3} n^{4/3})` (since `m' ≥ n/D` and `d ≤ 9 D²`).
- In the two-curve case (`m' ≤ n'`):
  `½ m' n' ≤ C₀(d^{13/2} K^{1/2} m'^{2/3} n'^{2/3} + d^{17/2} K^{1/2}(K^{1/2} + m' + n'))`.
  If `K ≥ m' n'`, then `K ≥ min(m'^{2/3} n'^{2/3}, m'²)`. Otherwise `K^{1/2} < (m' n')^{1/2} ≤ n'`, so `K^{1/2} + m' + n' ≤ 3 n'`, giving `m' n' = O_D(K^{1/2}(m'^{2/3} n'^{2/3} + n'))`, hence `K = Ω_D(min(m'^{2/3} n'^{2/3}, m'²)) = Ω_D(min(m^{2/3} n^{2/3}, m², n²))`. ∎

**Corollary 1 (Erdős #831 on algebraic curves, reducible or irreducible).**
*Let `P ⊂ ℝ²` be `n` points in general position contained in any (possibly reducible) real algebraic curve `γ` of degree `D`. Then*
$$h(P) = Ω(D^{-110/3} n^{4/3})$$
*(and `Ω(D^{-106/3} n^{4/3})` if `γ` is irreducible), achieved even among triangles sharing a single fixed point `a ∈ P`.*

*Proof.* Factor `γ` over `ℝ` into `k ≤ D` irreducible components. By pigeonhole, some irreducible component `γ_i` (of degree `≤ D`) contains `≥ n/D` points of `P`. Pick any `a ∈ P` (so `a` cannot be collinear with `2` other points of `P`, ruling out lines through `a`). For `n > 3D`, `|P ∩ γ_i| ≥ 4`, so general position rules out `γ_i` being a line or a circle. Apply Theorem 2(1) to `P ∩ γ_i` (removing `a` if `a ∈ γ_i`). ∎

**Corollary 2 (Reverse curve-capture bound).**
*If `P ⊂ ℝ²` is in general position and determines at most `K` distinct circumradii, then every real algebraic curve of degree `D` contains at most `O(D^{55/2} K^{3/4})` points of `P` (and every irreducible degree-`D` curve contains at most `O(D^{53/2} K^{3/4})` points).*

**Comparison:** Unconditionally (relying only on published *Duke Math. J.* 2016 RSdZ), Corollary 1 gives exponent `4/3 ≈ 1.3333` on any bounded-degree curve, exceeding the unreviewed general lower bound `242/229 ≈ 1.0568` reported in `srfahd/erdos-831` by `0.276565`.

---

## 5. Caveats & Open Checks Before Publication

- **Independent human/formal verification still needed:** A line-by-line AI audit (2026-12-31) checked Step 0, Case I (all 5 generalized-circle pairs and polynomials `d = 0, 1, 2, 3, ≥ 4`), Case II (degree `≤ 2`, `(2,2)` classification, no-finite-asymptote lemma, conic `k = 0` and `deg(ω) = -2` contradiction), and Theorem 2 (RSdZ hypotheses, `deg(F) ≤ 9 D²`, Corollaries 1–2) with zero fatal bugs found and four minor clarifications applied. Independent human refereeing or Lean 4 formalization is still required before treating the draft as established (Lean/`elan` is unavailable in this environment). Remaining details to scrutinize especially closely: (a) the Zariski-closure degree bound `deg(F) ≤ 9 D²`, (b) ramification in `Z₁` or `W₁` at `q₁ = (Z₀, W₁⁰)` in Subcase I-A and Subcase II-B, (c) reality of `ω_j` in Step 0 (`v_j(σ(q)) = \overline{u_j(q)}`), and (d) small-`n` constants relative to `D`.
- **Novelty check (2026-12-31):** Targeted web searches plus full checks of `srfahd/erdos-831` (`comparison.md`, `incidence.md`, `SUBMISSION.md`) and `erdosledger.com/api/problems/831` (including Yi Yu's three December 2026 Zenodo deposits `24706262`, `24738666`, `24738671`) found zero overlap with our single-anchor inversion + isotropic-coordinate + RSdZ (2016) `Ω_D(n^{4/3})` theorem. See [prior_art.md](prior_art.md) §4. This is still not a guarantee of global novelty across all unpublished literature.
- **Gap to general #831:** Theorem 2 handles bounded-degree algebraic curves; the general problem allows arbitrary general-position sets (where Corollary 2 only rules out `≫ K^{3/4}` points on any single bounded-degree curve).
