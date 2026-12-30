import Mathlib

/-!
# Erdős Problem #628 — `k = 8` claw-free double-critical: the `10`-regular case is impossible

For ALL `n`: there is NO claw-free `8`-chromatic double-critical graph without isolated vertices
and without apex vertices whose degrees all lie in `{9, 10}`.

* Parts 1–5 (verbatim from File #94, `Erdos628_dc_all_k_deg_kp1_nbrs_deg_ge_kp3.lean`): a non-apex
  degree-`(k + 1)` vertex has all neighbours of degree `≥ k + 3`, so such a graph is `10`-regular.
* Part 6 (new): `dc_k8_claw_free_not_10_regular`, a short proof replacing Rolek–Song's Claims 2–6.
  Fix `x`, let `H` be the complement of `G[N(x)]`; then every vertex has `H`-degree `2` or `3`.
  - `partner_colour_not_good`: for an edge `xy`, a `6`-colouring of `G - x - y`, and
    `u ∈ N(x) \ N[y]`, `v ∈ N(x) ∩ N(y)` of the same colour, `v` sees every other colour class
    of `N(x) - y`. (Otherwise Lemma 2.4(a) gives `w ∈ N(y) \ N[x]` of that colour, and
    claw-freeness gives `w` four non-neighbours in `N(y)`.)
  - `struct_deg3`: if `deg_H(y) = 3`, the `3` partners `B` are complete to the other `3` common
    neighbours `C`.
  - `exists_non3`: `H` is not `2`-regular (otherwise `3` good colours exceed
    `|N(y) \ N[x]| = 2`).
  - `no_non3`: at `y` with `deg_H(y) = 3`, the set `C` holds a non-edge path whose two ends miss
    different vertices `u, u'` of `A = N(x) \ N[y]`. This gives the `4`-vertex non-edge path
    `v(u) – u – c₁ – c₂` inside `N(x) ∩ N(u')`, which `struct_deg3` at `u'` rules out.

Pure math, standard Lean 4 axioms only.
-/

open SimpleGraph Finset
open scoped Classical

namespace Erdos628K8ClawFree10Reg

/-! ## Part 1 — Kawarabayashi–Pedersen–Toft lemmas (verbatim from
`Erdos628_dc_all_k_no_adj_deg_kp1.lean`) -/

/-- General-`k` common-color lemma: in any `(k - 2)`-coloring of `G - {u, v}` for a `k`-chromatic
graph (`¬ G.Colorable (k - 1)`), every color `col : Fin (k - 2)` appears on a common neighbor of
`u` and `v`. -/
theorem common_color_in_every_col {n k : ℕ} (hk : 2 ≤ k) (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (k - 1))
    {u v : Fin n} (huv : G.Adj u v)
    (c : (G.induce ({u, v} : Set (Fin n))ᶜ).Coloring (Fin (k - 2)))
    (col : Fin (k - 2)) :
    ∃ z : Fin n, ∃ (hz : z ∈ ({u, v} : Set (Fin n))ᶜ),
      G.Adj u z ∧ G.Adj v z ∧ c ⟨z, hz⟩ = col := by
  by_contra hno
  push Not at hno
  apply hnot
  let dFun : Fin n → Fin (k - 1) := fun x =>
    if hx : x ∈ ({u, v} : Set (Fin n))ᶜ then
      if c ⟨x, hx⟩ = col ∧ G.Adj u x then ⟨k - 2, by omega⟩ else ⟨(c ⟨x, hx⟩).val, by omega⟩
    else if x = u then ⟨col.val, by omega⟩ else ⟨k - 2, by omega⟩
  have hd_u : dFun u = ⟨col.val, by omega⟩ := by simp [dFun]
  have hd_v : dFun v = ⟨k - 2, by omega⟩ := by
    have hvnot : v ∉ ({u, v} : Set (Fin n))ᶜ := by simp
    dsimp only [dFun]; rw [dif_neg hvnot, if_neg huv.ne.symm]
  have hd_mem : ∀ (x : Fin n) (hx : x ∈ ({u, v} : Set (Fin n))ᶜ),
      dFun x = if c ⟨x, hx⟩ = col ∧ G.Adj u x then ⟨k - 2, by omega⟩ else ⟨(c ⟨x, hx⟩).val, by omega⟩ := by
    intro x hx; dsimp only [dFun]; rw [dif_pos hx]
  have hu_prop : ∀ x : Fin n, G.Adj u x → dFun u ≠ dFun x := by
    intro x hux
    rw [hd_u]
    by_cases hxv : x = v
    · subst hxv; rw [hd_v]; intro he; have hv := congrArg Fin.val he; dsimp at hv; have := col.isLt; omega
    · have hx : x ∈ ({u, v} : Set (Fin n))ᶜ := by simp [hux.ne.symm, hxv]
      rw [hd_mem x hx]
      split_ifs with hcond
      · intro he; have hv := congrArg Fin.val he; dsimp at hv; have := col.isLt; omega
      · intro he; have hv := congrArg Fin.val he; dsimp at hv
        exact hcond ⟨Fin.ext hv.symm, hux⟩
  have hv_prop : ∀ x : Fin n, G.Adj v x → dFun v ≠ dFun x := by
    intro x hvx
    rw [hd_v]
    by_cases hxu : x = u
    · subst hxu; rw [hd_u]; intro he; have hv := congrArg Fin.val he; dsimp at hv; have := col.isLt; omega
    · have hx : x ∈ ({u, v} : Set (Fin n))ᶜ := by simp [hxu, hvx.ne.symm]
      rw [hd_mem x hx]
      have hnotc : ¬ (c ⟨x, hx⟩ = col ∧ G.Adj u x) := fun ⟨hca, hux⟩ => hno x hx hux hvx hca
      rw [if_neg hnotc]
      intro he; have hv := congrArg Fin.val he; dsimp at hv; have := (c ⟨x, hx⟩).isLt; omega
  refine ⟨Coloring.mk dFun ?_⟩
  intro p q hpq
  by_cases hpu : p = u
  · subst hpu; exact hu_prop q hpq
  by_cases hpv : p = v
  · subst hpv; exact hv_prop q hpq
  by_cases hqu : q = u
  · subst hqu; exact (hu_prop p hpq.symm).symm
  by_cases hqv : q = v
  · subst hqv; exact (hv_prop p hpq.symm).symm
  have hp : p ∈ ({u, v} : Set (Fin n))ᶜ := by simp [hpu, hpv]
  have hq : q ∈ ({u, v} : Set (Fin n))ᶜ := by simp [hqu, hqv]
  rw [hd_mem p hp, hd_mem q hq]
  split_ifs with hpR hqR
  · exact absurd (hpR.1.trans hqR.1.symm)
      (c.valid (show (G.induce ({u, v} : Set (Fin n))ᶜ).Adj ⟨p, hp⟩ ⟨q, hq⟩ from hpq))
  · intro he; have hv := congrArg Fin.val he; dsimp at hv; have := (c ⟨q, hq⟩).isLt; omega
  · intro he; have hv := congrArg Fin.val he; dsimp at hv; have := (c ⟨p, hp⟩).isLt; omega
  · intro he; have hv := congrArg Fin.val he; dsimp at hv
    exact c.valid (show (G.induce ({u, v} : Set (Fin n))ᶜ).Adj ⟨p, hp⟩ ⟨q, hq⟩ from hpq) (Fin.ext hv)

/-- Every edge `uv` has at least `k - 2` common neighbors. -/
theorem common_nbrs_ge {n k : ℕ} (hk : 2 ≤ k) (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (k - 1))
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable (k - 2))
    {u v : Fin n} (huv : G.Adj u v) :
    k - 2 ≤ (Finset.univ.filter (fun z : Fin n => G.Adj u z ∧ G.Adj v z)).card := by
  obtain ⟨c⟩ := hdbl huv
  let cn := Finset.univ.filter (fun z : Fin n => G.Adj u z ∧ G.Adj v z)
  have hsurj : ∀ col : Fin (k - 2), ∃ z ∈ cn, ∃ hz : z ∈ ({u, v} : Set (Fin n))ᶜ, c ⟨z, hz⟩ = col := by
    intro col
    obtain ⟨z, hz, huz, hvz, hcz⟩ := common_color_in_every_col hk G hnot huv c col
    exact ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huz, hvz⟩, hz, hcz⟩
  let f : Fin (k - 2) → Fin n := fun col => Classical.choose (hsurj col)
  have hf_mem : ∀ col : Fin (k - 2), f col ∈ cn := fun col => (Classical.choose_spec (hsurj col)).1
  have hf_inj : Function.Injective f := by
    intro a b hab
    obtain ⟨_, ha, hca⟩ := Classical.choose_spec (hsurj a)
    obtain ⟨_, hb, hcb⟩ := Classical.choose_spec (hsurj b)
    have : c ⟨f a, ha⟩ = c ⟨f b, hb⟩ := by
      congr 1
      exact Subtype.ext hab
    exact hca.symm.trans (this.trans hcb)
  have hsub : Finset.univ.image f ⊆ cn := by
    intro z hz
    obtain ⟨col, _, rfl⟩ := Finset.mem_image.mp hz
    exact hf_mem col
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin] at hcard
  exact hcard

/-- **Theorem 1 (`non_nbr_deg_le_two`)**:
If `deg(u) = k + 1`, then every `v ∈ N(u)` has at most `2` non-neighbors in `N(u) \ {v}` (`Δ(H̄) ≤ 2`). -/
theorem non_nbr_deg_le_two {n k : ℕ} (hk : 2 ≤ k) (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (k - 1))
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable (k - 2))
    {u v : Fin n} (hdeg : (Finset.univ.filter (fun z : Fin n => G.Adj u z)).card = k + 1)
    (huv : G.Adj u v) :
    (Finset.univ.filter (fun z : Fin n => G.Adj u z ∧ z ≠ v ∧ ¬ G.Adj v z)).card ≤ 2 := by
  let Nu := Finset.univ.filter (fun z : Fin n => G.Adj u z)
  let cn := Finset.univ.filter (fun z : Fin n => G.Adj u z ∧ G.Adj v z)
  let non := Finset.univ.filter (fun z : Fin n => G.Adj u z ∧ z ≠ v ∧ ¬ G.Adj v z)
  have hvNu : v ∈ Nu := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩
  have hpart : cn ∪ non = Nu.erase v := by
    ext z
    simp only [Finset.mem_union, Finset.mem_erase, cn, non, Nu, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨huz, hvz⟩ | ⟨huz, hzv, _⟩)
      · exact ⟨hvz.ne.symm, huz⟩
      · exact ⟨hzv, huz⟩
    · rintro ⟨hzv, huz⟩
      by_cases hvz : G.Adj v z
      · exact Or.inl ⟨huz, hvz⟩
      · exact Or.inr ⟨huz, hzv, hvz⟩
  have hdisj : Disjoint cn non := by
    rw [Finset.disjoint_left]
    intro z h1 h2
    exact (Finset.mem_filter.mp h2).2.2.2 (Finset.mem_filter.mp h1).2.2
  have hcard_sum : cn.card + non.card = k := by
    have hNu : Nu.card = k + 1 := hdeg
    have h1 := congrArg Finset.card hpart
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem hvNu] at h1
    omega
  have hcn : k - 2 ≤ cn.card := common_nbrs_ge hk G hnot hdbl huv
  show non.card ≤ 2
  omega

/-- General `strict nns` lemma: for any edge `ux` and any vertex `y ∉ {u, x}`, `y` cannot be
adjacent to every common neighbor of `u` and `x`! -/
theorem no_nbr_dominates_common_nbrs {n k : ℕ} (hk : 2 ≤ k) (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (k - 1))
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable (k - 2))
    {u x y : Fin n} (hux : G.Adj u x) (hyu : y ≠ u) (hyx : y ≠ x)
    (hdom : ∀ z : Fin n, G.Adj u z → G.Adj x z → G.Adj y z) : False := by
  obtain ⟨c⟩ := hdbl hux
  have hy_in : y ∈ ({u, x} : Set (Fin n))ᶜ := by simp [hyu, hyx]
  obtain ⟨z, hz_in, huz, hxz, hcz⟩ := common_color_in_every_col hk G hnot hux c (c ⟨y, hy_in⟩)
  exact c.valid (show (G.induce ({u, x} : Set (Fin n))ᶜ).Adj ⟨y, hy_in⟩ ⟨z, hz_in⟩ from hdom z huz hxz) hcz.symm

/-- **Theorem 2 (`no_non_nbr_deg_one`)**:
In ANY `k`-chromatic double-critical graph (`k ≥ 2`), no vertex `y ∈ N(u)` can have exact
non-neighbor degree `1` in `N(u) \ {y}` (i.e. a unique non-neighbor `x ∈ N(u) \ {y}`). -/
theorem no_non_nbr_deg_one {n k : ℕ} (hk : 2 ≤ k) (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (k - 1))
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable (k - 2))
    {u x y : Fin n} (hux : G.Adj u x) (huy : G.Adj u y) (hyx : y ≠ x) (hnxy : ¬ G.Adj x y)
    (huniq_non : ∀ z : Fin n, G.Adj u z → z ≠ y → z ≠ x → G.Adj y z) : False :=
  no_nbr_dominates_common_nbrs hk G hnot hdbl hux huy.ne.symm hyx
    (fun z huz hxz => huniq_non z huz (fun h => hnxy (h ▸ hxz)) hxz.ne.symm)

/-- **Theorem 3 (`no_non_nbr_C3`)**:
In ANY `k`-chromatic double-critical graph (`k ≥ 2`), `H̄` cannot contain a `C_3` component
`{a, b, c} ⊆ N(u)` (pairwise non-adjacent in `H`, where `b` is adjacent to every other vertex in `N(u)`). -/
theorem no_non_nbr_C3 {n k : ℕ} (hk : 2 ≤ k) (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (k - 1))
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable (k - 2))
    {u a b c : Fin n} (hua : G.Adj u a) (hub : G.Adj u b)
    (hba : b ≠ a) (hnab : ¬ G.Adj a b) (hnac : ¬ G.Adj a c)
    (hb_all : ∀ z : Fin n, G.Adj u z → z ≠ a → z ≠ b → z ≠ c → G.Adj b z) : False :=
  no_nbr_dominates_common_nbrs hk G hnot hdbl hua hub.ne.symm hba
    (fun z huz haz => hb_all z huz haz.ne.symm (fun h => hnab (h ▸ haz)) (fun h => hnac (h ▸ haz)))


/-! ## Part 2 — `ℕ`-valued colourings, common colours and length-`3` colour paths -/

/-- An `ℕ`-valued proper colouring with values `< m` gives `G.Colorable m`. -/
lemma colorable_of_nat {n m : ℕ} (G : SimpleGraph (Fin n)) (d : Fin n → ℕ)
    (hd : ∀ z, d z < m) (hv : ∀ z w, G.Adj z w → d z ≠ d w) : G.Colorable m :=
  ⟨Coloring.mk (fun z => ⟨d z, hd z⟩) (fun {z w} h heq => hv z w h (Fin.mk.inj heq))⟩

/-- Any `(k - 2)`-colouring of `G - a - b`, as an `ℕ`-valued function. -/
lemma nat_coloring_of_edge {n k : ℕ} (G : SimpleGraph (Fin n))
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable (k - 2))
    {a b : Fin n} (hab : G.Adj a b) :
    ∃ col : Fin n → ℕ, (∀ z, z ≠ a → z ≠ b → col z < k - 2) ∧
      (∀ z w, z ≠ a → z ≠ b → w ≠ a → w ≠ b → G.Adj z w → col z ≠ col w) := by
  obtain ⟨c⟩ := hdbl hab
  have hmem : ∀ z, z ≠ a → z ≠ b → z ∈ ({a, b} : Set (Fin n))ᶜ := fun z h1 h2 => by
    simp [h1, h2]
  refine ⟨fun z => if h : z ∈ ({a, b} : Set (Fin n))ᶜ then (c ⟨z, h⟩).val else 0, ?_, ?_⟩
  · intro z h1 h2
    simp only [dif_pos (hmem z h1 h2)]
    exact (c _).isLt
  · intro z w hza hzb hwa hwb hzw
    simp only [dif_pos (hmem z hza hzb), dif_pos (hmem w hwa hwb)]
    intro hval
    exact c.valid (show (G.induce ({a, b} : Set (Fin n))ᶜ).Adj ⟨z, hmem z hza hzb⟩
      ⟨w, hmem w hwa hwb⟩ from hzw) (Fin.ext hval)

/-- **KPT common colour (`ℕ` form)**: every colour `i < k - 2` of a colouring of `G - x - y`
appears on a common neighbour of `x` and `y`. -/
lemma common_color_nat {n k : ℕ} (hk : 2 ≤ k) (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (k - 1)) {x y : Fin n} (hxy : G.Adj x y) (col : Fin n → ℕ)
    (h1 : ∀ z, z ≠ x → z ≠ y → col z < k - 2)
    (h2 : ∀ z w, z ≠ x → z ≠ y → w ≠ x → w ≠ y → G.Adj z w → col z ≠ col w)
    (i : ℕ) (hi : i < k - 2) : ∃ z, G.Adj x z ∧ G.Adj y z ∧ col z = i := by
  by_contra hno
  push Not at hno
  apply hnot
  have hxy' : x ≠ y := hxy.ne
  obtain ⟨d, hdx, hdy, hdo⟩ : ∃ d : Fin n → ℕ, d x = i ∧ d y = k - 2 ∧
      ∀ z, z ≠ x → z ≠ y → d z = if col z = i ∧ G.Adj x z then k - 2 else col z :=
    ⟨fun z => if z = x then i else if z = y then k - 2
      else if col z = i ∧ G.Adj x z then k - 2 else col z,
     by simp, by simp [hxy'.symm], fun z hzx hzy => by simp [hzx, hzy]⟩
  refine colorable_of_nat G d (fun z => ?_) (fun z w hzw => ?_)
  · by_cases hzx : z = x
    · rw [hzx, hdx]; omega
    · by_cases hzy : z = y
      · rw [hzy, hdy]; omega
      · rw [hdo z hzx hzy]; split_ifs
        · omega
        · have := h1 z hzx hzy; omega
  · have keyx : ∀ z, G.Adj x z → z ≠ x → z ≠ y → d z ≠ d x := by
      intro z hxz hzx hzy
      rw [hdx, hdo z hzx hzy]
      split_ifs with hc
      · omega
      · intro he; exact hc ⟨he, hxz⟩
    have keyy : ∀ z, G.Adj y z → z ≠ x → z ≠ y → d z ≠ d y := by
      intro z hyz hzx hzy
      rw [hdy, hdo z hzx hzy]
      split_ifs with hc
      · intro _; exact hno z hc.2 hyz hc.1
      · have := h1 z hzx hzy; omega
    by_cases hzx : z = x
    · subst hzx
      by_cases hwy : w = y
      · subst hwy; rw [hdx, hdy]; omega
      · exact fun h => keyx w hzw hzw.ne' hwy h.symm
    · by_cases hzy : z = y
      · subst hzy
        by_cases hwx : w = x
        · subst hwx; rw [hdx, hdy]; omega
        · exact fun h => keyy w hzw hwx hzw.ne' h.symm
      · by_cases hwx : w = x
        · subst hwx; exact keyx z hzw.symm hzx hzy
        · by_cases hwy : w = y
          · subst hwy; exact keyy z hzw.symm hzx hzy
          · rw [hdo z hzx hzy, hdo w hwx hwy]
            have hcz := h1 z hzx hzy
            have hcw := h1 w hwx hwy
            have hne := h2 z w hzx hzy hwx hwy hzw
            split_ifs with ha hb hb
            · exact fun _ => hne (ha.1.trans hb.1.symm)
            · omega
            · omega
            · exact hne

/-- **KPT colour path (`ℕ` form, Rolek–Song Prop. 2.1(b), length `3`)**: for any colours
`i ≠ j < k - 2` there is a path `x - s - w - y` with `col s = j`, `col w = i`. -/
lemma path_color_nat {n k : ℕ} (hk : 2 ≤ k) (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (k - 1)) {x y : Fin n} (hxy : G.Adj x y) (col : Fin n → ℕ)
    (h1 : ∀ z, z ≠ x → z ≠ y → col z < k - 2)
    (h2 : ∀ z w, z ≠ x → z ≠ y → w ≠ x → w ≠ y → G.Adj z w → col z ≠ col w)
    (i j : ℕ) (hi : i < k - 2) (hj : j < k - 2) (hij : i ≠ j) :
    ∃ s w, G.Adj x s ∧ G.Adj y w ∧ G.Adj s w ∧ s ≠ y ∧ w ≠ x ∧ col s = j ∧ col w = i := by
  by_contra hno
  push Not at hno
  apply hnot
  have hxy' : x ≠ y := hxy.ne
  obtain ⟨d, hdx, hdy, hdo⟩ : ∃ d : Fin n → ℕ, d x = j ∧ d y = i ∧
      ∀ z, z ≠ x → z ≠ y → d z =
        if (col z = j ∧ G.Adj x z) ∨ (col z = i ∧ G.Adj y z) then k - 2 else col z :=
    ⟨fun z => if z = x then j else if z = y then i
      else if (col z = j ∧ G.Adj x z) ∨ (col z = i ∧ G.Adj y z) then k - 2 else col z,
     by simp, by simp [hxy'.symm], fun z hzx hzy => by simp [hzx, hzy]⟩
  refine colorable_of_nat G d (fun z => ?_) (fun z w hzw => ?_)
  · by_cases hzx : z = x
    · rw [hzx, hdx]; omega
    · by_cases hzy : z = y
      · rw [hzy, hdy]; omega
      · rw [hdo z hzx hzy]; split_ifs
        · omega
        · have := h1 z hzx hzy; omega
  · -- `z` an ordinary vertex adjacent to `x` (resp. `y`)
    have keyx : ∀ z, G.Adj x z → z ≠ x → z ≠ y → d z ≠ d x := by
      intro z hxz hzx hzy
      rw [hdx, hdo z hzx hzy]
      split_ifs with hc
      · omega
      · intro he; exact hc (Or.inl ⟨he, hxz⟩)
    have keyy : ∀ z, G.Adj y z → z ≠ x → z ≠ y → d z ≠ d y := by
      intro z hyz hzx hzy
      rw [hdy, hdo z hzx hzy]
      split_ifs with hc
      · omega
      · intro he; exact hc (Or.inr ⟨he, hyz⟩)
    by_cases hzx : z = x
    · subst hzx
      by_cases hwy : w = y
      · subst hwy; rw [hdx, hdy]; exact fun h => hij h.symm
      · exact fun h => keyx w hzw hzw.ne' hwy h.symm
    · by_cases hzy : z = y
      · subst hzy
        by_cases hwx : w = x
        · subst hwx; rw [hdx, hdy]; exact hij
        · exact fun h => keyy w hzw hwx hzw.ne' h.symm
      · by_cases hwx : w = x
        · subst hwx; exact keyx z hzw.symm hzx hzy
        · by_cases hwy : w = y
          · subst hwy; exact keyy z hzw.symm hzx hzy
          · rw [hdo z hzx hzy, hdo w hwx hwy]
            have hcz := h1 z hzx hzy
            have hcw := h1 w hwx hwy
            have hne := h2 z w hzx hzy hwx hwy hzw
            split_ifs with ha hb hb
            · intro _
              rcases ha with ⟨hzj, hxz⟩ | ⟨hzi, hyz⟩ <;> rcases hb with ⟨hwj, hxw⟩ | ⟨hwi, hyw⟩
              · exact hne (hzj.trans hwj.symm)
              · exact hno z w hxz hyw hzw hzy hwx hzj hwi
              · exact hno w z hxw hyz hzw.symm hwy hzx hwj hzi
              · exact hne (hzi.trans hwi.symm)
            · omega
            · omega
            · exact hne

/-- **Rolek–Song Lemma 2.4(a) (`ℕ` form)**: if every common neighbour of `x, y` of colour `i` is
anticomplete to the colour-`j` part of `N(x) - y`, then `y` has a colour-`i` neighbour outside
`N[x]`. -/
lemma cover_of_anticomplete {n k : ℕ} (hk : 2 ≤ k) (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (k - 1)) {x y : Fin n} (hxy : G.Adj x y) (col : Fin n → ℕ)
    (h1 : ∀ z, z ≠ x → z ≠ y → col z < k - 2)
    (h2 : ∀ z w, z ≠ x → z ≠ y → w ≠ x → w ≠ y → G.Adj z w → col z ≠ col w)
    (i j : ℕ) (hi : i < k - 2) (hj : j < k - 2) (hij : i ≠ j)
    (hanti : ∀ z, G.Adj x z → G.Adj y z → col z = i →
      ∀ s, G.Adj x s → s ≠ y → col s = j → ¬ G.Adj z s) :
    ∃ w, G.Adj y w ∧ ¬ G.Adj x w ∧ w ≠ x ∧ col w = i := by
  obtain ⟨s, w, hxs, hyw, hsw, hsy, hwx, hcs, hcw⟩ :=
    path_color_nat hk G hnot hxy col h1 h2 i j hi hj hij
  exact ⟨w, hyw, fun hxw => hanti w hxw hyw hcw s hxs hsy hcs hsw.symm, hwx, hcw⟩

/-! ## Part 3 — Finset helpers -/

lemma three_le_card {α : Type*} [DecidableEq α] {s : Finset α} {a b c : α}
    (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    3 ≤ s.card := by
  have hsub : ({a, b, c} : Finset α) ⊆ s := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl <;> assumption
  calc 3 = ({a, b, c} : Finset α).card := (Finset.card_eq_three.mpr ⟨a, b, c, hab, hac, hbc, rfl⟩).symm
    _ ≤ s.card := Finset.card_le_card hsub

/-- A fibre of a proper colouring inside a set with no independent triple has size `≤ 2`. -/
lemma fiber_le_two {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (f : Fin n → ℕ)
    (hprop : ∀ p ∈ S, ∀ q ∈ S, G.Adj p q → f p ≠ f q)
    (htri : ∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, p ≠ q → p ≠ r → q ≠ r →
      ¬ G.Adj p q → ¬ G.Adj p r → ¬ G.Adj q r → False)
    (c : ℕ) : (S.filter (fun z => f z = c)).card ≤ 2 := by
  by_contra h3
  obtain ⟨T, hTS, hT⟩ := Finset.exists_subset_card_eq (show 3 ≤ (S.filter (fun z => f z = c)).card by omega)
  obtain ⟨p, q, r, hpq, hpr, hqr, rfl⟩ := Finset.card_eq_three.mp hT
  have hp := Finset.mem_filter.mp (hTS (show p ∈ ({p, q, r} : Finset (Fin n)) by simp))
  have hq := Finset.mem_filter.mp (hTS (show q ∈ ({p, q, r} : Finset (Fin n)) by simp))
  have hr := Finset.mem_filter.mp (hTS (show r ∈ ({p, q, r} : Finset (Fin n)) by simp))
  exact htri p hp.1 q hq.1 r hr.1 hpq hpr hqr
    (fun h => hprop p hp.1 q hq.1 h (hp.2.trans hq.2.symm))
    (fun h => hprop p hp.1 r hr.1 h (hp.2.trans hr.2.symm))
    (fun h => hprop q hq.1 r hr.1 h (hq.2.trans hr.2.symm))

/-! ## Part 4 — Main theorem: neighbours of a degree-`(k + 1)` vertex have degree `≥ k + 3` -/

/-- **Main Theorem (`dc_deg_kp1_nbr_deg_ge_kp3`, Rolek–Song 2017 Thm 1.4 / Cor 1.5, all `k ≥ 4`)**:
in a `k`-chromatic double-critical graph without isolated vertices, if `deg(x) = k + 1` and `x`
is not an apex, then **every neighbour `y` of `x` has `deg(y) ≥ k + 3`**. In particular no vertex of
degree `k + 1` is adjacent to a vertex of degree `k + 1` or `k + 2` (no claw-freeness needed). -/
theorem dc_deg_kp1_nbr_deg_ge_kp3 {n k : ℕ} (hk : 4 ≤ k) (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (k - 1))
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable (k - 2))
    (hno_iso : ∀ v : Fin n, ∃ w : Fin n, G.Adj v w)
    {x y : Fin n} (hxy : G.Adj x y)
    (hdx : (Finset.univ.filter (fun z : Fin n => G.Adj x z)).card = k + 1)
    (hnon_apex : ∃ b : Fin n, b ≠ x ∧ ¬ G.Adj x b) :
    k + 3 ≤ (Finset.univ.filter (fun z : Fin n => G.Adj y z)).card := by
  ------------------------------------------------------------------ non-neighbour sets
  obtain ⟨non, hnon⟩ : ∃ non : Fin n → Finset (Fin n),
      ∀ z s, s ∈ non z ↔ G.Adj x s ∧ s ≠ z ∧ ¬ G.Adj z s :=
    ⟨fun z => Finset.univ.filter (fun s : Fin n => G.Adj x s ∧ s ≠ z ∧ ¬ G.Adj z s),
     fun z s => by simp⟩
  have hnon_eq : ∀ z, non z = Finset.univ.filter (fun s : Fin n => G.Adj x s ∧ s ≠ z ∧ ¬ G.Adj z s) :=
    fun z => Finset.ext fun s => by rw [hnon]; simp
  have hle2 : ∀ z, G.Adj x z → (non z).card ≤ 2 := fun z hxz => by
    rw [hnon_eq]; exact non_nbr_deg_le_two (by omega) G hnot hdbl hdx hxz
  have hne1 : ∀ z, G.Adj x z → (non z).card ≠ 1 := fun z hxz h1 => by
    obtain ⟨s, hs⟩ := Finset.card_eq_one.mp h1
    have hsm : s ∈ non z := by rw [hs]; simp
    obtain ⟨hxs, hsz, hnzs⟩ := (hnon z s).mp hsm
    refine no_non_nbr_deg_one (by omega) G hnot hdbl hxs hxz hsz.symm (fun h => hnzs h.symm) ?_
    intro w hxw hwz hws
    by_contra hzw
    have : w ∈ non z := (hnon z w).mpr ⟨hxw, hwz, hzw⟩
    rw [hs] at this
    exact hws (Finset.mem_singleton.mp this)
  have hcard2 : ∀ z, G.Adj x z → (non z).Nonempty → (non z).card = 2 := fun z hxz hne => by
    have := hle2 z hxz; have := hne1 z hxz; have := hne.card_pos; omega
  -- No independent triple inside `N(x)`.
  have htriple : ∀ p q r, G.Adj x p → G.Adj x q → G.Adj x r → p ≠ q → p ≠ r → q ≠ r →
      ¬ G.Adj p q → ¬ G.Adj p r → ¬ G.Adj q r → False := by
    intro p q r hp hq hr hpq hpr hqr npq npr nqr
    refine no_non_nbr_C3 (by omega) G hnot hdbl (u := x) (a := q) (b := r) (c := p) hq hr
      hqr.symm nqr (fun h => npq h.symm) ?_
    intro z hxz hzq hzr hzp
    by_contra hrz
    have h3 := three_le_card ((hnon r p).mpr ⟨hp, hpr, fun h => npr h.symm⟩)
      ((hnon r q).mpr ⟨hq, hqr, fun h => nqr h.symm⟩) ((hnon r z).mpr ⟨hxz, hzr, hrz⟩)
      hpq (fun h => hzp h.symm) (fun h => hzq h.symm)
    have := hle2 r hr; omega
  ------------------------------------------------------------------ an edge outside `N[x]`
  obtain ⟨b0, hb0x, hnb0⟩ := hnon_apex
  have hedge : ∃ b2, G.Adj b0 b2 ∧ b2 ≠ x ∧ ¬ G.Adj x b2 := by
    by_contra hno
    push Not at hno
    obtain ⟨w, hb0w⟩ := hno_iso b0
    obtain ⟨col0, hc1, hc2⟩ := nat_coloring_of_edge G hdbl hb0w
    have hxw : x ≠ w := fun h => hnb0 (by rw [h]; exact hb0w.symm)
    obtain ⟨z, hb0z, hwz, hcz⟩ := common_color_nat (by omega) G hnot hb0w col0 hc1 hc2 (col0 x)
      (hc1 x hb0x.symm hxw)
    have hzx : z ≠ x := fun h => hnb0 (by rw [← h]; exact hb0z.symm)
    exact hc2 x z hb0x.symm hxw hb0z.ne' hwz.ne' (hno z hb0z hzx) hcz.symm
  obtain ⟨b2, hb0b2, hb2x, hnb2⟩ := hedge
  ------------------------------------------------------------------ `≥ 8` non-isolated vertices
  set Nx := Finset.univ.filter (fun z : Fin n => G.Adj x z) with hNx
  have hmemNx : ∀ z, z ∈ Nx ↔ G.Adj x z := fun z => by simp [hNx]
  set NI := Nx.filter (fun z => (non z).Nonempty) with hNI
  have hNI8 : 8 ≤ NI.card := by
    obtain ⟨col', hc1', hc2'⟩ := nat_coloring_of_edge G hdbl hb0b2
    have hdom : ∀ z, G.Adj x z → z ≠ b0 ∧ z ≠ b2 := fun z h =>
      ⟨fun e => hnb0 (by rw [← e]; exact h), fun e => hnb2 (by rw [← e]; exact h)⟩
    have hne_x : ∀ z, G.Adj x z → col' z ≠ col' x := fun z h =>
      (hc2' x z hb0x.symm hb2x.symm (hdom z h).1 (hdom z h).2 h).symm
    set Pd := Nx.filter (fun z => ∃ z' ∈ Nx, z' ≠ z ∧ col' z' = col' z) with hPd
    set Qd := Nx.filter (fun z => ¬ ∃ z' ∈ Nx, z' ≠ z ∧ col' z' = col' z) with hQd
    have hPQ : Pd.card + Qd.card = k + 1 := by
      rw [hPd, hQd, Finset.card_filter_add_card_filter_not]; exact hdx
    have himg_le : (Nx.image col').card ≤ k - 3 := by
      have hsub : Nx.image col' ⊆ (Finset.range (k - 2)).erase (col' x) := by
        intro c hc
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hc
        have hxz := (hmemNx z).mp hz
        exact Finset.mem_erase.mpr ⟨hne_x z hxz,
          Finset.mem_range.mpr (hc1' z (hdom z hxz).1 (hdom z hxz).2)⟩
      have := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_range.mpr (hc1' x hb0x.symm hb2x.symm)),
        Finset.card_range] at this
      omega
    have himg_split : Nx.image col' = Pd.image col' ∪ Qd.image col' := by
      rw [← Finset.image_union, hPd, hQd, Finset.filter_union_filter_not_eq]
    have hdisj : Disjoint (Pd.image col') (Qd.image col') := by
      rw [Finset.disjoint_left]
      intro c hcP hcQ
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hcP
      obtain ⟨q, hq, hqp⟩ := Finset.mem_image.mp hcQ
      have hp' := Finset.mem_filter.mp hp
      have hq' := Finset.mem_filter.mp hq
      have hpq : p ≠ q := by
        intro h; subst h; exact hq'.2 hp'.2
      exact hq'.2 ⟨p, hp'.1, hpq, hqp.symm⟩
    have hQinj : (Qd.image col').card = Qd.card := by
      refine Finset.card_image_of_injOn (fun q1 hq1 q2 hq2 he => ?_)
      by_contra hne
      exact (Finset.mem_filter.mp (Finset.mem_coe.mp hq1)).2
        ⟨q2, (Finset.mem_filter.mp (Finset.mem_coe.mp hq2)).1, fun h => hne h.symm, he.symm⟩
    have hPfib : Pd.card ≤ 2 * (Pd.image col').card := by
      refine Finset.card_le_mul_card_image Pd 2 (fun c _ => ?_)
      refine fiber_le_two G Pd col' (fun p hp q hq hpq => ?_) (fun p hp q hq r hr => ?_) c
      · have hxp := (hmemNx p).mp (Finset.mem_filter.mp hp).1
        have hxq := (hmemNx q).mp (Finset.mem_filter.mp hq).1
        exact hc2' p q (hdom p hxp).1 (hdom p hxp).2 (hdom q hxq).1 (hdom q hxq).2 hpq
      · exact htriple p q r ((hmemNx p).mp (Finset.mem_filter.mp hp).1)
          ((hmemNx q).mp (Finset.mem_filter.mp hq).1) ((hmemNx r).mp (Finset.mem_filter.mp hr).1)
    have hcard_union : (Nx.image col').card = (Pd.image col').card + (Qd.image col').card := by
      rw [himg_split, Finset.card_union_of_disjoint hdisj]
    have hPd8 : 8 ≤ Pd.card := by omega
    have hPd_NI : Pd ⊆ NI := by
      intro z hz
      obtain ⟨hzN, z', hz'N, hz'z, hcol⟩ := Finset.mem_filter.mp hz
      have hxz := (hmemNx z).mp hzN
      have hxz' := (hmemNx z').mp hz'N
      refine Finset.mem_filter.mpr ⟨hzN, ⟨z', (hnon z z').mpr ⟨hxz', hz'z, fun h => ?_⟩⟩⟩
      exact hc2' z z' (hdom z hxz).1 (hdom z hxz).2 (hdom z' hxz').1 (hdom z' hxz').2 h hcol.symm
    exact hPd8.trans (Finset.card_le_card hPd_NI)
  ------------------------------------------------------------------ degree decomposition of `y`
  set cn := Finset.univ.filter (fun z : Fin n => G.Adj x z ∧ G.Adj y z) with hcn
  set R := Finset.univ.filter (fun w : Fin n => G.Adj y w ∧ ¬ G.Adj x w ∧ w ≠ x) with hR
  have hmemcn : ∀ z, z ∈ cn ↔ G.Adj x z ∧ G.Adj y z := fun z => by simp [hcn]
  have hmemR : ∀ w, w ∈ R ↔ G.Adj y w ∧ ¬ G.Adj x w ∧ w ≠ x := fun w => by simp [hR]
  have hdegy : 1 + cn.card + R.card ≤ (Finset.univ.filter (fun z : Fin n => G.Adj y z)).card := by
    have hdisj : Disjoint cn R := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      exact ((hmemR z).mp hz2).2.1 ((hmemcn z).mp hz1).1
    have hxnot : x ∉ cn ∪ R := by
      intro h
      rcases Finset.mem_union.mp h with h | h
      · exact G.loopless.irrefl x ((hmemcn x).mp h).1
      · exact ((hmemR x).mp h).2.2 rfl
    have hsub : insert x (cn ∪ R) ⊆ Finset.univ.filter (fun z : Fin n => G.Adj y z) := by
      intro z hz
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rcases Finset.mem_insert.mp hz with h | h
      · rw [h]; exact hxy.symm
      · rcases Finset.mem_union.mp h with h | h
        · exact ((hmemcn z).mp h).2
        · exact ((hmemR z).mp h).1
    have := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hxnot, Finset.card_union_of_disjoint hdisj] at this
    omega
  have hcn_non : cn.card + (non y).card = k := by
    have hpart : cn ∪ non y = Nx.erase y := by
      ext z
      rw [Finset.mem_union, hmemcn, hnon, Finset.mem_erase, hmemNx]
      constructor
      · rintro (⟨hxz, hyz⟩ | ⟨hxz, hzy, _⟩)
        · exact ⟨hyz.ne', hxz⟩
        · exact ⟨hzy, hxz⟩
      · rintro ⟨hzy, hxz⟩
        by_cases hyz : G.Adj y z
        · exact Or.inl ⟨hxz, hyz⟩
        · exact Or.inr ⟨hxz, hzy, hyz⟩
    have hdisj : Disjoint cn (non y) := by
      rw [Finset.disjoint_left]
      intro z h1 h2
      exact ((hnon y z).mp h2).2.2 ((hmemcn z).mp h1).2
    have h1 := congrArg Finset.card hpart
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem ((hmemNx y).mpr hxy)] at h1
    omega
  ------------------------------------------------------------------ the colouring of `G - x - y`
  obtain ⟨col, h1, h2⟩ := nat_coloring_of_edge G hdbl hxy
  have hF1 := common_color_nat (by omega) G hnot hxy col h1 h2
  have hcov := cover_of_anticomplete (by omega) G hnot hxy col h1 h2
  have hR_ge : ∀ Gd : Finset (Fin n), Set.InjOn col ↑Gd →
      (∀ z ∈ Gd, ∃ w ∈ R, col w = col z) → Gd.card ≤ R.card := by
    intro Gd hinj hcovd
    have hsub : Gd.image col ⊆ R.image col := by
      intro c hc
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hc
      obtain ⟨w, hw, hcw⟩ := hcovd z hz
      exact Finset.mem_image.mpr ⟨w, hw, hcw⟩
    calc Gd.card = (Gd.image col).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (R.image col).card := Finset.card_le_card hsub
      _ ≤ R.card := Finset.card_image_le
  have hne_xy : ∀ z, G.Adj x z → G.Adj y z → z ≠ x ∧ z ≠ y := fun z hxz hyz => ⟨hxz.ne', hyz.ne'⟩
  have hnon_y : (non y).card = 0 ∨ (non y).card = 2 := by
    have := hle2 y hxy; have := hne1 y hxy; omega
  rcases hnon_y with h0 | h2y
  · ---------------------------------------------------------------- Case 2: `y` local apex
    have hall_y : ∀ s, G.Adj x s → s ≠ y → G.Adj y s := by
      intro s hxs hsy
      by_contra hys
      have : s ∈ non y := (hnon y s).mpr ⟨hxs, hsy, hys⟩
      rw [Finset.card_eq_zero.mp h0] at this
      simp at this
    have hcn_card : cn.card = k := by omega
    set D := cn.filter (fun z => ∃ z', G.Adj x z' ∧ G.Adj y z' ∧ z' ≠ z ∧ col z' = col z) with hD
    set S := cn.filter (fun z => ¬ ∃ z', G.Adj x z' ∧ G.Adj y z' ∧ z' ≠ z ∧ col z' = col z) with hS
    have hmemD : ∀ z, z ∈ D ↔ (G.Adj x z ∧ G.Adj y z) ∧
        ∃ z', G.Adj x z' ∧ G.Adj y z' ∧ z' ≠ z ∧ col z' = col z := fun z => by
      rw [hD, Finset.mem_filter, hmemcn]
    have hmemS : ∀ z, z ∈ S ↔ (G.Adj x z ∧ G.Adj y z) ∧
        ¬ ∃ z', G.Adj x z' ∧ G.Adj y z' ∧ z' ≠ z ∧ col z' = col z := fun z => by
      rw [hS, Finset.mem_filter, hmemcn]
    have hDS : D.card + S.card = k := by
      rw [hD, hS, Finset.card_filter_add_card_filter_not]; exact hcn_card
    have himg : (cn.image col).card = k - 2 := by
      have heq : cn.image col = Finset.range (k - 2) := by
        ext c
        rw [Finset.mem_image, Finset.mem_range]
        constructor
        · rintro ⟨z, hz, rfl⟩
          obtain ⟨hxz, hyz⟩ := (hmemcn z).mp hz
          exact h1 z hxz.ne' hyz.ne'
        · intro hc
          obtain ⟨z, hxz, hyz, hcz⟩ := hF1 c hc
          exact ⟨z, (hmemcn z).mpr ⟨hxz, hyz⟩, hcz⟩
      rw [heq, Finset.card_range]
    have himg_split : cn.image col = D.image col ∪ S.image col := by
      rw [← Finset.image_union, hD, hS, Finset.filter_union_filter_not_eq]
    have hdisj : Disjoint (D.image col) (S.image col) := by
      rw [Finset.disjoint_left]
      intro c hcD hcS
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hcD
      obtain ⟨q, hq, hqp⟩ := Finset.mem_image.mp hcS
      have hp' := (hmemD p).mp hp
      have hq' := (hmemS q).mp hq
      have hpq : p ≠ q := by intro h; subst h; exact hq'.2 hp'.2
      exact hq'.2 ⟨p, hp'.1.1, hp'.1.2, hpq, hqp.symm⟩
    have hSinj : Set.InjOn col ↑S := by
      intro q1 hq1 q2 hq2 he
      by_contra hne
      have hq1' := (hmemS q1).mp (Finset.mem_coe.mp hq1)
      have hq2' := (hmemS q2).mp (Finset.mem_coe.mp hq2)
      exact hq1'.2 ⟨q2, hq2'.1.1, hq2'.1.2, fun h => hne h.symm, he.symm⟩
    have hSimg : (S.image col).card = S.card := Finset.card_image_of_injOn hSinj
    have hprop_cn : ∀ p ∈ cn, ∀ q ∈ cn, G.Adj p q → col p ≠ col q := by
      intro p hp q hq hpq
      obtain ⟨hxp, hyp⟩ := (hmemcn p).mp hp
      obtain ⟨hxq, hyq⟩ := (hmemcn q).mp hq
      exact h2 p q hxp.ne' hyp.ne' hxq.ne' hyq.ne' hpq
    have htri_cn : ∀ p ∈ cn, ∀ q ∈ cn, ∀ r ∈ cn, p ≠ q → p ≠ r → q ≠ r →
        ¬ G.Adj p q → ¬ G.Adj p r → ¬ G.Adj q r → False := fun p hp q hq r hr =>
      htriple p q r ((hmemcn p).mp hp).1 ((hmemcn q).mp hq).1 ((hmemcn r).mp hr).1
    have hDsub : D ⊆ cn := Finset.filter_subset _ _
    have hDfib_le : D.card ≤ 2 * (D.image col).card := by
      refine Finset.card_le_mul_card_image D 2 (fun c _ => ?_)
      exact fiber_le_two G D col (fun p hp q hq => hprop_cn p (hDsub hp) q (hDsub hq))
        (fun p hp q hq r hr => htri_cn p (hDsub hp) q (hDsub hq) r (hDsub hr)) c
    have hDfib_ge : 2 * (D.image col).card ≤ D.card := by
      rw [Finset.card_eq_sum_card_image col D]
      calc 2 * (D.image col).card = ∑ _c ∈ D.image col, 2 := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
        _ ≤ ∑ c ∈ D.image col, (D.filter (fun z => col z = c)).card := by
          refine Finset.sum_le_sum (fun c hc => ?_)
          obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hc
          obtain ⟨hzc, z', hxz', hyz', hz'z, hcz'⟩ := (hmemD z).mp hz
          have hz'D : z' ∈ D := (hmemD z').mpr ⟨⟨hxz', hyz'⟩, z, hzc.1, hzc.2, hz'z.symm, hcz'.symm⟩
          have hsub2 : ({z, z'} : Finset (Fin n)) ⊆ D.filter (fun w => col w = col z) := by
            intro t ht
            simp only [Finset.mem_insert, Finset.mem_singleton] at ht
            rcases ht with rfl | rfl
            · exact Finset.mem_filter.mpr ⟨hz, rfl⟩
            · exact Finset.mem_filter.mpr ⟨hz'D, hcz'⟩
          have := Finset.card_le_card hsub2
          rwa [Finset.card_pair hz'z.symm] at this
    have hcard_union : (cn.image col).card = (D.image col).card + (S.image col).card := by
      rw [himg_split, Finset.card_union_of_disjoint hdisj]
    have hD4 : D.card = 4 := by omega
    have hDimg2 : (D.image col).card = 2 := by omega
    -- non-isolated singletons
    set NS := S.filter (fun z => (non z).Nonempty) with hNS
    have hNS4 : 4 ≤ NS.card := by
      have hsub : NI ⊆ D ∪ NS := by
        intro z hz
        obtain ⟨hzN, hne⟩ := Finset.mem_filter.mp hz
        have hxz := (hmemNx z).mp hzN
        have hzy : z ≠ y := by
          intro h; rw [h, Finset.card_eq_zero.mp h0] at hne; exact Finset.not_nonempty_empty hne
        have hzcn : z ∈ cn := (hmemcn z).mpr ⟨hxz, hall_y z hxz hzy⟩
        by_cases hzD : z ∈ D
        · exact Finset.mem_union.mpr (Or.inl hzD)
        · refine Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨?_, hne⟩))
          rw [hS]; rw [hD] at hzD
          exact Finset.mem_filter.mpr ⟨hzcn, fun h => hzD (Finset.mem_filter.mpr ⟨hzcn, h⟩)⟩
      have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      omega
    set Good2 := S.filter (fun z => ∃ s ∈ S, s ≠ z ∧ ¬ G.Adj z s) with hGood2
    have hGood2_le : Good2.card ≤ R.card := by
      refine hR_ge Good2 (hSinj.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))) ?_
      intro z hz
      obtain ⟨hzS, s, hsS, hsz, hnzs⟩ := Finset.mem_filter.mp hz
      have hzS' := (hmemS z).mp hzS
      have hsS' := (hmemS s).mp hsS
      have hczs : col z ≠ col s := fun he => hzS'.2 ⟨s, hsS'.1.1, hsS'.1.2, hsz, he.symm⟩
      obtain ⟨w, hyw, hnxw, hwx, hcw⟩ := hcov (col z) (col s)
        (h1 z hzS'.1.1.ne' hzS'.1.2.ne') (h1 s hsS'.1.1.ne' hsS'.1.2.ne') hczs (by
          intro z' hxz' hyz' hcz' s' hxs' hs'y hcs'
          have hz'z : z' = z := by
            by_contra hne; exact hzS'.2 ⟨z', hxz', hyz', hne, hcz'⟩
          have hs's : s' = s := by
            by_contra hne
            exact hsS'.2 ⟨s', hxs', hall_y s' hxs' hs'y, hne, hcs'⟩
          rw [hz'z, hs's]; exact hnzs)
      exact ⟨w, (hmemR w).mpr ⟨hyw, hnxw, hwx⟩, hcw⟩
    -- at most two bad non-isolated singletons
    obtain ⟨d1, hd1⟩ : D.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨⟨hxd1, hyd1⟩, d1', hxd1', hyd1', hd1'd1, hcd1'⟩ := (hmemD d1).mp hd1
    have hd1'D : d1' ∈ D := (hmemD d1').mpr ⟨⟨hxd1', hyd1'⟩, d1, hxd1, hyd1, hd1'd1.symm, hcd1'.symm⟩
    have hnadj_d1 : ¬ G.Adj d1 d1' := fun h =>
      h2 d1 d1' hxd1.ne' hyd1.ne' hxd1'.ne' hyd1'.ne' h hcd1'.symm
    have hSD : ∀ z, z ∈ S → z ∉ D := fun z hzS hzD => ((hmemS z).mp hzS).2 ((hmemD z).mp hzD).2
    have hbad : NS.filter (fun z => z ∉ Good2) ⊆
        ((non d1).filter (fun z => z ∈ S)) ∪ ((non d1').filter (fun z => z ∈ S)) := by
      intro z hz
      obtain ⟨hzNS, hzG⟩ := Finset.mem_filter.mp hz
      obtain ⟨hzS, hne⟩ := Finset.mem_filter.mp hzNS
      have hzS' := (hmemS z).mp hzS
      have hxz := hzS'.1.1
      have hyz := hzS'.1.2
      have hc2 := hcard2 z hxz hne
      -- every non-neighbour of `z` lies in `D`
      have hnonD : ∀ s ∈ non z, s ∈ D := by
        intro s hs
        obtain ⟨hxs, hsz, hnzs⟩ := (hnon z s).mp hs
        have hsy : s ≠ y := fun h => hnzs (h ▸ hyz.symm)
        have hscn : s ∈ cn := (hmemcn s).mpr ⟨hxs, hall_y s hxs hsy⟩
        by_contra hsD
        have hsS : s ∈ S := by
          rw [hS]; rw [hD] at hsD
          exact Finset.mem_filter.mpr ⟨hscn, fun h => hsD (Finset.mem_filter.mpr ⟨hscn, h⟩)⟩
        exact hzG (Finset.mem_filter.mpr ⟨hzS, s, hsS, hsz, hnzs⟩)
      by_contra hnot_in
      have hzd1 : z ≠ d1 := fun h => hSD z hzS (by rw [h]; exact hd1)
      have hzd1' : z ≠ d1' := fun h => hSD z hzS (by rw [h]; exact hd1'D)
      have had1 : G.Adj d1 z := by
        by_contra h
        exact hnot_in (Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨(hnon d1 z).mpr ⟨hxz, hzd1, h⟩, hzS⟩)))
      have had1' : G.Adj d1' z := by
        by_contra h
        exact hnot_in (Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨(hnon d1' z).mpr ⟨hxz, hzd1', h⟩, hzS⟩)))
      obtain ⟨s1, s2, hs12, hnz⟩ := Finset.card_eq_two.mp hc2
      have hs1 : s1 ∈ non z := by rw [hnz]; simp
      have hs2 : s2 ∈ non z := by rw [hnz]; simp
      obtain ⟨hxs1, hs1z, hnzs1⟩ := (hnon z s1).mp hs1
      obtain ⟨hxs2, hs2z, hnzs2⟩ := (hnon z s2).mp hs2
      have hs1D := hnonD s1 hs1
      have hs2D := hnonD s2 hs2
      have hys1 := ((hmemD s1).mp hs1D).1.2
      have hys2 := ((hmemD s2).mp hs2D).1.2
      -- colours of `s1, s2` differ from `col d1`
      have hcol_ne : ∀ s ∈ non z, s ∈ D → col s ≠ col d1 := by
        intro s hs hsD he
        obtain ⟨hxs, hsz, hnzs⟩ := (hnon z s).mp hs
        have hys := ((hmemD s).mp hsD).1.2
        have hsd1 : s ≠ d1 := fun h => hnzs (h ▸ had1.symm)
        have hsd1' : s ≠ d1' := fun h => hnzs (h ▸ had1'.symm)
        exact htriple s d1 d1' hxs hxd1 hxd1' hsd1 hsd1' hd1'd1.symm
          (fun h => h2 s d1 hxs.ne' hys.ne' hxd1.ne' hyd1.ne' h he)
          (fun h => h2 s d1' hxs.ne' hys.ne' hxd1'.ne' hyd1'.ne' h (he.trans hcd1'.symm))
          hnadj_d1
      have hmem_er : ∀ s ∈ non z, col s ∈ (D.image col).erase (col d1) := fun s hs =>
        Finset.mem_erase.mpr ⟨hcol_ne s hs (hnonD s hs), Finset.mem_image.mpr ⟨s, hnonD s hs, rfl⟩⟩
      have hcard_er : ((D.image col).erase (col d1)).card = 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_image.mpr ⟨d1, hd1, rfl⟩), hDimg2]
      have hcs12 : col s1 = col s2 :=
        Finset.card_le_one.mp (le_of_eq hcard_er) _ (hmem_er s1 hs1) _ (hmem_er s2 hs2)
      exact htriple z s1 s2 hxz hxs1 hxs2 hs1z.symm hs2z.symm hs12 hnzs1 hnzs2
        (fun h => h2 s1 s2 hxs1.ne' hys1.ne' hxs2.ne' hys2.ne' h hcs12)
    have hle1 : ∀ d d', G.Adj x d → d' ∈ non d → d' ∉ S →
        ((non d).filter (fun z => z ∈ S)).card ≤ 1 := by
      intro d d' hxd hd' hd'S
      have hsub : (non d).filter (fun z => z ∈ S) ⊆ (non d).erase d' := by
        intro z hz
        obtain ⟨hz1, hz2⟩ := Finset.mem_filter.mp hz
        exact Finset.mem_erase.mpr ⟨fun h => hd'S (h ▸ hz2), hz1⟩
      have := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hd'] at this
      have := hle2 d hxd
      omega
    have hb1 := hle1 d1 d1' hxd1 ((hnon d1 d1').mpr ⟨hxd1', hd1'd1, hnadj_d1⟩)
      (fun h => hSD d1' h hd1'D)
    have hb2 := hle1 d1' d1 hxd1' ((hnon d1' d1).mpr ⟨hxd1, hd1'd1.symm, fun h => hnadj_d1 h.symm⟩)
      (fun h => hSD d1 h hd1)
    have hbad_le : (NS.filter (fun z => z ∉ Good2)).card ≤ 2 :=
      ((Finset.card_le_card hbad).trans (Finset.card_union_le _ _)).trans (by omega)
    have hgood_sub : NS.filter (fun z => z ∈ Good2) ⊆ Good2 := fun z hz => (Finset.mem_filter.mp hz).2
    have hsplitNS := Finset.card_filter_add_card_filter_not (s := NS) (fun z => z ∈ Good2)
    have := Finset.card_le_card hgood_sub
    omega
  · ---------------------------------------------------------------- Case 1: `y` has two non-neighbours
    have hcn_card : cn.card = k - 2 := by omega
    obtain ⟨a, b, hab_ne, hnon_ab⟩ := Finset.card_eq_two.mp h2y
    have ha := (hnon y a).mp (by rw [hnon_ab]; simp)
    have hb := (hnon y b).mp (by rw [hnon_ab]; simp)
    have hxa := ha.1
    have hxb := hb.1
    have hab : G.Adj a b := by
      by_contra h
      exact htriple y a b hxy hxa hxb ha.2.1.symm hb.2.1.symm hab_ne ha.2.2 hb.2.2 h
    have hsplit : ∀ s, G.Adj x s → s ≠ y → G.Adj y s ∨ s = a ∨ s = b := by
      intro s hxs hsy
      by_cases hys : G.Adj y s
      · exact Or.inl hys
      · have : s ∈ non y := (hnon y s).mpr ⟨hxs, hsy, hys⟩
        rw [hnon_ab] at this
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        exact Or.inr this
    have hca := h1 a hxa.ne' ha.2.1
    have hcb := h1 b hxb.ne' hb.2.1
    -- injectivity of `col` on `cn`
    have hinj : Set.InjOn col ↑cn := by
      have hrange : Finset.range (k - 2) ⊆ cn.image col := fun i hi => by
        obtain ⟨z, hxz, hyz, hcz⟩ := hF1 i (Finset.mem_range.mp hi)
        exact Finset.mem_image.mpr ⟨z, (hmemcn z).mpr ⟨hxz, hyz⟩, hcz⟩
      have hcard_img : (cn.image col).card = cn.card := by
        refine le_antisymm Finset.card_image_le ?_
        have := Finset.card_le_card hrange
        rw [Finset.card_range] at this
        omega
      exact Finset.card_image_iff.mp hcard_img
    have hinj' : ∀ z z', G.Adj x z → G.Adj y z → G.Adj x z' → G.Adj y z' → col z = col z' → z = z' :=
      fun z z' hxz hyz hxz' hyz' he =>
        hinj (Finset.mem_coe.mpr ((hmemcn z).mpr ⟨hxz, hyz⟩))
          (Finset.mem_coe.mpr ((hmemcn z').mpr ⟨hxz', hyz'⟩)) he
    obtain ⟨va, hxva, hyva, hcva⟩ := hF1 (col a) hca
    obtain ⟨vb, hxvb, hyvb, hcvb⟩ := hF1 (col b) hcb
    have hnava : ¬ G.Adj a va := fun h => h2 a va hxa.ne' ha.2.1 hxva.ne' hyva.ne' h hcva.symm
    have hnbvb : ¬ G.Adj b vb := fun h => h2 b vb hxb.ne' hb.2.1 hxvb.ne' hyvb.ne' h hcvb.symm
    have hcab : col a ≠ col b := h2 a b hxa.ne' ha.2.1 hxb.ne' hb.2.1 hab
    have hva_vb : va ≠ vb := fun h => hcab (by rw [← hcva, ← hcvb, h])
    have hva_a : va ≠ a := fun h => ha.2.2 (by rw [← h]; exact hyva)
    have hvb_b : vb ≠ b := fun h => hb.2.2 (by rw [← h]; exact hyvb)
    have hva_b : va ≠ b := fun h => hb.2.2 (by rw [← h]; exact hyva)
    have hvb_a : vb ≠ a := fun h => ha.2.2 (by rw [← h]; exact hyvb)
    have hya_ne : y ≠ va := hyva.ne
    have hyb_ne : y ≠ vb := hyvb.ne
    have hall_a : ∀ s, G.Adj x s → s ≠ a → s ≠ y → s ≠ va → G.Adj a s := by
      intro s hxs hsa hsy hsva
      by_contra has
      have h3 := three_le_card ((hnon a y).mpr ⟨hxy, ha.2.1.symm, fun h => ha.2.2 h.symm⟩)
        ((hnon a va).mpr ⟨hxva, hva_a, hnava⟩) ((hnon a s).mpr ⟨hxs, hsa, has⟩)
        hya_ne (fun h => hsy h.symm) (fun h => hsva h.symm)
      have := hle2 a hxa; omega
    have hall_b : ∀ s, G.Adj x s → s ≠ b → s ≠ y → s ≠ vb → G.Adj b s := by
      intro s hxs hsb hsy hsvb
      by_contra hbs
      have h3 := three_le_card ((hnon b y).mpr ⟨hxy, hb.2.1.symm, fun h => hb.2.2 h.symm⟩)
        ((hnon b vb).mpr ⟨hxvb, hvb_b, hnbvb⟩) ((hnon b s).mpr ⟨hxs, hsb, hbs⟩)
        hyb_ne (fun h => hsy h.symm) (fun h => hsvb h.symm)
      have := hle2 b hxb; omega
    -- `M` = non-isolated common neighbours; `|M| ≥ 5`
    set M := cn.filter (fun z => (non z).Nonempty) with hM
    have hmemM : ∀ z, z ∈ M ↔ (G.Adj x z ∧ G.Adj y z) ∧ (non z).Nonempty := fun z => by
      rw [hM, Finset.mem_filter, hmemcn]
    have hM5 : 5 ≤ M.card := by
      have hsub : NI ⊆ insert y (insert a (insert b M)) := by
        intro z hz
        obtain ⟨hzN, hne⟩ := Finset.mem_filter.mp hz
        have hxz := (hmemNx z).mp hzN
        by_cases hzy : z = y
        · exact Finset.mem_insert.mpr (Or.inl hzy)
        rcases hsplit z hxz hzy with hyz | rfl | rfl
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            ((hmemM z).mpr ⟨⟨hxz, hyz⟩, hne⟩)))
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      have h := Finset.card_le_card hsub
      have e1 := Finset.card_insert_le y (insert a (insert b M))
      have e2 := Finset.card_insert_le a (insert b M)
      have e3 := Finset.card_insert_le b M
      omega
    -- `Good` common neighbours: each yields a distinct colour of `N(y) \ N[x]`
    set Good := cn.filter (fun z => ∃ s, G.Adj x s ∧ G.Adj y s ∧ s ≠ z ∧ col s ≠ col a ∧
      col s ≠ col b ∧ ¬ G.Adj z s) with hGood
    have hmemGood : ∀ z, z ∈ Good ↔ (G.Adj x z ∧ G.Adj y z) ∧ ∃ s, G.Adj x s ∧ G.Adj y s ∧
        s ≠ z ∧ col s ≠ col a ∧ col s ≠ col b ∧ ¬ G.Adj z s := fun z => by
      rw [hGood, Finset.mem_filter, hmemcn]
    have hGood_le : Good.card ≤ R.card := by
      refine hR_ge Good (hinj.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))) ?_
      intro z hz
      obtain ⟨⟨hxz, hyz⟩, s, hxs, hys, hsz, hsa, hsb, hnzs⟩ := (hmemGood z).mp hz
      have hczs : col z ≠ col s := fun he => hsz (hinj' z s hxz hyz hxs hys he).symm
      obtain ⟨w, hyw, hnxw, hwx, hcw⟩ := hcov (col z) (col s) (h1 z hxz.ne' hyz.ne')
        (h1 s hxs.ne' hys.ne') hczs (by
          intro z' hxz' hyz' hcz' s' hxs' hs'y hcs'
          have hz'z : z' = z := hinj' z' z hxz' hyz' hxz hyz hcz'
          have hs's : s' = s := by
            rcases hsplit s' hxs' hs'y with hys' | rfl | rfl
            · exact hinj' s' s hxs' hys' hxs hys hcs'
            · exact absurd hcs'.symm hsa
            · exact absurd hcs'.symm hsb
          rw [hz'z, hs's]; exact hnzs)
      exact ⟨w, (hmemR w).mpr ⟨hyw, hnxw, hwx⟩, hcw⟩
    -- `T` = non-isolated common neighbours other than `va, vb`
    set T := M.filter (fun z => z ≠ va ∧ z ≠ vb) with hT
    have hmemT : ∀ z, z ∈ T ↔ ((G.Adj x z ∧ G.Adj y z) ∧ (non z).Nonempty) ∧ z ≠ va ∧ z ≠ vb :=
      fun z => by rw [hT, Finset.mem_filter, hmemM]
    have hT3 : M.card ≤ T.card + 2 := by
      have hsub : M ⊆ insert va (insert vb T) := by
        intro z hz
        by_cases h1' : z = va
        · exact Finset.mem_insert.mpr (Or.inl h1')
        by_cases h2' : z = vb
        · exact Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl h2'))
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          ((hmemT z).mpr ⟨(hmemM z).mp hz, h1', h2'⟩))
      have h := Finset.card_le_card hsub
      have e1 := Finset.card_insert_le va (insert vb T)
      have e2 := Finset.card_insert_le vb T
      omega
    have hz_ab : ∀ z, G.Adj x z → G.Adj y z → z ≠ va → z ≠ vb → G.Adj a z ∧ G.Adj b z :=
      fun z hxz hyz hzva hzvb =>
        ⟨hall_a z hxz (fun h => ha.2.2 (h ▸ hyz)) hyz.ne' hzva,
         hall_b z hxz (fun h => hb.2.2 (h ▸ hyz)) hyz.ne' hzvb⟩
    have hnon_cn : ∀ z, G.Adj y z → G.Adj a z → G.Adj b z → ∀ s ∈ non z, G.Adj y s := by
      intro z hyz haz hbz s hs
      obtain ⟨hxs, hsz, hnzs⟩ := (hnon z s).mp hs
      have hsy : s ≠ y := fun h => hnzs (h ▸ hyz.symm)
      rcases hsplit s hxs hsy with h | rfl | rfl
      · exact h
      · exact absurd haz.symm hnzs
      · exact absurd hbz.symm hnzs
    have hcol_ne_a : ∀ s, G.Adj x s → G.Adj y s → s ≠ va → col s ≠ col a := fun s hxs hys hsva he =>
      hsva (hinj' s va hxs hys hxva hyva (he.trans hcva.symm))
    have hcol_ne_b : ∀ s, G.Adj x s → G.Adj y s → s ≠ vb → col s ≠ col b := fun s hxs hys hsvb he =>
      hsvb (hinj' s vb hxs hys hxvb hyvb (he.trans hcvb.symm))
    have hGood4 : 4 ≤ Good.card := by
      by_cases hvab : G.Adj va vb
      · -- Case B: `va ∈ Good`, `vb ∈ Good`, at most one bad vertex in `T`
        have hab_va : G.Adj b va := hall_b va hxva hva_b hya_ne.symm hva_vb
        have hab_vb : G.Adj a vb := hall_a vb hxvb hvb_a hyb_ne.symm hva_vb.symm
        have hgood_v : ∀ v v' e, G.Adj x v → G.Adj y v → G.Adj x e → e ≠ v → ¬ G.Adj v e →
            G.Adj v v' → (∀ t, t ∈ non v → t ≠ e → t ≠ y ∧ t ≠ v' ∧ (t = a ∨ t = b → False)) →
            (∀ t, G.Adj x t → G.Adj y t → t ≠ v → t ≠ v' → col t ≠ col a ∧ col t ≠ col b) →
            v ∈ Good := by
          intro v v' e hxv hyv hxe hev hnve hvv' hprop hcolp
          have hc2 := hcard2 v hxv ⟨e, (hnon v e).mpr ⟨hxe, hev, hnve⟩⟩
          obtain ⟨t, ht, hte⟩ := Finset.exists_mem_ne (by omega : 1 < (non v).card) e
          obtain ⟨hxt, htv, hnvt⟩ := (hnon v t).mp ht
          obtain ⟨hty, htv', htab⟩ := hprop t ht hte
          have hyt : G.Adj y t := by
            rcases hsplit t hxt hty with h | h | h
            · exact h
            · exact absurd (Or.inl h) htab
            · exact absurd (Or.inr h) htab
          obtain ⟨hca', hcb'⟩ := hcolp t hxt hyt htv htv'
          exact (hmemGood v).mpr ⟨⟨hxv, hyv⟩, t, hxt, hyt, htv, hca', hcb', hnvt⟩
        have hva_good : va ∈ Good := by
          refine hgood_v va vb a hxva hyva hxa hva_a.symm (fun h => hnava h.symm) hvab ?_ ?_
          · intro t ht hta
            obtain ⟨hxt, htv, hnvt⟩ := (hnon va t).mp ht
            refine ⟨fun h => hnvt (h ▸ hyva.symm), fun h => hnvt (h ▸ hvab), ?_⟩
            rintro (h | h)
            · exact hta h
            · exact hnvt (h ▸ hab_va.symm)
          · intro t hxt hyt htva htvb
            exact ⟨hcol_ne_a t hxt hyt htva, hcol_ne_b t hxt hyt htvb⟩
        have hvb_good : vb ∈ Good := by
          refine hgood_v vb va b hxvb hyvb hxb hvb_b.symm (fun h => hnbvb h.symm) hvab.symm ?_ ?_
          · intro t ht htb
            obtain ⟨hxt, htv, hnvt⟩ := (hnon vb t).mp ht
            refine ⟨fun h => hnvt (h ▸ hyvb.symm), fun h => hnvt (h ▸ hvab.symm), ?_⟩
            rintro (h | h)
            · exact hnvt (h ▸ hab_vb.symm)
            · exact htb h
          · intro t hxt hyt htvb htva
            exact ⟨hcol_ne_a t hxt hyt htva, hcol_ne_b t hxt hyt htvb⟩
        have hbadT : T.filter (fun z => z ∉ Good) ⊆ (non va).erase a := by
          intro z hz
          obtain ⟨hzT, hzG⟩ := Finset.mem_filter.mp hz
          obtain ⟨⟨⟨hxz, hyz⟩, hne⟩, hzva, hzvb⟩ := (hmemT z).mp hzT
          obtain ⟨haz, hbz⟩ := hz_ab z hxz hyz hzva hzvb
          have hc2 := hcard2 z hxz hne
          have hall_nz : ∀ s ∈ non z, s = va ∨ s = vb := by
            intro s hs
            by_contra hno
            push Not at hno
            obtain ⟨hxs, hsz, hnzs⟩ := (hnon z s).mp hs
            have hys := hnon_cn z hyz haz hbz s hs
            exact hzG ((hmemGood z).mpr ⟨⟨hxz, hyz⟩, s, hxs, hys, hsz,
              hcol_ne_a s hxs hys hno.1, hcol_ne_b s hxs hys hno.2, hnzs⟩)
          have hva_nz : va ∈ non z := by
            by_contra hvn
            have hsub : non z ⊆ {vb} := by
              intro s hs
              rcases hall_nz s hs with h | h
              · exact absurd (h ▸ hs) hvn
              · exact Finset.mem_singleton.mpr h
            have := Finset.card_le_card hsub
            rw [Finset.card_singleton] at this
            omega
          obtain ⟨_, _, hnzva⟩ := (hnon z va).mp hva_nz
          exact Finset.mem_erase.mpr ⟨fun h => ha.2.2 (h ▸ hyz),
            (hnon va z).mpr ⟨hxz, hzva, fun h => hnzva h.symm⟩⟩
        have hbad_le : (T.filter (fun z => z ∉ Good)).card ≤ 1 := by
          have := Finset.card_le_card hbadT
          rw [Finset.card_erase_of_mem ((hnon va a).mpr ⟨hxa, hva_a.symm, fun h => hnava h.symm⟩)] at this
          have := hle2 va hxva
          omega
        have hsub : insert va (insert vb (T.filter (fun z => z ∈ Good))) ⊆ Good := by
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz
          · exact hva_good
          rcases Finset.mem_insert.mp hz with rfl | hz
          · exact hvb_good
          exact (Finset.mem_filter.mp hz).2
        have hvaT : va ∉ insert vb (T.filter (fun z => z ∈ Good)) := by
          intro h
          rcases Finset.mem_insert.mp h with h | h
          · exact hva_vb h
          · exact ((hmemT va).mp (Finset.mem_filter.mp h).1).2.1 rfl
        have hvbT : vb ∉ T.filter (fun z => z ∈ Good) := fun h =>
          ((hmemT vb).mp (Finset.mem_filter.mp h).1).2.2 rfl
        have hc := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hvaT, Finset.card_insert_of_notMem hvbT] at hc
        have hsplitT := Finset.card_filter_add_card_filter_not (s := T) (fun z => z ∈ Good)
        omega
      · -- Case A: `va ≁ vb`; then `T ⊆ Good` and `|T| ≥ 4`
        have hall_va : ∀ s, G.Adj x s → s ≠ va → s ≠ a → s ≠ vb → G.Adj va s := by
          intro s hxs hsva hsa hsvb
          by_contra hvs
          have h3 := three_le_card ((hnon va a).mpr ⟨hxa, hva_a.symm, fun h => hnava h.symm⟩)
            ((hnon va vb).mpr ⟨hxvb, hva_vb.symm, hvab⟩) ((hnon va s).mpr ⟨hxs, hsva, hvs⟩)
            hvb_a.symm (fun h => hsa h.symm) (fun h => hsvb h.symm)
          have := hle2 va hxva; omega
        have hall_vb : ∀ s, G.Adj x s → s ≠ vb → s ≠ b → s ≠ va → G.Adj vb s := by
          intro s hxs hsvb hsb hsva
          by_contra hvs
          have h3 := three_le_card ((hnon vb b).mpr ⟨hxb, hvb_b.symm, fun h => hnbvb h.symm⟩)
            ((hnon vb va).mpr ⟨hxva, hva_vb, fun h => hvab h.symm⟩) ((hnon vb s).mpr ⟨hxs, hsvb, hvs⟩)
            hva_b.symm (fun h => hsb h.symm) (fun h => hsva h.symm)
          have := hle2 vb hxvb; omega
        -- non-neighbours of a vertex of `T` lie in `T`
        have hnonT : ∀ z ∈ T, ∀ s ∈ non z, s ∈ T := by
          intro z hz s hs
          obtain ⟨⟨⟨hxz, hyz⟩, _⟩, hzva, hzvb⟩ := (hmemT z).mp hz
          obtain ⟨haz, hbz⟩ := hz_ab z hxz hyz hzva hzvb
          obtain ⟨hxs, hsz, hnzs⟩ := (hnon z s).mp hs
          have hys := hnon_cn z hyz haz hbz s hs
          have hsva : s ≠ va := fun h => hnzs (h ▸ (hall_va z hxz hzva
            (fun h' => ha.2.2 (h' ▸ hyz)) hzvb).symm)
          have hsvb : s ≠ vb := fun h => hnzs (h ▸ (hall_vb z hxz hzvb
            (fun h' => hb.2.2 (h' ▸ hyz)) hzva).symm)
          exact (hmemT s).mpr ⟨⟨⟨hxs, hys⟩, ⟨z, (hnon s z).mpr ⟨hxz, hsz.symm, fun h => hnzs h.symm⟩⟩⟩,
            hsva, hsvb⟩
        have hTGood : T ⊆ Good := by
          intro z hz
          obtain ⟨⟨⟨hxz, hyz⟩, hne⟩, hzva, hzvb⟩ := (hmemT z).mp hz
          obtain ⟨s, hs⟩ := hne
          obtain ⟨hxs, hsz, hnzs⟩ := (hnon z s).mp hs
          obtain ⟨⟨⟨_, hys⟩, _⟩, hsva, hsvb⟩ := (hmemT s).mp (hnonT z hz s hs)
          exact (hmemGood z).mpr ⟨⟨hxz, hyz⟩, s, hxs, hys, hsz, hcol_ne_a s hxs hys hsva,
            hcol_ne_b s hxs hys hsvb, hnzs⟩
        have hT4 : 4 ≤ T.card := by
          by_contra hlt
          have hT3' : T.card = 3 := by omega
          obtain ⟨p, q, r, hpq, hpr, hqr, hTeq⟩ := Finset.card_eq_three.mp hT3'
          have hpT : p ∈ T := by rw [hTeq]; simp
          have hqT : q ∈ T := by rw [hTeq]; simp
          have hrT : r ∈ T := by rw [hTeq]; simp
          have hfull : ∀ z ∈ T, non z = T.erase z := by
            intro z hz
            have hsub : non z ⊆ T.erase z := fun s hs =>
              Finset.mem_erase.mpr ⟨((hnon z s).mp hs).2.1, hnonT z hz s hs⟩
            obtain ⟨⟨⟨hxz, _⟩, hne⟩, _, _⟩ := (hmemT z).mp hz
            refine Finset.eq_of_subset_of_card_le hsub ?_
            rw [Finset.card_erase_of_mem hz, hT3', hcard2 z hxz hne]
          have hq_np : q ∈ non p := by rw [hfull p hpT]; exact Finset.mem_erase.mpr ⟨hpq.symm, hqT⟩
          have hr_np : r ∈ non p := by rw [hfull p hpT]; exact Finset.mem_erase.mpr ⟨hpr.symm, hrT⟩
          have hr_nq : r ∈ non q := by rw [hfull q hqT]; exact Finset.mem_erase.mpr ⟨hqr.symm, hrT⟩
          exact htriple p q r ((hmemT p).mp hpT).1.1.1 ((hmemT q).mp hqT).1.1.1 ((hmemT r).mp hrT).1.1.1
            hpq hpr hqr ((hnon p q).mp hq_np).2.2 ((hnon p r).mp hr_np).2.2 ((hnon q r).mp hr_nq).2.2
        exact hT4.trans (Finset.card_le_card hTGood)
    omega

/-! ## Part 5 — Corollaries -/

/-- **Corollary 1 (`dc_no_adj_deg_kp1_kp2`)**: no degree-`(k + 1)` non-apex vertex is adjacent to a
vertex of degree `k + 1` or `k + 2` (all `k ≥ 4`, all `n`). -/
theorem dc_no_adj_deg_kp1_kp2 {n k : ℕ} (hk : 4 ≤ k) (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (k - 1))
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable (k - 2))
    (hno_iso : ∀ v : Fin n, ∃ w : Fin n, G.Adj v w)
    {x y : Fin n} (hxy : G.Adj x y)
    (hdx : (Finset.univ.filter (fun z : Fin n => G.Adj x z)).card = k + 1)
    (hnon_apex : ∃ b : Fin n, b ≠ x ∧ ¬ G.Adj x b)
    (hdy : (Finset.univ.filter (fun z : Fin n => G.Adj y z)).card = k + 1 ∨
      (Finset.univ.filter (fun z : Fin n => G.Adj y z)).card = k + 2) : False := by
  have := dc_deg_kp1_nbr_deg_ge_kp3 hk G hnot hdbl hno_iso hxy hdx hnon_apex
  omega

/-- **Corollary 2 (`dc_k8_claw_free_is_10_regular`, Rolek–Song 2017 Claim 1)**: an `8`-chromatic
double-critical graph without isolated vertices, with no apex vertex and all degrees in `{9, 10}`
(exactly the output of `dc_k8_claw_free_no_apex_and_deg_9_10` for claw-free `K_8`-free graphs), is
**`10`-regular**. -/
theorem dc_k8_claw_free_is_10_regular {n : ℕ} (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable 7)
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable 6)
    (hno_iso : ∀ v : Fin n, ∃ w : Fin n, G.Adj v w)
    (hno_apex : ∀ u : Fin n, ∃ b : Fin n, b ≠ u ∧ ¬ G.Adj u b)
    (hdeg : ∀ u : Fin n, (Finset.univ.filter (fun v : Fin n => G.Adj u v)).card = 9 ∨
      (Finset.univ.filter (fun v : Fin n => G.Adj u v)).card = 10) :
    ∀ u : Fin n, (Finset.univ.filter (fun v : Fin n => G.Adj u v)).card = 10 := by
  intro u
  rcases hdeg u with h9 | h10
  · exfalso
    obtain ⟨y, huy⟩ := hno_iso u
    have h := dc_deg_kp1_nbr_deg_ge_kp3 (k := 8) (by omega) G hnot hdbl hno_iso huy h9 (hno_apex u)
    rcases hdeg y with h | h <;> omega
  · exact h10


/-! ## Part 6 — Local lemmas for `10`-regular claw-free `8`-chromatic double-critical graphs -/

lemma four_le_card {α : Type*} [DecidableEq α] {s : Finset α} {p1 p2 p3 p4 : α}
    (h1 : p1 ∈ s) (h2 : p2 ∈ s) (h3 : p3 ∈ s) (h4 : p4 ∈ s) (h12 : p1 ≠ p2) (h13 : p1 ≠ p3)
    (h14 : p1 ≠ p4) (h23 : p2 ≠ p3) (h24 : p2 ≠ p4) (h34 : p3 ≠ p4) : 4 ≤ s.card := by
  have hsub : ({p1, p2, p3, p4} : Finset α) ⊆ s := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> assumption
  have hcard : ({p1, p2, p3, p4} : Finset α).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [h12, h13, h14]),
      Finset.card_insert_of_notMem (by simp [h23, h24]), Finset.card_pair h34]
  rw [← hcard]; exact Finset.card_le_card hsub

/-- `N(u) = {z} ⊔ (N(u) ∩ N(z)) ⊔ (N(u) \ N[z])` for an edge `uz`. -/
lemma card_cn_add_non {n : ℕ} (G : SimpleGraph (Fin n)) {u z : Fin n} (huz : G.Adj u z) :
    (Finset.univ.filter (fun s : Fin n => G.Adj u s ∧ G.Adj z s)).card +
      (Finset.univ.filter (fun s : Fin n => G.Adj u s ∧ s ≠ z ∧ ¬ G.Adj z s)).card + 1 =
    (Finset.univ.filter (fun v : Fin n => G.Adj u v)).card := by
  have hdisj : Disjoint (Finset.univ.filter (fun s : Fin n => G.Adj u s ∧ G.Adj z s))
      (Finset.univ.filter (fun s : Fin n => G.Adj u s ∧ s ≠ z ∧ ¬ G.Adj z s)) := by
    rw [Finset.disjoint_left]
    intro s h1 h2
    exact (Finset.mem_filter.mp h2).2.2.2 (Finset.mem_filter.mp h1).2.2
  have hz : z ∉ Finset.univ.filter (fun s : Fin n => G.Adj u s ∧ G.Adj z s) ∪
      Finset.univ.filter (fun s : Fin n => G.Adj u s ∧ s ≠ z ∧ ¬ G.Adj z s) := by
    intro h
    rcases Finset.mem_union.mp h with h | h
    · exact G.loopless.irrefl z (Finset.mem_filter.mp h).2.2
    · exact (Finset.mem_filter.mp h).2.2.1 rfl
  have heq : insert z (Finset.univ.filter (fun s : Fin n => G.Adj u s ∧ G.Adj z s) ∪
      Finset.univ.filter (fun s : Fin n => G.Adj u s ∧ s ≠ z ∧ ¬ G.Adj z s)) =
      Finset.univ.filter (fun v : Fin n => G.Adj u v) := by
    ext s
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (h | ⟨h, _⟩ | ⟨h, _⟩)
      · rw [h]; exact huz
      · exact h
      · exact h
    · intro hus
      by_cases hsz : s = z
      · exact Or.inl hsz
      · by_cases hzs : G.Adj z s
        · exact Or.inr (Or.inl ⟨hus, hzs⟩)
        · exact Or.inr (Or.inr ⟨hus, hsz, hzs⟩)
  rw [← heq, Finset.card_insert_of_notMem hz, Finset.card_union_of_disjoint hdisj]

/-- `1 + |N(x) ∩ N(y)| + |N(y) \ N[x]| ≤ deg(y)`. -/
lemma card_R_le {n : ℕ} (G : SimpleGraph (Fin n)) {x y : Fin n} (hxy : G.Adj x y) :
    1 + (Finset.univ.filter (fun z : Fin n => G.Adj x z ∧ G.Adj y z)).card +
      (Finset.univ.filter (fun w : Fin n => G.Adj y w ∧ ¬ G.Adj x w ∧ w ≠ x)).card ≤
    (Finset.univ.filter (fun z : Fin n => G.Adj y z)).card := by
  have hdisj : Disjoint (Finset.univ.filter (fun z : Fin n => G.Adj x z ∧ G.Adj y z))
      (Finset.univ.filter (fun w : Fin n => G.Adj y w ∧ ¬ G.Adj x w ∧ w ≠ x)) := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    exact (Finset.mem_filter.mp hz2).2.2.1 (Finset.mem_filter.mp hz1).2.1
  have hxnot : x ∉ Finset.univ.filter (fun z : Fin n => G.Adj x z ∧ G.Adj y z) ∪
      Finset.univ.filter (fun w : Fin n => G.Adj y w ∧ ¬ G.Adj x w ∧ w ≠ x) := by
    intro h
    rcases Finset.mem_union.mp h with h | h
    · exact G.loopless.irrefl x (Finset.mem_filter.mp h).2.1
    · exact (Finset.mem_filter.mp h).2.2.2 rfl
  have hsub : insert x (Finset.univ.filter (fun z : Fin n => G.Adj x z ∧ G.Adj y z) ∪
      Finset.univ.filter (fun w : Fin n => G.Adj y w ∧ ¬ G.Adj x w ∧ w ≠ x)) ⊆
      Finset.univ.filter (fun z : Fin n => G.Adj y z) := by
    intro z hz
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases Finset.mem_insert.mp hz with h | h
    · rw [h]; exact hxy.symm
    · rcases Finset.mem_union.mp h with h | h
      · exact (Finset.mem_filter.mp h).2.2
      · exact (Finset.mem_filter.mp h).2.1
  have := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hxnot, Finset.card_union_of_disjoint hdisj] at this
  omega

/-- In a `10`-regular `8`-chromatic double-critical graph every vertex `z ∈ N(u)` has at most `3`
non-neighbours in `N(u)`. -/
lemma non_le_three {n : ℕ} (G : SimpleGraph (Fin n)) (hnot : ¬ G.Colorable 7)
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable 6)
    (hreg : ∀ u : Fin n, (Finset.univ.filter (fun v : Fin n => G.Adj u v)).card = 10)
    {u z : Fin n} (huz : G.Adj u z) :
    (Finset.univ.filter (fun s : Fin n => G.Adj u s ∧ s ≠ z ∧ ¬ G.Adj z s)).card ≤ 3 := by
  have h1 := card_cn_add_non G huz
  have h2 := common_nbrs_ge (k := 8) (by norm_num) G hnot hdbl huz
  rw [hreg u] at h1
  omega

/-- Claw-freeness: no independent triple inside a neighbourhood. -/
lemma no_indep_triple {n : ℕ} (G : SimpleGraph (Fin n))
    (hclaw : ∀ u a b c : Fin n, G.Adj u a → G.Adj u b → G.Adj u c →
      a ≠ b → b ≠ c → a ≠ c → G.Adj a b ∨ G.Adj b c ∨ G.Adj a c)
    {x p q r : Fin n} (hp : G.Adj x p) (hq : G.Adj x q) (hr : G.Adj x r)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (npq : ¬ G.Adj p q) (npr : ¬ G.Adj p r) (nqr : ¬ G.Adj q r) : False := by
  rcases hclaw x p q r hp hq hr hpq hqr hpr with h | h | h
  · exact npq h
  · exact nqr h
  · exact npr h

/-- **Key Lemma (partner colours are never good)**: let `xy` be an edge, `col` a `6`-colouring of
`G - x - y`, `u ∈ N(x) \ N[y]` and `v ∈ N(x) ∩ N(y)` of the same colour. Then for every other colour
`j`, `v` has a neighbour of colour `j` in `N(x) - y`.  (Otherwise Rolek–Song Lemma 2.4(a) gives
`w ∈ N(y) \ N[x]` of colour `col v`; claw-freeness makes `w` non-adjacent to the `≥ 2` common
neighbours of `x, y` seeing both `u` and `v`, so `w` has `4` non-neighbours in `N(y)`.) -/
lemma partner_colour_not_good {n : ℕ} (G : SimpleGraph (Fin n)) (hnot : ¬ G.Colorable 7)
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable 6)
    (hclaw : ∀ u a b c : Fin n, G.Adj u a → G.Adj u b → G.Adj u c →
      a ≠ b → b ≠ c → a ≠ c → G.Adj a b ∨ G.Adj b c ∨ G.Adj a c)
    (hreg : ∀ u : Fin n, (Finset.univ.filter (fun v : Fin n => G.Adj u v)).card = 10)
    {x y : Fin n} (hxy : G.Adj x y) (col : Fin n → ℕ)
    (h1 : ∀ z, z ≠ x → z ≠ y → col z < 6)
    (h2 : ∀ z w, z ≠ x → z ≠ y → w ≠ x → w ≠ y → G.Adj z w → col z ≠ col w)
    {u v : Fin n} (hxu : G.Adj x u) (hyu : ¬ G.Adj y u) (huy : u ≠ y)
    (hxv : G.Adj x v) (hyv : G.Adj y v) (hcol : col u = col v)
    (j : ℕ) (hj : j < 6) (hjv : j ≠ col v)
    (hanti : ∀ s, G.Adj x s → s ≠ y → col s = j → ¬ G.Adj v s) : False := by
  have hux : u ≠ x := hxu.ne'
  have hvx : v ≠ x := hxv.ne'
  have hvy : v ≠ y := hyv.ne'
  have huv : u ≠ v := fun h => hyu (by rw [h]; exact hyv)
  have hnuv : ¬ G.Adj u v := fun h => h2 u v hux huy hvx hvy h hcol
  have huniq : ∀ z, G.Adj x z → G.Adj y z → col z = col v → z = v := by
    intro z hxz hyz hcz
    by_contra hzv
    have huz : u ≠ z := fun h => hyu (by rw [h]; exact hyz)
    exact no_indep_triple G hclaw hxu hxv hxz huv huz (fun h => hzv h.symm) hnuv
      (fun h => h2 u z hux huy hxz.ne' hyz.ne' h (hcol.trans hcz.symm))
      (fun h => h2 v z hvx hvy hxz.ne' hyz.ne' h hcz.symm)
  obtain ⟨w, hyw, hnxw, hwx, hcw⟩ := cover_of_anticomplete (k := 8) (by norm_num) G hnot hxy col
    h1 h2 (col v) j (h1 v hvx hvy) hj (fun h => hjv h.symm) (by
      intro z hxz hyz hcz s hxs hsy hcs
      rw [huniq z hxz hyz hcz]
      exact hanti s hxs hsy hcs)
  have hwy : w ≠ y := hyw.ne'
  have hvw : v ≠ w := fun h => hnxw (by rw [← h]; exact hxv)
  have huw : u ≠ w := fun h => hnxw (by rw [← h]; exact hxu)
  have hnvw : ¬ G.Adj v w := fun h => h2 v w hvx hvy hwx hwy h hcw.symm
  have hnuw : ¬ G.Adj u w := fun h => h2 u w hux huy hwx hwy h (hcol.trans hcw.symm)
  have hclawt : ∀ t, G.Adj t v → G.Adj t u → ¬ G.Adj t w := by
    intro t htv htu htw
    rcases hclaw t v u w htv htu htw huv.symm huw hvw with h | h | h
    · exact hnuv h.symm
    · exact hnuw h
    · exact hnvw h
  set cn := Finset.univ.filter (fun s : Fin n => G.Adj x s ∧ G.Adj y s) with hcn
  have hcn6 : 6 ≤ cn.card := by
    have := common_nbrs_ge (k := 8) (by norm_num) G hnot hdbl hxy
    rw [← hcn] at this; omega
  set nonv := Finset.univ.filter (fun s : Fin n => G.Adj x s ∧ s ≠ v ∧ ¬ G.Adj v s) with hnonv
  set nonu := Finset.univ.filter (fun s : Fin n => G.Adj x s ∧ s ≠ u ∧ ¬ G.Adj u s) with hnonu
  have hnv3 : nonv.card ≤ 3 := non_le_three G hnot hdbl hreg hxv
  have hnu3 : nonu.card ≤ 3 := non_le_three G hnot hdbl hreg hxu
  have hu_nv : u ∈ nonv :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxu, huv, fun h => hnuv h.symm⟩
  have hy_nu : y ∈ nonu :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy, huy.symm, fun h => hyu h.symm⟩
  have hv_nu : v ∈ nonu.erase y :=
    Finset.mem_erase.mpr ⟨hvy, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxv, huv.symm, hnuv⟩⟩
  have hBad : cn.filter (fun t => ¬ (t ≠ v ∧ G.Adj v t ∧ G.Adj u t)) ⊆
      insert v (nonv.erase u ∪ (nonu.erase y).erase v) := by
    intro t ht
    obtain ⟨htcn, hbad⟩ := Finset.mem_filter.mp ht
    obtain ⟨_, hxt, hyt⟩ := Finset.mem_filter.mp htcn
    by_cases htv : t = v
    · exact Finset.mem_insert.mpr (Or.inl htv)
    refine Finset.mem_insert_of_mem (Finset.mem_union.mpr ?_)
    have htu : t ≠ u := fun h => hyu (by rw [← h]; exact hyt)
    by_cases hvt : G.Adj v t
    · have hut : ¬ G.Adj u t := fun h => hbad ⟨htv, hvt, h⟩
      refine Or.inr (Finset.mem_erase.mpr ⟨htv, Finset.mem_erase.mpr ⟨hyt.ne', ?_⟩⟩)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxt, htu, hut⟩
    · refine Or.inl (Finset.mem_erase.mpr ⟨htu, ?_⟩)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxt, htv, hvt⟩
  have hcardBad : (cn.filter (fun t => ¬ (t ≠ v ∧ G.Adj v t ∧ G.Adj u t))).card ≤ 4 := by
    have h := Finset.card_le_card hBad
    have e1 := Finset.card_insert_le v (nonv.erase u ∪ (nonu.erase y).erase v)
    have e2 := Finset.card_union_le (nonv.erase u) ((nonu.erase y).erase v)
    have e3 := Finset.card_erase_of_mem hu_nv
    have e4 := Finset.card_erase_of_mem hv_nu
    have e5 := Finset.card_erase_of_mem hy_nu
    omega
  have hsplit : (cn.filter (fun t => t ≠ v ∧ G.Adj v t ∧ G.Adj u t)).card +
      (cn.filter (fun t => ¬ (t ≠ v ∧ G.Adj v t ∧ G.Adj u t))).card = cn.card :=
    Finset.card_filter_add_card_filter_not _
  obtain ⟨t1, ht1, t2, ht2, ht12⟩ := Finset.one_lt_card.mp
    (show 1 < (cn.filter (fun t => t ≠ v ∧ G.Adj v t ∧ G.Adj u t)).card by omega)
  obtain ⟨ht1cn, ht1v, hvt1, hut1⟩ := Finset.mem_filter.mp ht1
  obtain ⟨ht2cn, ht2v, hvt2, hut2⟩ := Finset.mem_filter.mp ht2
  obtain ⟨_, hxt1, hyt1⟩ := Finset.mem_filter.mp ht1cn
  obtain ⟨_, hxt2, hyt2⟩ := Finset.mem_filter.mp ht2cn
  have hw3 := non_le_three G hnot hdbl hreg hyw
  have h4 := four_le_card
    (s := Finset.univ.filter (fun s : Fin n => G.Adj y s ∧ s ≠ w ∧ ¬ G.Adj w s))
    (p1 := x) (p2 := v) (p3 := t1) (p4 := t2)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy.symm, hwx.symm, fun h => hnxw h.symm⟩)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyv, hvw, fun h => hnvw h.symm⟩)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyt1, fun h => hnxw (by rw [← h]; exact hxt1),
      fun h => hclawt t1 hvt1.symm hut1.symm h.symm⟩)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyt2, fun h => hnxw (by rw [← h]; exact hxt2),
      fun h => hclawt t2 hvt2.symm hut2.symm h.symm⟩)
    hxv.ne hxt1.ne hxt2.ne (fun h => ht1v h.symm) (fun h => ht2v h.symm) ht12
  omega

/-- **Structure Lemma (degree-`3` vertices of `H = complement of G[N(x)]`)**: if `y ∈ N(x)` has
exactly `3` non-neighbours in `N(x)` and `col` is a `6`-colouring of `G - x - y`, then `col` is
injective on `W = N(x) ∩ N(y)`, the `3` "partner" vertices `B ⊆ W` (same colour as a vertex of
`A = N(x) \ N[y]`) are **complete** to the `3` remaining vertices `C = W \ B`. -/
lemma struct_deg3 {n : ℕ} (G : SimpleGraph (Fin n)) (hnot : ¬ G.Colorable 7)
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable 6)
    (hclaw : ∀ u a b c : Fin n, G.Adj u a → G.Adj u b → G.Adj u c →
      a ≠ b → b ≠ c → a ≠ c → G.Adj a b ∨ G.Adj b c ∨ G.Adj a c)
    (hreg : ∀ u : Fin n, (Finset.univ.filter (fun v : Fin n => G.Adj u v)).card = 10)
    {x y : Fin n} (hxy : G.Adj x y)
    (h3 : (Finset.univ.filter (fun s : Fin n => G.Adj x s ∧ s ≠ y ∧ ¬ G.Adj y s)).card = 3)
    (col : Fin n → ℕ) (h1 : ∀ z, z ≠ x → z ≠ y → col z < 6)
    (h2 : ∀ z w, z ≠ x → z ≠ y → w ≠ x → w ≠ y → G.Adj z w → col z ≠ col w) :
    (∀ z z', G.Adj x z → G.Adj y z → G.Adj x z' → G.Adj y z' → col z = col z' → z = z') ∧
    (∀ v c, G.Adj x v → G.Adj y v → G.Adj x c → G.Adj y c →
      (∃ a, G.Adj x a ∧ a ≠ y ∧ ¬ G.Adj y a ∧ col a = col v) →
      (¬ ∃ a, G.Adj x a ∧ a ≠ y ∧ ¬ G.Adj y a ∧ col a = col c) → G.Adj v c) ∧
    ((Finset.univ.filter (fun s : Fin n => G.Adj x s ∧ G.Adj y s)).filter
        (fun v => ∃ a, G.Adj x a ∧ a ≠ y ∧ ¬ G.Adj y a ∧ col a = col v)).card = 3 ∧
    ((Finset.univ.filter (fun s : Fin n => G.Adj x s ∧ G.Adj y s)).filter
        (fun v => ¬ ∃ a, G.Adj x a ∧ a ≠ y ∧ ¬ G.Adj y a ∧ col a = col v)).card = 3 := by
  set A := Finset.univ.filter (fun s : Fin n => G.Adj x s ∧ s ≠ y ∧ ¬ G.Adj y s) with hA
  set cn := Finset.univ.filter (fun s : Fin n => G.Adj x s ∧ G.Adj y s) with hcn
  have hmemA : ∀ s, s ∈ A ↔ G.Adj x s ∧ s ≠ y ∧ ¬ G.Adj y s := fun s => by simp [hA]
  have hmemcn : ∀ s, s ∈ cn ↔ G.Adj x s ∧ G.Adj y s := fun s => by simp [hcn]
  have hcn6 : cn.card = 6 := by
    have := card_cn_add_non G hxy
    rw [hreg x, ← hcn, ← hA, h3] at this
    omega
  have hF1 := common_color_nat (k := 8) (by norm_num) G hnot hxy col h1 h2
  have hinj : Set.InjOn col ↑cn := by
    have hrange : Finset.range 6 ⊆ cn.image col := fun i hi => by
      obtain ⟨z, hxz, hyz, hcz⟩ := hF1 i (Finset.mem_range.mp hi)
      exact Finset.mem_image.mpr ⟨z, (hmemcn z).mpr ⟨hxz, hyz⟩, hcz⟩
    have hcard_img : (cn.image col).card = cn.card := by
      refine le_antisymm Finset.card_image_le ?_
      have := Finset.card_le_card hrange
      rw [Finset.card_range] at this
      omega
    exact Finset.card_image_iff.mp hcard_img
  have hinj' : ∀ z z', G.Adj x z → G.Adj y z → G.Adj x z' → G.Adj y z' → col z = col z' →
      z = z' := fun z z' hxz hyz hxz' hyz' he =>
    hinj (Finset.mem_coe.mpr ((hmemcn z).mpr ⟨hxz, hyz⟩))
      (Finset.mem_coe.mpr ((hmemcn z').mpr ⟨hxz', hyz'⟩)) he
  have hBC : ∀ v c, G.Adj x v → G.Adj y v → G.Adj x c → G.Adj y c →
      (∃ a, G.Adj x a ∧ a ≠ y ∧ ¬ G.Adj y a ∧ col a = col v) →
      (¬ ∃ a, G.Adj x a ∧ a ≠ y ∧ ¬ G.Adj y a ∧ col a = col c) → G.Adj v c := by
    intro v c hxv hyv hxc hyc hb hnc
    obtain ⟨a, hxa, hay, hya, hca⟩ := hb
    by_contra hvc
    refine partner_colour_not_good G hnot hdbl hclaw hreg hxy col h1 h2 hxa hya hay hxv hyv hca
      (col c) (h1 c hxc.ne' hyc.ne') (fun h => hnc ⟨a, hxa, hay, hya, hca.trans h.symm⟩) ?_
    intro s hxs hsy hcs
    by_cases hys : G.Adj y s
    · rw [hinj' s c hxs hys hxc hyc hcs]; exact hvc
    · exact absurd ⟨s, hxs, hsy, hys, hcs⟩ hnc
  have hAinj : Set.InjOn col ↑A := by
    intro a ha a' ha' he
    by_contra hne
    have ha1 := (hmemA a).mp (Finset.mem_coe.mp ha)
    have ha2 := (hmemA a').mp (Finset.mem_coe.mp ha')
    have hadj : G.Adj a a' := by
      by_contra h
      exact no_indep_triple G hclaw hxy ha1.1 ha2.1 ha1.2.1.symm ha2.2.1.symm hne ha1.2.2 ha2.2.2 h
    exact h2 a a' ha1.1.ne' ha1.2.1 ha2.1.ne' ha2.2.1 hadj he
  have hBimg : (cn.filter (fun v => ∃ a, G.Adj x a ∧ a ≠ y ∧ ¬ G.Adj y a ∧ col a = col v)).image col
      = A.image col := by
    ext i
    rw [Finset.mem_image, Finset.mem_image]
    constructor
    · rintro ⟨v, hv, rfl⟩
      obtain ⟨_, a, hxa, hay, hya, hca⟩ := Finset.mem_filter.mp hv
      exact ⟨a, (hmemA a).mpr ⟨hxa, hay, hya⟩, hca⟩
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨hxa, hay, hya⟩ := (hmemA a).mp ha
      obtain ⟨z, hxz, hyz, hcz⟩ := hF1 (col a) (h1 a hxa.ne' hay)
      exact ⟨z, Finset.mem_filter.mpr ⟨(hmemcn z).mpr ⟨hxz, hyz⟩, a, hxa, hay, hya, hcz.symm⟩, hcz⟩
  have hB3 : (cn.filter (fun v => ∃ a, G.Adj x a ∧ a ≠ y ∧ ¬ G.Adj y a ∧ col a = col v)).card = 3 := by
    have e1 : ((cn.filter (fun v => ∃ a, G.Adj x a ∧ a ≠ y ∧ ¬ G.Adj y a ∧ col a = col v)).image
        col).card = (cn.filter (fun v => ∃ a, G.Adj x a ∧ a ≠ y ∧ ¬ G.Adj y a ∧ col a = col v)).card :=
      Finset.card_image_of_injOn (hinj.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)))
    have e2 : (A.image col).card = A.card := Finset.card_image_of_injOn hAinj
    rw [hBimg] at e1
    omega
  have hsplit : (cn.filter (fun v => ∃ a, G.Adj x a ∧ a ≠ y ∧ ¬ G.Adj y a ∧ col a = col v)).card +
      (cn.filter (fun v => ¬ ∃ a, G.Adj x a ∧ a ≠ y ∧ ¬ G.Adj y a ∧ col a = col v)).card = cn.card :=
    Finset.card_filter_add_card_filter_not _
  exact ⟨hinj', hBC, hB3, by omega⟩

/-- **No `4`-vertex path of non-edges in `W`**: if `y ∈ N(x)` has exactly `3` non-neighbours in
`N(x)`, then `W = N(x) ∩ N(y)` contains no four distinct vertices `z₁, z₂, z₃, z₄` with
`z₁ ≁ z₂ ≁ z₃ ≁ z₄` (they would all lie in `B` or all in `C`, both of size `3`). -/
lemma no_path4 {n : ℕ} (G : SimpleGraph (Fin n)) (hnot : ¬ G.Colorable 7)
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable 6)
    (hclaw : ∀ u a b c : Fin n, G.Adj u a → G.Adj u b → G.Adj u c →
      a ≠ b → b ≠ c → a ≠ c → G.Adj a b ∨ G.Adj b c ∨ G.Adj a c)
    (hreg : ∀ u : Fin n, (Finset.univ.filter (fun v : Fin n => G.Adj u v)).card = 10)
    {x y : Fin n} (hxy : G.Adj x y)
    (h3 : (Finset.univ.filter (fun s : Fin n => G.Adj x s ∧ s ≠ y ∧ ¬ G.Adj y s)).card = 3)
    {z1 z2 z3 z4 : Fin n}
    (hx1 : G.Adj x z1) (hy1 : G.Adj y z1) (hx2 : G.Adj x z2) (hy2 : G.Adj y z2)
    (hx3 : G.Adj x z3) (hy3 : G.Adj y z3) (hx4 : G.Adj x z4) (hy4 : G.Adj y z4)
    (h12 : z1 ≠ z2) (h13 : z1 ≠ z3) (h14 : z1 ≠ z4) (h23 : z2 ≠ z3) (h24 : z2 ≠ z4) (h34 : z3 ≠ z4)
    (n12 : ¬ G.Adj z1 z2) (n23 : ¬ G.Adj z2 z3) (n34 : ¬ G.Adj z3 z4) : False := by
  obtain ⟨col, h1, h2⟩ := nat_coloring_of_edge (k := 8) G hdbl hxy
  obtain ⟨_, hBC, hB3, hC3⟩ := struct_deg3 G hnot hdbl hclaw hreg hxy h3 col h1 h2
  by_cases hb1 : ∃ a, G.Adj x a ∧ a ≠ y ∧ ¬ G.Adj y a ∧ col a = col z1
  · have hb2 : ∃ a, G.Adj x a ∧ a ≠ y ∧ ¬ G.Adj y a ∧ col a = col z2 := by
      by_contra h; exact n12 (hBC z1 z2 hx1 hy1 hx2 hy2 hb1 h)
    have hb3 : ∃ a, G.Adj x a ∧ a ≠ y ∧ ¬ G.Adj y a ∧ col a = col z3 := by
      by_contra h; exact n23 (hBC z2 z3 hx2 hy2 hx3 hy3 hb2 h)
    have hb4 : ∃ a, G.Adj x a ∧ a ≠ y ∧ ¬ G.Adj y a ∧ col a = col z4 := by
      by_contra h; exact n34 (hBC z3 z4 hx3 hy3 hx4 hy4 hb3 h)
    have := four_le_card (s := (Finset.univ.filter (fun s : Fin n => G.Adj x s ∧ G.Adj y s)).filter
        (fun v => ∃ a, G.Adj x a ∧ a ≠ y ∧ ¬ G.Adj y a ∧ col a = col v))
      (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx1, hy1⟩, hb1⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx2, hy2⟩, hb2⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx3, hy3⟩, hb3⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx4, hy4⟩, hb4⟩) h12 h13 h14 h23 h24 h34
    omega
  · have hb2 : ¬ ∃ a, G.Adj x a ∧ a ≠ y ∧ ¬ G.Adj y a ∧ col a = col z2 := fun h =>
      n12 (hBC z2 z1 hx2 hy2 hx1 hy1 h hb1).symm
    have hb3 : ¬ ∃ a, G.Adj x a ∧ a ≠ y ∧ ¬ G.Adj y a ∧ col a = col z3 := fun h =>
      n23 (hBC z3 z2 hx3 hy3 hx2 hy2 h hb2).symm
    have hb4 : ¬ ∃ a, G.Adj x a ∧ a ≠ y ∧ ¬ G.Adj y a ∧ col a = col z4 := fun h =>
      n34 (hBC z4 z3 hx4 hy4 hx3 hy3 h hb3).symm
    have := four_le_card (s := (Finset.univ.filter (fun s : Fin n => G.Adj x s ∧ G.Adj y s)).filter
        (fun v => ¬ ∃ a, G.Adj x a ∧ a ≠ y ∧ ¬ G.Adj y a ∧ col a = col v))
      (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx1, hy1⟩, hb1⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx2, hy2⟩, hb2⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx3, hy3⟩, hb3⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx4, hy4⟩, hb4⟩) h12 h13 h14 h23 h24 h34
    omega

/-- **Every vertex of `N(x)` has a non-neighbour in `N(x)`** (`x` non-apex, claw-free): colour
`G - b₀ - b₂` for an edge `b₀b₂` of `G - N[x]`; `N(x)` uses `≤ 5` colours with fibres of size `≤ 2`,
so a vertex alone in its fibre forces `|N(x)| ≤ 1 + 2·4 = 9`. -/
lemma non_nonempty {n : ℕ} (G : SimpleGraph (Fin n)) (hnot : ¬ G.Colorable 7)
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable 6)
    (hclaw : ∀ u a b c : Fin n, G.Adj u a → G.Adj u b → G.Adj u c →
      a ≠ b → b ≠ c → a ≠ c → G.Adj a b ∨ G.Adj b c ∨ G.Adj a c)
    (hreg : ∀ u : Fin n, (Finset.univ.filter (fun v : Fin n => G.Adj u v)).card = 10)
    (hno_iso : ∀ v : Fin n, ∃ w : Fin n, G.Adj v w)
    {x : Fin n} (hapex : ∃ b : Fin n, b ≠ x ∧ ¬ G.Adj x b)
    {z : Fin n} (hxz : G.Adj x z) : ∃ s, G.Adj x s ∧ s ≠ z ∧ ¬ G.Adj z s := by
  obtain ⟨b0, hb0x, hnb0⟩ := hapex
  have hedge : ∃ b2, G.Adj b0 b2 ∧ b2 ≠ x ∧ ¬ G.Adj x b2 := by
    by_contra hno
    push Not at hno
    obtain ⟨w, hb0w⟩ := hno_iso b0
    obtain ⟨col0, hc1, hc2⟩ := nat_coloring_of_edge (k := 8) G hdbl hb0w
    have hxw : x ≠ w := fun h => hnb0 (by rw [h]; exact hb0w.symm)
    obtain ⟨z', hb0z, hwz, hcz⟩ := common_color_nat (k := 8) (by norm_num) G hnot hb0w col0 hc1 hc2
      (col0 x) (hc1 x hb0x.symm hxw)
    have hzx : z' ≠ x := fun h => hnb0 (by rw [← h]; exact hb0z.symm)
    exact hc2 x z' hb0x.symm hxw hb0z.ne' hwz.ne' (hno z' hb0z hzx) hcz.symm
  obtain ⟨b2, hb0b2, hb2x, hnb2⟩ := hedge
  obtain ⟨col', hc1', hc2'⟩ := nat_coloring_of_edge (k := 8) G hdbl hb0b2
  by_contra hno
  push Not at hno
  have hdom : ∀ s, G.Adj x s → s ≠ b0 ∧ s ≠ b2 := fun s h =>
    ⟨fun e => hnb0 (by rw [← e]; exact h), fun e => hnb2 (by rw [← e]; exact h)⟩
  set S := (Finset.univ.filter (fun s : Fin n => G.Adj x s)).erase z with hS
  have hmemS : ∀ s, s ∈ S ↔ s ≠ z ∧ G.Adj x s := fun s => by simp [hS]
  have hS9 : S.card = 9 := by
    rw [hS, Finset.card_erase_of_mem (by simp [hxz]), hreg x]
  have hcx := hc1' x hb0x.symm hb2x.symm
  have hcz := hc1' z (hdom z hxz).1 (hdom z hxz).2
  have hczx : col' z ≠ col' x :=
    (hc2' x z hb0x.symm hb2x.symm (hdom z hxz).1 (hdom z hxz).2 hxz).symm
  have himg : S.image col' ⊆ ((Finset.range 6).erase (col' x)).erase (col' z) := by
    intro c hc
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨hsz, hxs⟩ := (hmemS s).mp hs
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, Finset.mem_range.mpr
      (hc1' s (hdom s hxs).1 (hdom s hxs).2)⟩⟩
    · exact (hc2' z s (hdom z hxz).1 (hdom z hxz).2 (hdom s hxs).1 (hdom s hxs).2
        (hno s hxs hsz)).symm
    · exact (hc2' x s hb0x.symm hb2x.symm (hdom s hxs).1 (hdom s hxs).2 hxs).symm
  have himg4 : (S.image col').card ≤ 4 := by
    have := Finset.card_le_card himg
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hczx, Finset.mem_range.mpr (by
      simpa using hcz)⟩), Finset.card_erase_of_mem (Finset.mem_range.mpr (by simpa using hcx)),
      Finset.card_range] at this
    omega
  have hfib : S.card ≤ 2 * (S.image col').card := by
    refine Finset.card_le_mul_card_image S 2 (fun c _ => ?_)
    refine fiber_le_two G S col' (fun p hp q hq hpq => ?_) (fun p hp q hq r hr => ?_) c
    · have hxp := ((hmemS p).mp hp).2
      have hxq := ((hmemS q).mp hq).2
      exact hc2' p q (hdom p hxp).1 (hdom p hxp).2 (hdom q hxq).1 (hdom q hxq).2 hpq
    · intro hpq hpr hqr npq npr nqr
      exact no_indep_triple G hclaw ((hmemS p).mp hp).2 ((hmemS q).mp hq).2 ((hmemS r).mp hr).2
        hpq hpr hqr npq npr nqr
  omega

/-- **Claim 3 (`H` is not `2`-regular)**: in a `10`-regular claw-free `8`-chromatic double-critical
graph, if every vertex of `N(x)` has `≥ 2` non-neighbours in `N(x)`, some has exactly `3`.
(If all have `2`: for `y ∈ N(x)` the `3` "single" colours of `W = N(x) ∩ N(y)` are all good, giving
`3` vertices in `N(y) \ N[x]`, but `|N(y) \ N[x]| ≤ 10 - 1 - 7 = 2`.) -/
lemma exists_non3 {n : ℕ} (G : SimpleGraph (Fin n)) (hnot : ¬ G.Colorable 7)
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable 6)
    (hclaw : ∀ u a b c : Fin n, G.Adj u a → G.Adj u b → G.Adj u c →
      a ≠ b → b ≠ c → a ≠ c → G.Adj a b ∨ G.Adj b c ∨ G.Adj a c)
    (hreg : ∀ u : Fin n, (Finset.univ.filter (fun v : Fin n => G.Adj u v)).card = 10)
    (hno_iso : ∀ v : Fin n, ∃ w : Fin n, G.Adj v w) {x : Fin n}
    (hge2 : ∀ z, G.Adj x z →
      2 ≤ (Finset.univ.filter (fun s : Fin n => G.Adj x s ∧ s ≠ z ∧ ¬ G.Adj z s)).card) :
    ∃ y, G.Adj x y ∧
      (Finset.univ.filter (fun s : Fin n => G.Adj x s ∧ s ≠ y ∧ ¬ G.Adj y s)).card = 3 := by
  by_contra hno
  push Not at hno
  have h2reg : ∀ z, G.Adj x z →
      (Finset.univ.filter (fun s : Fin n => G.Adj x s ∧ s ≠ z ∧ ¬ G.Adj z s)).card = 2 :=
    fun z hxz => by
      have := hge2 z hxz; have := non_le_three G hnot hdbl hreg hxz; have := hno z hxz; omega
  have hnon2 : ∀ z, G.Adj x z → ∀ s1 s2 s3, G.Adj x s1 → s1 ≠ z → ¬ G.Adj z s1 →
      G.Adj x s2 → s2 ≠ z → ¬ G.Adj z s2 → G.Adj x s3 → s3 ≠ z → ¬ G.Adj z s3 →
      s1 ≠ s2 → s1 ≠ s3 → s2 ≠ s3 → False := by
    intro z hxz s1 s2 s3 h11 h12 h13 h21 h22 h23 h31 h32 h33 d12 d13 d23
    have := three_le_card (s := Finset.univ.filter (fun s : Fin n => G.Adj x s ∧ s ≠ z ∧ ¬ G.Adj z s))
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h11, h12, h13⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h21, h22, h23⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h31, h32, h33⟩) d12 d13 d23
    have := h2reg z hxz
    omega
  obtain ⟨y, hxy⟩ := hno_iso x
  obtain ⟨col, h1, h2⟩ := nat_coloring_of_edge (k := 8) G hdbl hxy
  have hF1 := common_color_nat (k := 8) (by norm_num) G hnot hxy col h1 h2
  have hsame3 : ∀ s1 s2 s3, G.Adj x s1 → G.Adj x s2 → G.Adj x s3 → s1 ≠ y → s2 ≠ y → s3 ≠ y →
      s1 ≠ s2 → s1 ≠ s3 → s2 ≠ s3 → col s1 = col s2 → col s2 = col s3 → False := by
    intro s1 s2 s3 g1 g2 g3 hy1 hy2 hy3 d12 d13 d23 e12 e23
    exact no_indep_triple G hclaw g1 g2 g3 d12 d13 d23
      (fun h => h2 s1 s2 g1.ne' hy1 g2.ne' hy2 h e12)
      (fun h => h2 s1 s3 g1.ne' hy1 g3.ne' hy3 h (e12.trans e23))
      (fun h => h2 s2 s3 g2.ne' hy2 g3.ne' hy3 h e23)
  -- `non(y) = {a, b}`
  obtain ⟨a, b, hab_ne, hAeq⟩ := Finset.card_eq_two.mp (h2reg y hxy)
  have hmemA : ∀ s, s ∈ Finset.univ.filter (fun s : Fin n => G.Adj x s ∧ s ≠ y ∧ ¬ G.Adj y s) ↔
      G.Adj x s ∧ s ≠ y ∧ ¬ G.Adj y s := fun s => by simp
  obtain ⟨hxa, hay, hya⟩ := (hmemA a).mp (by rw [hAeq]; simp)
  obtain ⟨hxb, hby, hyb⟩ := (hmemA b).mp (by rw [hAeq]; simp)
  have hAcases : ∀ s, G.Adj x s → s ≠ y → ¬ G.Adj y s → s = a ∨ s = b := by
    intro s hxs hsy hys
    have : s ∈ ({a, b} : Finset (Fin n)) := by rw [← hAeq]; exact (hmemA s).mpr ⟨hxs, hsy, hys⟩
    simpa using this
  have hab : G.Adj a b := by
    by_contra h
    exact no_indep_triple G hclaw hxy hxa hxb hay.symm hby.symm hab_ne hya hyb h
  have hcab : col a ≠ col b := h2 a b hxa.ne' hay hxb.ne' hby hab
  obtain ⟨va, hxva, hyva, hcva⟩ := hF1 (col a) (h1 a hxa.ne' hay)
  obtain ⟨vb, hxvb, hyvb, hcvb⟩ := hF1 (col b) (h1 b hxb.ne' hby)
  have hnava : ¬ G.Adj a va := fun h => h2 a va hxa.ne' hay hxva.ne' hyva.ne' h hcva.symm
  have hnbvb : ¬ G.Adj b vb := fun h => h2 b vb hxb.ne' hby hxvb.ne' hyvb.ne' h hcvb.symm
  have hva_a : va ≠ a := fun h => hya (by rw [← h]; exact hyva)
  have hvb_b : vb ≠ b := fun h => hyb (by rw [← h]; exact hyvb)
  have hva_vb : va ≠ vb := fun h => hcab (by rw [← hcva, ← hcvb, h])
  have hnona : ∀ s, G.Adj x s → s ≠ a → ¬ G.Adj a s → s = y ∨ s = va := by
    intro s hxs hsa has
    by_contra hne
    push Not at hne
    exact hnon2 a hxa y va s hxy hay.symm (fun h => hya h.symm) hxva hva_a hnava hxs hsa has
      hyva.ne (fun h => hne.1 h.symm) (fun h => hne.2 h.symm)
  have hnonb : ∀ s, G.Adj x s → s ≠ b → ¬ G.Adj b s → s = y ∨ s = vb := by
    intro s hxs hsb hbs
    by_contra hne
    push Not at hne
    exact hnon2 b hxb y vb s hxy hby.symm (fun h => hyb h.symm) hxvb hvb_b hnbvb hxs hsb hbs
      hyvb.ne (fun h => hne.1 h.symm) (fun h => hne.2 h.symm)
  -- `W = N(x) ∩ N(y)` has `7` vertices
  set cn := Finset.univ.filter (fun s : Fin n => G.Adj x s ∧ G.Adj y s) with hcn
  have hmemcn : ∀ s, s ∈ cn ↔ G.Adj x s ∧ G.Adj y s := fun s => by simp [hcn]
  have hcn7 : cn.card = 7 := by
    have := card_cn_add_non G hxy
    rw [hreg x, h2reg y hxy, ← hcn] at this
    omega
  -- a repeated colour `col p = col q` inside `W`
  obtain ⟨p, hp, q, hq, hpq, hcpq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (t := Finset.range 6) (show (Finset.range 6).card < cn.card by rw [Finset.card_range, hcn7]; norm_num)
    (f := col) (fun z hz => Finset.mem_range.mpr
      (h1 z ((hmemcn z).mp hz).1.ne' ((hmemcn z).mp hz).2.ne'))
  obtain ⟨hxp, hyp⟩ := (hmemcn p).mp hp
  obtain ⟨hxq, hyq⟩ := (hmemcn q).mp hq
  have hpa : p ≠ a := fun h => hya (by rw [← h]; exact hyp)
  have hqa : q ≠ a := fun h => hya (by rw [← h]; exact hyq)
  have hpb : p ≠ b := fun h => hyb (by rw [← h]; exact hyp)
  have hqb : q ≠ b := fun h => hyb (by rw [← h]; exact hyq)
  have hp_va : p ≠ va := fun h => hsame3 a va q hxa hxva hxq hay hyva.ne' hyq.ne' hva_a.symm
    hqa.symm (fun e => hpq (h.trans e)) hcva.symm (by rw [← h]; exact hcpq)
  have hq_va : q ≠ va := fun h => hsame3 a va p hxa hxva hxp hay hyva.ne' hyp.ne' hva_a.symm
    hpa.symm (fun e => hpq (h.trans e).symm) hcva.symm (by rw [← h]; exact hcpq.symm)
  have hp_vb : p ≠ vb := fun h => hsame3 b vb q hxb hxvb hxq hby hyvb.ne' hyq.ne' hvb_b.symm
    hqb.symm (fun e => hpq (h.trans e)) hcvb.symm (by rw [← h]; exact hcpq)
  have hq_vb : q ≠ vb := fun h => hsame3 b vb p hxb hxvb hxp hby hyvb.ne' hyp.ne' hvb_b.symm
    hpb.symm (fun e => hpq (h.trans e).symm) hcvb.symm (by rw [← h]; exact hcpq.symm)
  -- the three "single" vertices `C = W \ {p, q, va, vb}`
  set C := cn.filter (fun c => c ≠ p ∧ c ≠ q ∧ c ≠ va ∧ c ≠ vb) with hC
  have hmemC : ∀ c, c ∈ C ↔ (G.Adj x c ∧ G.Adj y c) ∧ c ≠ p ∧ c ≠ q ∧ c ≠ va ∧ c ≠ vb :=
    fun c => by rw [hC, Finset.mem_filter, hmemcn]
  have hC3 : C.card = 3 := by
    have hsplit : C.card + (cn.filter (fun c => ¬ (c ≠ p ∧ c ≠ q ∧ c ≠ va ∧ c ≠ vb))).card =
        cn.card := Finset.card_filter_add_card_filter_not _
    have hsub : cn.filter (fun c => ¬ (c ≠ p ∧ c ≠ q ∧ c ≠ va ∧ c ≠ vb)) ⊆ {p, q, va, vb} := by
      intro c hc
      have h := (Finset.mem_filter.mp hc).2
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    have hle := (Finset.card_le_card hsub).trans (Finset.card_le_four)
    have hge := four_le_card (s := cn.filter (fun c => ¬ (c ≠ p ∧ c ≠ q ∧ c ≠ va ∧ c ≠ vb)))
      (Finset.mem_filter.mpr ⟨hp, by tauto⟩) (Finset.mem_filter.mpr ⟨hq, by tauto⟩)
      (Finset.mem_filter.mpr ⟨(hmemcn va).mpr ⟨hxva, hyva⟩, by tauto⟩)
      (Finset.mem_filter.mpr ⟨(hmemcn vb).mpr ⟨hxvb, hyvb⟩, by tauto⟩)
      hpq hp_va hp_vb hq_va hq_vb hva_vb
    omega
  -- colours of `C`
  have hCp : ∀ c ∈ C, col c ≠ col p := fun c hc he => by
    obtain ⟨⟨hxc, hyc⟩, hcp, hcq, _, _⟩ := (hmemC c).mp hc
    exact hsame3 c p q hxc hxp hxq hyc.ne' hyp.ne' hyq.ne' hcp hcq hpq he hcpq
  have hCa : ∀ c ∈ C, col c ≠ col a := fun c hc he => by
    obtain ⟨⟨hxc, hyc⟩, _, _, hcva', _⟩ := (hmemC c).mp hc
    exact hsame3 c va a hxc hxva hxa hyc.ne' hyva.ne' hay hcva'
      (fun h => hya (by rw [← h]; exact hyc)) hva_a (he.trans hcva.symm) hcva
  have hCb : ∀ c ∈ C, col c ≠ col b := fun c hc he => by
    obtain ⟨⟨hxc, hyc⟩, _, _, _, hcvb'⟩ := (hmemC c).mp hc
    exact hsame3 c vb b hxc hxvb hxb hyc.ne' hyvb.ne' hby hcvb'
      (fun h => hyb (by rw [← h]; exact hyc)) hvb_b (he.trans hcvb.symm) hcvb
  have hCinj : Set.InjOn col ↑C := by
    have hrange : Finset.range 6 ⊆ insert (col p) (insert (col a) (insert (col b) (C.image col))) := by
      intro i hi
      obtain ⟨z, hxz, hyz, hcz⟩ := hF1 i (Finset.mem_range.mp hi)
      simp only [Finset.mem_insert, Finset.mem_image]
      by_cases hzC : z ∈ C
      · exact Or.inr (Or.inr (Or.inr ⟨z, hzC, hcz⟩))
      · have : ¬ (z ≠ p ∧ z ≠ q ∧ z ≠ va ∧ z ≠ vb) := fun h =>
          hzC ((hmemC z).mpr ⟨⟨hxz, hyz⟩, h⟩)
        push Not at this
        by_cases h1' : z = p
        · exact Or.inl (by rw [← hcz, h1'])
        by_cases h2' : z = q
        · exact Or.inl (by rw [← hcz, h2', hcpq])
        by_cases h3' : z = va
        · exact Or.inr (Or.inl (by rw [← hcz, h3', hcva]))
        · exact Or.inr (Or.inr (Or.inl (by rw [← hcz, this h1' h2' h3', hcvb])))
    have hcardR := Finset.card_le_card hrange
    rw [Finset.card_range] at hcardR
    have e1 := Finset.card_insert_le (col p) (insert (col a) (insert (col b) (C.image col)))
    have e2 := Finset.card_insert_le (col a) (insert (col b) (C.image col))
    have e3 := Finset.card_insert_le (col b) (C.image col)
    have e4 : (C.image col).card ≤ C.card := Finset.card_image_le
    exact Finset.card_image_iff.mp (by omega)
  -- singles: the only vertex of `N(x) - y` with colour `col c` is `c`
  have hsing : ∀ c ∈ C, ∀ s, G.Adj x s → s ≠ y → col s = col c → s = c := by
    intro c hc s hxs hsy hcs
    by_cases hys : G.Adj y s
    · by_cases hsC : s ∈ C
      · exact hCinj (Finset.mem_coe.mpr hsC) (Finset.mem_coe.mpr hc) hcs
      · have : ¬ (s ≠ p ∧ s ≠ q ∧ s ≠ va ∧ s ≠ vb) := fun h =>
          hsC ((hmemC s).mpr ⟨⟨hxs, hys⟩, h⟩)
        push Not at this
        exfalso
        by_cases h1' : s = p
        · exact hCp c hc (by rw [← hcs, h1'])
        by_cases h2' : s = q
        · exact hCp c hc (by rw [← hcs, h2', hcpq])
        by_cases h3' : s = va
        · exact hCa c hc (by rw [← hcs, h3', hcva])
        · exact hCb c hc (by rw [← hcs, this h1' h2' h3', hcvb])
    · exfalso
      rcases hAcases s hxs hsy hys with rfl | rfl
      · exact hCa c hc hcs.symm
      · exact hCb c hc hcs.symm
  -- `va, vb, a, b` are complete to `C`
  have hvaC : ∀ c ∈ C, G.Adj va c := by
    intro c hc
    by_contra hvc
    obtain ⟨⟨hxc, hyc⟩, _, _, _, _⟩ := (hmemC c).mp hc
    refine partner_colour_not_good G hnot hdbl hclaw hreg hxy col h1 h2 hxa hya hay hxva hyva
      hcva.symm (col c) (h1 c hxc.ne' hyc.ne') (fun h => hCa c hc (h.trans hcva)) ?_
    intro s hxs hsy hcs
    rw [hsing c hc s hxs hsy hcs]; exact hvc
  have hvbC : ∀ c ∈ C, G.Adj vb c := by
    intro c hc
    by_contra hvc
    obtain ⟨⟨hxc, hyc⟩, _, _, _, _⟩ := (hmemC c).mp hc
    refine partner_colour_not_good G hnot hdbl hclaw hreg hxy col h1 h2 hxb hyb hby hxvb hyvb
      hcvb.symm (col c) (h1 c hxc.ne' hyc.ne') (fun h => hCb c hc (h.trans hcvb)) ?_
    intro s hxs hsy hcs
    rw [hsing c hc s hxs hsy hcs]; exact hvc
  have haC : ∀ c ∈ C, G.Adj a c := by
    intro c hc
    by_contra hac
    obtain ⟨⟨hxc, hyc⟩, _, _, hcva', _⟩ := (hmemC c).mp hc
    rcases hnona c hxc (fun h => hya (by rw [← h]; exact hyc)) hac with h | h
    · exact hyc.ne' h
    · exact hcva' h
  have hbC : ∀ c ∈ C, G.Adj b c := by
    intro c hc
    by_contra hbc
    obtain ⟨⟨hxc, hyc⟩, _, _, _, hcvb'⟩ := (hmemC c).mp hc
    rcases hnonb c hxc (fun h => hyb (by rw [← h]; exact hyc)) hbc with h | h
    · exact hyc.ne' h
    · exact hcvb' h
  -- every `c ∈ C` has a non-neighbour in `C`
  have hCnon : ∀ c ∈ C, ∃ c' ∈ C, c' ≠ c ∧ ¬ G.Adj c c' := by
    intro c hc
    by_contra hno'
    push Not at hno'
    obtain ⟨⟨hxc, hyc⟩, hcp, hcq, hcva', hcvb'⟩ := (hmemC c).mp hc
    have hpq_only : ∀ s, G.Adj x s → s ≠ c → ¬ G.Adj c s → s = p ∨ s = q := by
      intro s hxs hsc hcs
      have hsy : s ≠ y := fun h => hcs (by rw [h]; exact hyc.symm)
      have hys : G.Adj y s := by
        by_contra hys
        rcases hAcases s hxs hsy hys with rfl | rfl
        · exact hcs (haC c hc).symm
        · exact hcs (hbC c hc).symm
      by_contra hpq'
      push Not at hpq'
      have hsva : s ≠ va := fun h => hcs (by rw [h]; exact (hvaC c hc).symm)
      have hsvb : s ≠ vb := fun h => hcs (by rw [h]; exact (hvbC c hc).symm)
      exact hcs (hno' s ((hmemC s).mpr ⟨⟨hxs, hys⟩, hpq'.1, hpq'.2, hsva, hsvb⟩) hsc)
    obtain ⟨s1, hs1, s2, hs2, hs12⟩ := Finset.one_lt_card.mp
      (show 1 < (Finset.univ.filter (fun s : Fin n => G.Adj x s ∧ s ≠ c ∧ ¬ G.Adj c s)).card by
        rw [h2reg c hxc]; norm_num)
    obtain ⟨_, hx1, hs1c, hcs1⟩ := Finset.mem_filter.mp hs1
    obtain ⟨_, hx2, hs2c, hcs2⟩ := Finset.mem_filter.mp hs2
    have hncp : ¬ G.Adj c p := by
      intro hcp'
      rcases hpq_only s1 hx1 hs1c hcs1 with h1'' | h1''
      · exact hcs1 (by rw [h1'']; exact hcp')
      rcases hpq_only s2 hx2 hs2c hcs2 with h2'' | h2''
      · exact hcs2 (by rw [h2'']; exact hcp')
      exact hs12 (h1''.trans h2''.symm)
    have hncq : ¬ G.Adj c q := by
      intro hcq'
      rcases hpq_only s1 hx1 hs1c hcs1 with h1'' | h1''
      · rcases hpq_only s2 hx2 hs2c hcs2 with h2'' | h2''
        · exact hs12 (h1''.trans h2''.symm)
        · exact hcs2 (by rw [h2'']; exact hcq')
      · exact hcs1 (by rw [h1'']; exact hcq')
    exact no_indep_triple G hclaw hxc hxp hxq (fun h => hcp h) (fun h => hcq h) hpq hncp hncq
      (fun h => h2 p q hxp.ne' hyp.ne' hxq.ne' hyq.ne' h hcpq)
  -- each single colour is good: a vertex of `N(y) \ N[x]` of that colour
  have hgood : ∀ c ∈ C, ∃ w, G.Adj y w ∧ ¬ G.Adj x w ∧ w ≠ x ∧ col w = col c := by
    intro c hc
    obtain ⟨c', hc', hc'c, hncc'⟩ := hCnon c hc
    obtain ⟨⟨hxc, hyc⟩, _, _, _, _⟩ := (hmemC c).mp hc
    obtain ⟨⟨hxc', hyc'⟩, _, _, _, _⟩ := (hmemC c').mp hc'
    refine cover_of_anticomplete (k := 8) (by norm_num) G hnot hxy col h1 h2 (col c) (col c')
      (h1 c hxc.ne' hyc.ne') (h1 c' hxc'.ne' hyc'.ne')
      (fun h => hc'c (hCinj (Finset.mem_coe.mpr hc') (Finset.mem_coe.mpr hc) h.symm)) ?_
    intro z hxz hyz hcz s hxs hsy hcs
    rw [hsing c hc z hxz hyz.ne' hcz, hsing c' hc' s hxs hsy hcs]
    exact hncc'
  obtain ⟨c1, c2, c3, h12, h13, h23, hCeq⟩ := Finset.card_eq_three.mp hC3
  have hc1 : c1 ∈ C := by rw [hCeq]; simp
  have hc2 : c2 ∈ C := by rw [hCeq]; simp
  have hc3 : c3 ∈ C := by rw [hCeq]; simp
  obtain ⟨w1, hy1, hnx1, hw1x, hcw1⟩ := hgood c1 hc1
  obtain ⟨w2, hy2, hnx2, hw2x, hcw2⟩ := hgood c2 hc2
  obtain ⟨w3, hy3, hnx3, hw3x, hcw3⟩ := hgood c3 hc3
  have hne : ∀ ci cj wi wj, ci ∈ C → cj ∈ C → ci ≠ cj → col wi = col ci → col wj = col cj →
      wi ≠ wj := fun ci cj wi wj hci hcj hij hwi hwj h =>
    hij (hCinj (Finset.mem_coe.mpr hci) (Finset.mem_coe.mpr hcj) (by rw [← hwi, ← hwj, h]))
  have hR3 := three_le_card
    (s := Finset.univ.filter (fun w : Fin n => G.Adj y w ∧ ¬ G.Adj x w ∧ w ≠ x))
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy1, hnx1, hw1x⟩)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy2, hnx2, hw2x⟩)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy3, hnx3, hw3x⟩)
    (hne c1 c2 w1 w2 hc1 hc2 h12 hcw1 hcw2) (hne c1 c3 w1 w3 hc1 hc3 h13 hcw1 hcw3)
    (hne c2 c3 w2 w3 hc2 hc3 h23 hcw2 hcw3)
  have hRle := card_R_le G hxy
  rw [hreg y, ← hcn, hcn7] at hRle
  omega

/-- **Endgame**: no vertex `y ∈ N(x)` has exactly `3` non-neighbours in `N(x)`.
With `A = N(x) \ N[y]`, `B` (partners) and `C` as in `struct_deg3`: `B` is complete to `C`, so every
`c ∈ C` has its `≥ 2` non-neighbours in `A ∪ C`, while each `a ∈ A` misses at most one vertex of
`C`. Hence `C` contains a non-edge `c₁c₂` with `c₁ ≁ u ∈ A`, and the third vertex `c₃ ≁ u' ∈ A`,
`u' ≠ u`. Then `v(u) ≁ u ≁ c₁ ≁ c₂` is a `4`-vertex non-edge path inside `N(x) ∩ N(u')`,
contradicting `no_path4` at `u'`. -/
lemma no_non3 {n : ℕ} (G : SimpleGraph (Fin n)) (hnot : ¬ G.Colorable 7)
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable 6)
    (hclaw : ∀ u a b c : Fin n, G.Adj u a → G.Adj u b → G.Adj u c →
      a ≠ b → b ≠ c → a ≠ c → G.Adj a b ∨ G.Adj b c ∨ G.Adj a c)
    (hreg : ∀ u : Fin n, (Finset.univ.filter (fun v : Fin n => G.Adj u v)).card = 10)
    {x y : Fin n} (hxy : G.Adj x y)
    (h3 : (Finset.univ.filter (fun s : Fin n => G.Adj x s ∧ s ≠ y ∧ ¬ G.Adj y s)).card = 3)
    (hge2 : ∀ z, G.Adj x z →
      2 ≤ (Finset.univ.filter (fun s : Fin n => G.Adj x s ∧ s ≠ z ∧ ¬ G.Adj z s)).card) :
    False := by
  obtain ⟨col, h1, h2⟩ := nat_coloring_of_edge (k := 8) G hdbl hxy
  obtain ⟨hinj', hBC, hB3, hC3⟩ := struct_deg3 G hnot hdbl hclaw hreg hxy h3 col h1 h2
  have hF1 := common_color_nat (k := 8) (by norm_num) G hnot hxy col h1 h2
  have hle3 : ∀ z, G.Adj x z →
      (Finset.univ.filter (fun s : Fin n => G.Adj x s ∧ s ≠ z ∧ ¬ G.Adj z s)).card ≤ 3 :=
    fun z h => non_le_three G hnot hdbl hreg h
  have hpart : ∀ a, G.Adj x a → a ≠ y → ∃ v, G.Adj x v ∧ G.Adj y v ∧ col v = col a :=
    fun a hxa hay => hF1 (col a) (h1 a hxa.ne' hay)
  have hAcl : ∀ a a', G.Adj x a → a ≠ y → ¬ G.Adj y a → G.Adj x a' → a' ≠ y → ¬ G.Adj y a' →
      a ≠ a' → G.Adj a a' := by
    intro a a' hxa hay hya hxa' hay' hya' hne
    by_contra h
    exact no_indep_triple G hclaw hxy hxa hxa' hay.symm hay'.symm hne hya hya' h
  -- (E1) non-neighbours of `c ∈ C` lie in `A ∪ C`
  have hE1 : ∀ c, G.Adj x c → G.Adj y c →
      (¬ ∃ a, G.Adj x a ∧ a ≠ y ∧ ¬ G.Adj y a ∧ col a = col c) →
      ∀ s, G.Adj x s → s ≠ c → ¬ G.Adj c s →
      (s ≠ y ∧ ¬ G.Adj y s) ∨ (G.Adj y s ∧ ¬ ∃ a, G.Adj x a ∧ a ≠ y ∧ ¬ G.Adj y a ∧ col a = col s) := by
    intro c hxc hyc hc s hxs hsc hcs
    have hsy : s ≠ y := fun h => hcs (by rw [h]; exact hyc.symm)
    by_cases hys : G.Adj y s
    · exact Or.inr ⟨hys, fun hb => hcs (hBC s c hxs hys hxc hyc hb hc).symm⟩
    · exact Or.inl ⟨hsy, hys⟩
  -- (E2) each `a ∈ A` misses at most one vertex of `C`
  have hE2 : ∀ a, G.Adj x a → a ≠ y → ¬ G.Adj y a → ∀ c c', G.Adj x c → G.Adj y c →
      (¬ ∃ a', G.Adj x a' ∧ a' ≠ y ∧ ¬ G.Adj y a' ∧ col a' = col c) →
      G.Adj x c' → G.Adj y c' →
      (¬ ∃ a', G.Adj x a' ∧ a' ≠ y ∧ ¬ G.Adj y a' ∧ col a' = col c') →
      ¬ G.Adj a c → ¬ G.Adj a c' → c = c' := by
    intro a hxa hay hya c c' hxc hyc hc hxc' hyc' hc' hac hac'
    by_contra hne
    obtain ⟨v, hxv, hyv, hcv⟩ := hpart a hxa hay
    have hav : ¬ G.Adj a v := fun h => h2 a v hxa.ne' hay hxv.ne' hyv.ne' h hcv.symm
    have h4 := four_le_card
      (s := Finset.univ.filter (fun s : Fin n => G.Adj x s ∧ s ≠ a ∧ ¬ G.Adj a s))
      (p1 := y) (p2 := v) (p3 := c) (p4 := c')
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy, hay.symm, fun h => hya h.symm⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxv, fun h => hya (by rw [← h]; exact hyv), hav⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxc, fun h => hya (by rw [← h]; exact hyc), hac⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxc', fun h => hya (by rw [← h]; exact hyc'), hac'⟩)
      hyv.ne hyc.ne hyc'.ne
      (fun h => hc ⟨a, hxa, hay, hya, hcv.symm.trans (congrArg col h)⟩)
      (fun h => hc' ⟨a, hxa, hay, hya, hcv.symm.trans (congrArg col h)⟩) hne
    have := hle3 a hxa
    omega
  -- the final contradiction from a configuration
  have hfinish : ∀ u u' c1 c2 c3,
      G.Adj x u → u ≠ y → ¬ G.Adj y u → G.Adj x u' → u' ≠ y → ¬ G.Adj y u' → u ≠ u' →
      G.Adj x c1 → G.Adj y c1 → (¬ ∃ a, G.Adj x a ∧ a ≠ y ∧ ¬ G.Adj y a ∧ col a = col c1) →
      G.Adj x c2 → G.Adj y c2 → (¬ ∃ a, G.Adj x a ∧ a ≠ y ∧ ¬ G.Adj y a ∧ col a = col c2) →
      G.Adj x c3 → G.Adj y c3 → (¬ ∃ a, G.Adj x a ∧ a ≠ y ∧ ¬ G.Adj y a ∧ col a = col c3) →
      c1 ≠ c2 → c1 ≠ c3 → c2 ≠ c3 →
      ¬ G.Adj u c1 → ¬ G.Adj c1 c2 → ¬ G.Adj u' c3 → False := by
    intro u u' c1 c2 c3 hxu huy hyu hxu' hu'y hyu' huu' hx1 hy1 hC1 hx2 hy2 hC2 hx3 hy3 hC3'
      h12 h13 h23 hnu1 hn12 hnu3
    obtain ⟨v, hxv, hyv, hcv⟩ := hpart u hxu huy
    obtain ⟨v', hxv', hyv', hcv'⟩ := hpart u' hxu' hu'y
    have huu'adj : G.Adj u u' := hAcl u u' hxu huy hyu hxu' hu'y hyu' huu'
    have hcuu' : col u ≠ col u' := h2 u u' hxu.ne' huy hxu'.ne' hu'y huu'adj
    have huv : ¬ G.Adj u v := fun h => h2 u v hxu.ne' huy hxv.ne' hyv.ne' h hcv.symm
    have hu'v' : ¬ G.Adj u' v' := fun h => h2 u' v' hxu'.ne' hu'y hxv'.ne' hyv'.ne' h hcv'.symm
    have hvC : ∀ c, (¬ ∃ a, G.Adj x a ∧ a ≠ y ∧ ¬ G.Adj y a ∧ col a = col c) → v ≠ c :=
      fun c hc h => hc ⟨u, hxu, huy, hyu, hcv.symm.trans (congrArg col h)⟩
    have hv'C : ∀ c, (¬ ∃ a, G.Adj x a ∧ a ≠ y ∧ ¬ G.Adj y a ∧ col a = col c) → v' ≠ c :=
      fun c hc h => hc ⟨u', hxu', hu'y, hyu', hcv'.symm.trans (congrArg col h)⟩
    have hvv' : v ≠ v' := fun h => hcuu' (hcv.symm.trans ((congrArg col h).trans hcv'))
    have hmy : y ∈ Finset.univ.filter (fun s : Fin n => G.Adj x s ∧ s ≠ u' ∧ ¬ G.Adj u' s) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy, hu'y.symm, fun h => hyu' h.symm⟩
    have hmv' : v' ∈ Finset.univ.filter (fun s : Fin n => G.Adj x s ∧ s ≠ u' ∧ ¬ G.Adj u' s) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxv', fun h => hyu' (by rw [← h]; exact hyv'), hu'v'⟩
    have hmc3 : c3 ∈ Finset.univ.filter (fun s : Fin n => G.Adj x s ∧ s ≠ u' ∧ ¬ G.Adj u' s) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx3, fun h => hyu' (by rw [← h]; exact hy3), hnu3⟩
    have hN3 : (Finset.univ.filter (fun s : Fin n => G.Adj x s ∧ s ≠ u' ∧ ¬ G.Adj u' s)).card = 3 :=
      le_antisymm (hle3 u' hxu') (three_le_card hmy hmv' hmc3 hyv'.ne hy3.ne (hv'C c3 hC3'))
    have hu'v : G.Adj u' v := by
      by_contra h
      have := four_le_card hmy hmv' hmc3
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxv, fun e => hyu' (by rw [← e]; exact hyv), h⟩)
        hyv'.ne hy3.ne hyv.ne (hv'C c3 hC3') (fun e => hvv' e.symm) (fun e => hvC c3 hC3' e.symm)
      omega
    have hu'c1 : G.Adj u' c1 := by
      by_contra h
      exact h13 (hE2 u' hxu' hu'y hyu' c1 c3 hx1 hy1 hC1 hx3 hy3 hC3' h hnu3)
    have hu'c2 : G.Adj u' c2 := by
      by_contra h
      exact h23 (hE2 u' hxu' hu'y hyu' c2 c3 hx2 hy2 hC2 hx3 hy3 hC3' h hnu3)
    have hvu : v ≠ u := fun h => hyu (by rw [← h]; exact hyv)
    have hu1 : u ≠ c1 := fun h => hyu (by rw [h]; exact hy1)
    have hu2 : u ≠ c2 := fun h => hyu (by rw [h]; exact hy2)
    exact no_path4 G hnot hdbl hclaw hreg hxu' hN3 (z1 := v) (z2 := u) (z3 := c1) (z4 := c2)
      hxv hu'v hxu huu'adj.symm hx1 hu'c1 hx2 hu'c2 hvu (hvC c1 hC1) (hvC c2 hC2) hu1 hu2 h12
      (fun h => huv h.symm) hnu1 hn12
  -- `C = {p, q, r}`
  obtain ⟨p, q, r, hpq, hpr, hqr, hCeq⟩ := Finset.card_eq_three.mp hC3
  have hmemC : ∀ s, s ∈ (Finset.univ.filter (fun s : Fin n => G.Adj x s ∧ G.Adj y s)).filter
      (fun v => ¬ ∃ a, G.Adj x a ∧ a ≠ y ∧ ¬ G.Adj y a ∧ col a = col v) ↔
      (G.Adj x s ∧ G.Adj y s) ∧ ¬ ∃ a, G.Adj x a ∧ a ≠ y ∧ ¬ G.Adj y a ∧ col a = col s :=
    fun s => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hCm : ∀ s, G.Adj x s → G.Adj y s →
      (¬ ∃ a, G.Adj x a ∧ a ≠ y ∧ ¬ G.Adj y a ∧ col a = col s) → s = p ∨ s = q ∨ s = r := by
    intro s hxs hys hs
    have : s ∈ ({p, q, r} : Finset (Fin n)) := by rw [← hCeq]; exact (hmemC s).mpr ⟨⟨hxs, hys⟩, hs⟩
    simpa using this
  obtain ⟨⟨hxp, hyp⟩, hCp⟩ := (hmemC p).mp (by rw [hCeq]; simp)
  obtain ⟨⟨hxq, hyq⟩, hCq⟩ := (hmemC q).mp (by rw [hCeq]; simp)
  obtain ⟨⟨hxr, hyr⟩, hCr⟩ := (hmemC r).mp (by rw [hCeq]; simp)
  -- `A`-non-neighbour of an end vertex
  have hAnon : ∀ c c' c'', G.Adj x c → G.Adj y c →
      (¬ ∃ a, G.Adj x a ∧ a ≠ y ∧ ¬ G.Adj y a ∧ col a = col c) →
      (∀ s, G.Adj x s → G.Adj y s →
        (¬ ∃ a, G.Adj x a ∧ a ≠ y ∧ ¬ G.Adj y a ∧ col a = col s) → s = c ∨ s = c' ∨ s = c'') →
      G.Adj c c'' → ∃ a, G.Adj x a ∧ a ≠ y ∧ ¬ G.Adj y a ∧ ¬ G.Adj c a := by
    intro c c' c'' hxc hyc hc hCm' hcc''
    by_contra hno
    push Not at hno
    have hsub : Finset.univ.filter (fun s : Fin n => G.Adj x s ∧ s ≠ c ∧ ¬ G.Adj c s) ⊆ {c'} := by
      intro s hs
      obtain ⟨_, hxs, hsc, hcs⟩ := Finset.mem_filter.mp hs
      rcases hE1 c hxc hyc hc s hxs hsc hcs with ⟨hsy, hys⟩ | ⟨hys, hsC⟩
      · exact absurd (hno s hxs hsy hys) hcs
      · rcases hCm' s hxs hys hsC with h | h | h
        · exact absurd h hsc
        · rw [h]; exact Finset.mem_singleton_self _
        · exact absurd (by rw [h]; exact hcc'') hcs
    have := Finset.card_le_card hsub
    rw [Finset.card_singleton] at this
    have := hge2 c hxc
    omega
  -- configuration from an edge `c₁c₃` of `G[C]`
  have hconf : ∀ c1 c2 c3, G.Adj x c1 → G.Adj y c1 →
      (¬ ∃ a, G.Adj x a ∧ a ≠ y ∧ ¬ G.Adj y a ∧ col a = col c1) →
      G.Adj x c2 → G.Adj y c2 → (¬ ∃ a, G.Adj x a ∧ a ≠ y ∧ ¬ G.Adj y a ∧ col a = col c2) →
      G.Adj x c3 → G.Adj y c3 → (¬ ∃ a, G.Adj x a ∧ a ≠ y ∧ ¬ G.Adj y a ∧ col a = col c3) →
      c1 ≠ c2 → c1 ≠ c3 → c2 ≠ c3 →
      (∀ s, G.Adj x s → G.Adj y s →
        (¬ ∃ a, G.Adj x a ∧ a ≠ y ∧ ¬ G.Adj y a ∧ col a = col s) → s = c1 ∨ s = c2 ∨ s = c3) →
      G.Adj c1 c3 → False := by
    intro c1 c2 c3 hx1 hy1 hC1 hx2 hy2 hC2 hx3 hy3 hC3' h12 h13 h23 hCm' h13adj
    obtain ⟨a1, hxa1, ha1y, hya1, hn1⟩ := hAnon c1 c2 c3 hx1 hy1 hC1 hCm' h13adj
    obtain ⟨a3, hxa3, ha3y, hya3, hn3⟩ := hAnon c3 c2 c1 hx3 hy3 hC3'
      (fun s hxs hys hs => by rcases hCm' s hxs hys hs with h | h | h <;> tauto) h13adj.symm
    have ha13 : a1 ≠ a3 := fun h => h13 (hE2 a1 hxa1 ha1y hya1 c1 c3 hx1 hy1 hC1 hx3 hy3 hC3'
      (fun e => hn1 e.symm) (fun e => hn3 (by rw [← h]; exact e.symm)))
    by_cases h12adj : G.Adj c1 c2
    · by_cases h32adj : G.Adj c3 c2
      · -- both end vertices see only `A`: four distinct vertices of `A`
        have hallA : ∀ c, G.Adj x c → G.Adj y c →
            (¬ ∃ a, G.Adj x a ∧ a ≠ y ∧ ¬ G.Adj y a ∧ col a = col c) →
            (∀ s, G.Adj x s → G.Adj y s →
              (¬ ∃ a, G.Adj x a ∧ a ≠ y ∧ ¬ G.Adj y a ∧ col a = col s) → s ≠ c → G.Adj c s) →
            ∃ s1 s2, s1 ≠ s2 ∧ (G.Adj x s1 ∧ s1 ≠ y ∧ ¬ G.Adj y s1 ∧ ¬ G.Adj c s1) ∧
              (G.Adj x s2 ∧ s2 ≠ y ∧ ¬ G.Adj y s2 ∧ ¬ G.Adj c s2) := by
          intro c hxc hyc hc hadjC
          obtain ⟨s1, hs1, s2, hs2, hs12⟩ := Finset.one_lt_card.mp
            (show 1 < (Finset.univ.filter (fun s : Fin n => G.Adj x s ∧ s ≠ c ∧ ¬ G.Adj c s)).card by
              have := hge2 c hxc; omega)
          obtain ⟨_, hx1', hs1c, hcs1⟩ := Finset.mem_filter.mp hs1
          obtain ⟨_, hx2', hs2c, hcs2⟩ := Finset.mem_filter.mp hs2
          refine ⟨s1, s2, hs12, ?_, ?_⟩
          · rcases hE1 c hxc hyc hc s1 hx1' hs1c hcs1 with ⟨hsy, hys⟩ | ⟨hys, hsC⟩
            · exact ⟨hx1', hsy, hys, hcs1⟩
            · exact absurd (hadjC s1 hx1' hys hsC hs1c) hcs1
          · rcases hE1 c hxc hyc hc s2 hx2' hs2c hcs2 with ⟨hsy, hys⟩ | ⟨hys, hsC⟩
            · exact ⟨hx2', hsy, hys, hcs2⟩
            · exact absurd (hadjC s2 hx2' hys hsC hs2c) hcs2
        obtain ⟨s1, s2, hs12, ⟨hxs1, hs1y, hys1, hn1'⟩, ⟨hxs2, hs2y, hys2, hn2'⟩⟩ :=
          hallA c1 hx1 hy1 hC1 (fun s hxs hys hs hsc => by
            rcases hCm' s hxs hys hs with h | h | h
            · exact absurd h hsc
            · rw [h]; exact h12adj
            · rw [h]; exact h13adj)
        obtain ⟨t1, t2, ht12, ⟨hxt1, ht1y, hyt1, hm1⟩, ⟨hxt2, ht2y, hyt2, hm2⟩⟩ :=
          hallA c3 hx3 hy3 hC3' (fun s hxs hys hs hsc => by
            rcases hCm' s hxs hys hs with h | h | h
            · rw [h]; exact h13adj.symm
            · rw [h]; exact h32adj
            · exact absurd h hsc)
        have hst : ∀ s t, G.Adj x s → s ≠ y → ¬ G.Adj y s → ¬ G.Adj c1 s → ¬ G.Adj c3 t →
            s ≠ t ∨ c1 = c3 := by
          intro s t hxs hsy hys hns hnt
          by_cases hst : s = t
          · right
            exact hE2 s hxs hsy hys c1 c3 hx1 hy1 hC1 hx3 hy3 hC3' (fun e => hns e.symm)
              (fun e => hnt (by rw [← hst]; exact e.symm))
          · exact Or.inl hst
        have d11 := (hst s1 t1 hxs1 hs1y hys1 hn1' hm1).resolve_right h13
        have d12 := (hst s1 t2 hxs1 hs1y hys1 hn1' hm2).resolve_right h13
        have d21 := (hst s2 t1 hxs2 hs2y hys2 hn2' hm1).resolve_right h13
        have d22 := (hst s2 t2 hxs2 hs2y hys2 hn2' hm2).resolve_right h13
        have h4 := four_le_card
          (s := Finset.univ.filter (fun s : Fin n => G.Adj x s ∧ s ≠ y ∧ ¬ G.Adj y s))
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxs1, hs1y, hys1⟩)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxs2, hs2y, hys2⟩)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxt1, ht1y, hyt1⟩)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxt2, ht2y, hyt2⟩)
          hs12 d11 d12 d21 d22 ht12
        omega
      · exact hfinish a3 a1 c3 c2 c1 hxa3 ha3y hya3 hxa1 ha1y hya1 (fun h => ha13 h.symm)
          hx3 hy3 hC3' hx2 hy2 hC2 hx1 hy1 hC1 (fun h => h23 h.symm) (fun h => h13 h.symm)
          (fun h => h12 h.symm) (fun h => hn3 h.symm) h32adj (fun h => hn1 h.symm)
    · exact hfinish a1 a3 c1 c2 c3 hxa1 ha1y hya1 hxa3 ha3y hya3 ha13
        hx1 hy1 hC1 hx2 hy2 hC2 hx3 hy3 hC3' h12 h13 h23 (fun h => hn1 h.symm) h12adj
        (fun h => hn3 h.symm)
  -- `G[C]` has an edge (no independent triple)
  rcases hclaw x p q r hxp hxq hxr hpq hqr hpr with h | h | h
  · exact hconf p r q hxp hyp hCp hxr hyr hCr hxq hyq hCq hpr hpq (fun e => hqr e.symm)
      (fun s hxs hys hs => by rcases hCm s hxs hys hs with e | e | e <;> tauto) h
  · exact hconf q p r hxq hyq hCq hxp hyp hCp hxr hyr hCr (fun e => hpq e.symm) hqr hpr
      (fun s hxs hys hs => by rcases hCm s hxs hys hs with e | e | e <;> tauto) h
  · exact hconf p q r hxp hyp hCp hxq hyq hCq hxr hyr hCr hpq hpr hqr hCm h

/-- **Main Theorem (`dc_k8_claw_free_not_10_regular`, Rolek–Song 2017 Claims 2–6, simplified)**:
there is NO `10`-regular claw-free `8`-chromatic double-critical graph without apex vertices. -/
theorem dc_k8_claw_free_not_10_regular {n : ℕ} (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable 7)
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable 6)
    (hno_iso : ∀ v : Fin n, ∃ w : Fin n, G.Adj v w)
    (hno_apex : ∀ u : Fin n, ∃ b : Fin n, b ≠ u ∧ ¬ G.Adj u b)
    (hclaw : ∀ u a b c : Fin n, G.Adj u a → G.Adj u b → G.Adj u c →
      a ≠ b → b ≠ c → a ≠ c → G.Adj a b ∨ G.Adj b c ∨ G.Adj a c)
    (hreg : ∀ u : Fin n, (Finset.univ.filter (fun v : Fin n => G.Adj u v)).card = 10) : False := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    exact hnot (colorable_of_nat G (fun _ => 0) (fun z => z.elim0) (fun z => z.elim0))
  set x : Fin n := ⟨0, hn⟩
  have hge2 : ∀ z, G.Adj x z →
      2 ≤ (Finset.univ.filter (fun s : Fin n => G.Adj x s ∧ s ≠ z ∧ ¬ G.Adj z s)).card := by
    intro z hxz
    obtain ⟨s0, hxs0, hs0z, hzs0⟩ := non_nonempty G hnot hdbl hclaw hreg hno_iso (hno_apex x) hxz
    have hpos : 0 < (Finset.univ.filter (fun s : Fin n => G.Adj x s ∧ s ≠ z ∧ ¬ G.Adj z s)).card :=
      Finset.card_pos.mpr ⟨s0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxs0, hs0z, hzs0⟩⟩
    have hne1 : (Finset.univ.filter (fun s : Fin n => G.Adj x s ∧ s ≠ z ∧ ¬ G.Adj z s)).card ≠ 1 := by
      intro h1
      obtain ⟨s, hs⟩ := Finset.card_eq_one.mp h1
      have hsm : s ∈ Finset.univ.filter (fun s : Fin n => G.Adj x s ∧ s ≠ z ∧ ¬ G.Adj z s) := by
        rw [hs]; simp
      obtain ⟨_, hxs, hsz, hnzs⟩ := Finset.mem_filter.mp hsm
      refine no_non_nbr_deg_one (k := 8) (by norm_num) G hnot hdbl hxs hxz hsz.symm
        (fun h => hnzs h.symm) ?_
      intro w hxw hwz hws
      by_contra hzw
      have : w ∈ Finset.univ.filter (fun s : Fin n => G.Adj x s ∧ s ≠ z ∧ ¬ G.Adj z s) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxw, hwz, hzw⟩
      rw [hs] at this
      exact hws (Finset.mem_singleton.mp this)
    omega
  obtain ⟨y, hxy, h3⟩ := exists_non3 G hnot hdbl hclaw hreg hno_iso hge2
  exact no_non3 G hnot hdbl hclaw hreg hxy h3 hge2

/-- **Corollary (`dc_k8_claw_free_no_apex_deg_9_10_impossible`)**: combined with File #94, there is
NO claw-free `8`-chromatic double-critical graph without apex vertices whose degrees all lie in
`{9, 10}`. Together with `dc_k8_claw_free_no_apex_and_deg_9_10` this closes the `k = 8` claw-free
Double-Critical Graph Conjecture (Rolek–Song 2017, Thm 1.6). -/
theorem dc_k8_claw_free_no_apex_deg_9_10_impossible {n : ℕ} (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable 7)
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable 6)
    (hno_iso : ∀ v : Fin n, ∃ w : Fin n, G.Adj v w)
    (hno_apex : ∀ u : Fin n, ∃ b : Fin n, b ≠ u ∧ ¬ G.Adj u b)
    (hclaw : ∀ u a b c : Fin n, G.Adj u a → G.Adj u b → G.Adj u c →
      a ≠ b → b ≠ c → a ≠ c → G.Adj a b ∨ G.Adj b c ∨ G.Adj a c)
    (hdeg : ∀ u : Fin n, (Finset.univ.filter (fun v : Fin n => G.Adj u v)).card = 9 ∨
      (Finset.univ.filter (fun v : Fin n => G.Adj u v)).card = 10) : False :=
  dc_k8_claw_free_not_10_regular G hnot hdbl hno_iso hno_apex hclaw
    (dc_k8_claw_free_is_10_regular G hnot hdbl hno_iso hno_apex hdeg)

end Erdos628K8ClawFree10Reg
