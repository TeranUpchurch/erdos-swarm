import Mathlib

/-!
# Erdős Problem #628 — All-`k`: neighbours of a degree-`(k + 1)` vertex have degree `≥ k + 4`

For ALL `k ≥ 4` and ALL `n`, in any `k`-chromatic double-critical graph `G` without isolated
vertices: if `deg(x) = k + 1` and `x` is not an apex vertex, then **every neighbour `y` of `x`
has `deg(y) ≥ k + 4`** (Rolek–Song 2017, *Double-critical graph conjecture for claw-free graphs*,
Theorem 1.4(b), lower bound; upgrades File #94's `k + 3`).

Corollaries:
* `dc_no_adj_deg_kp1_le_kp3`: no degree-`(k + 1)` non-apex vertex is adjacent to a vertex of degree
  `k + 1`, `k + 2` or `k + 3` (Rolek–Song Cor. 1.5, all `k ≥ 4`).
* `dc_k8_claw_free_is_10_regular`: as in #94.
* `dc_k9_no_deg_10`: a `9`-chromatic double-critical graph with no apex and all degrees in
  `{10, 11, 12}` (the claw-free range `k + 1 ≤ deg ≤ 2k − 6`) has all degrees in `{11, 12}`.

Proof (refining #94): write `H` for the complement of `G[N(x)]`; `H` is a disjoint union of
isolated vertices and cycles, with `≥ 8` non-isolated vertices.
* `y` isolated in `H`: the colouring of `G − x − y` has two doubled classes `D` and singletons;
  at most two singletons are "bad" (all `H`-neighbours in `D`), and if two are bad then the
  `H`-neighbours of any good singleton stay good (the two bad ones use up every `D`–singleton
  `H`-edge). So `≥ 3` colours of `N(y) \ N[x]` are forced.
* `y` on an `H`-cycle: `≥ 5` forced colours. New ingredient `no_C4_nat` (`H` has no `C_4`, via the
  colouring of `G − x − z`), so a closed set of non-isolated vertices has `≥ 5` elements; and if a
  bad vertex exists, any good vertex propagates goodness to both of its `H`-neighbours.

Not formalized: the paper's "moreover" clause (equality structure); our check found an
unjustified step in its last case.

Pure math, standard Lean 4 axioms only.
-/

open SimpleGraph Finset
open scoped Classical

namespace Erdos628DegKp1NbrsKp4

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

/-- **No `C_4` in the complement of `N(x)`**: if `z ∈ N(x)` misses exactly the adjacent pair
`a, b` of `N(x)`, and `a, b` both miss nothing in `N(x)` except `z` and one common vertex `w`, we
get a contradiction (colour `G - x - z`: the colour of `a` and of `b` must both sit on `w`). -/
lemma no_C4_nat {n k : ℕ} (hk : 2 ≤ k) (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (k - 1))
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable (k - 2))
    {x z a b w : Fin n} (hxz : G.Adj x z) (hxa : G.Adj x a) (hxb : G.Adj x b)
    (haz : a ≠ z) (hbz : b ≠ z) (hza : ¬ G.Adj z a) (hzb : ¬ G.Adj z b) (hab : G.Adj a b)
    (ha_all : ∀ s, G.Adj x s → s ≠ a → s ≠ z → s ≠ w → G.Adj a s)
    (hb_all : ∀ s, G.Adj x s → s ≠ b → s ≠ z → s ≠ w → G.Adj b s) : False := by
  obtain ⟨col, h1, h2⟩ := nat_coloring_of_edge G hdbl hxz
  have hax : a ≠ x := hxa.ne'
  have hbx : b ≠ x := hxb.ne'
  obtain ⟨v, hxv, hzv, hcv⟩ := common_color_nat hk G hnot hxz col h1 h2 (col a) (h1 a hax haz)
  obtain ⟨v', hxv', hzv', hcv'⟩ := common_color_nat hk G hnot hxz col h1 h2 (col b) (h1 b hbx hbz)
  have hvw : v = w := by
    by_contra hvw
    have hva : v ≠ a := fun h => hza (h ▸ hzv)
    exact h2 a v hax haz hxv.ne' hzv.ne' (ha_all v hxv hva hzv.ne' hvw) hcv.symm
  have hv'w : v' = w := by
    by_contra hvw
    have hva : v' ≠ b := fun h => hzb (h ▸ hzv')
    exact h2 b v' hbx hbz hxv'.ne' hzv'.ne' (hb_all v' hxv' hva hzv'.ne' hvw) hcv'.symm
  have : col a = col b := by rw [← hcv, ← hcv', hvw, hv'w]
  exact h2 a b hax haz hbx hbz hab this

/-! ## Part 4 — Main theorem: neighbours of a degree-`(k + 1)` vertex have degree `≥ k + 4` -/

/-- **Main Theorem (`dc_deg_kp1_nbr_deg_ge_kp4`, Rolek–Song 2017 Thm 1.4 / Cor 1.5, all `k ≥ 4`)**:
in a `k`-chromatic double-critical graph without isolated vertices, if `deg(x) = k + 1` and `x`
is not an apex, then **every neighbour `y` of `x` has `deg(y) ≥ k + 4`**. In particular no vertex of
degree `k + 1` is adjacent to a vertex of degree `k + 1` or `k + 2` (no claw-freeness needed). -/
theorem dc_deg_kp1_nbr_deg_ge_kp4 {n k : ℕ} (hk : 4 ≤ k) (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (k - 1))
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable (k - 2))
    (hno_iso : ∀ v : Fin n, ∃ w : Fin n, G.Adj v w)
    {x y : Fin n} (hxy : G.Adj x y)
    (hdx : (Finset.univ.filter (fun z : Fin n => G.Adj x z)).card = k + 1)
    (hnon_apex : ∃ b : Fin n, b ≠ x ∧ ¬ G.Adj x b) :
    k + 4 ≤ (Finset.univ.filter (fun z : Fin n => G.Adj y z)).card := by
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
    have hbad_gen : ∀ d1 d1', d1 ∈ D → d1' ∈ D → d1' ≠ d1 → col d1' = col d1 →
        NS.filter (fun z => z ∉ Good2) ⊆
        ((non d1).filter (fun z => z ∈ S)) ∪ ((non d1').filter (fun z => z ∈ S)) := by
      intro d1 d1' hd1 hd1'D hd1'd1 hcd1'
      obtain ⟨hxd1, hyd1⟩ := ((hmemD d1).mp hd1).1
      obtain ⟨hxd1', hyd1'⟩ := ((hmemD d1').mp hd1'D).1
      have hnadj_d1 : ¬ G.Adj d1 d1' := fun h =>
        h2 d1 d1' hxd1.ne' hyd1.ne' hxd1'.ne' hyd1'.ne' h hcd1'.symm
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
    have hbad := hbad_gen d1 d1' hd1 hd1'D hd1'd1 hcd1'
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
    have hgsub := Finset.card_le_card hgood_sub
    have hGood3 : 3 ≤ Good2.card := by
      by_cases hb1 : (NS.filter (fun z => z ∉ Good2)).card ≤ 1
      · omega
      have hbad2 : (NS.filter (fun z => z ∉ Good2)).card = 2 := by omega
      obtain ⟨g, hg⟩ : (NS.filter (fun z => z ∈ Good2)).Nonempty := Finset.card_pos.mp (by omega)
      have hgG : g ∈ Good2 := (Finset.mem_filter.mp hg).2
      obtain ⟨hgS, s, hsS, hsg, hngs⟩ := Finset.mem_filter.mp hgG
      have hgS' := (hmemS g).mp hgS
      have hsS' := (hmemS s).mp hsS
      have hsG : s ∈ Good2 :=
        Finset.mem_filter.mpr ⟨hsS, g, hgS, hsg.symm, fun h => hngs h.symm⟩
      have hsnon : s ∈ non g := (hnon g s).mpr ⟨hsS'.1.1, hsg, hngs⟩
      have hc2g := hcard2 g hgS'.1.1 ⟨s, hsnon⟩
      obtain ⟨p, hp, hps⟩ := Finset.exists_mem_ne (by omega : 1 < (non g).card) s
      obtain ⟨hxp, hpg, hngp⟩ := (hnon g p).mp hp
      have hpy : p ≠ y := fun h => hngp (h ▸ hgS'.1.2.symm)
      have hpcn : p ∈ cn := (hmemcn p).mpr ⟨hxp, hall_y p hxp hpy⟩
      by_cases hpS : p ∈ S
      · have hpG : p ∈ Good2 :=
          Finset.mem_filter.mpr ⟨hpS, g, hgS, hpg.symm, fun h => hngp h.symm⟩
        exact three_le_card hgG hsG hpG hsg.symm hpg.symm hps.symm
      · have hpD : p ∈ D := by
          by_contra hpD
          apply hpS
          rw [hS]; rw [hD] at hpD
          exact Finset.mem_filter.mpr ⟨hpcn, fun h => hpD (Finset.mem_filter.mpr ⟨hpcn, h⟩)⟩
        obtain ⟨⟨hxp', hyp'⟩, p', hxp'', hyp'', hp'p, hcp'⟩ := (hmemD p).mp hpD
        have hp'D : p' ∈ D :=
          (hmemD p').mpr ⟨⟨hxp'', hyp''⟩, p, hxp', hyp', hp'p.symm, hcp'.symm⟩
        have hnpp' : ¬ G.Adj p p' := fun h =>
          h2 p p' hxp'.ne' hyp'.ne' hxp''.ne' hyp''.ne' h hcp'.symm
        have hA := hle1 p p' hxp' ((hnon p p').mpr ⟨hxp'', hp'p, hnpp'⟩) (fun h => hSD p' h hp'D)
        have hB := hle1 p' p hxp'' ((hnon p' p).mpr ⟨hxp', hp'p.symm, fun h => hnpp' h.symm⟩)
          (fun h => hSD p h hpD)
        have hsubAB := hbad_gen p p' hpD hp'D hp'p hcp'
        have hgA : g ∈ (non p).filter (fun z => z ∈ S) :=
          Finset.mem_filter.mpr ⟨(hnon p g).mpr ⟨hgS'.1.1, hpg.symm, fun h => hngp h.symm⟩, hgS⟩
        have heqAB : NS.filter (fun z => z ∉ Good2) =
            ((non p).filter (fun z => z ∈ S)) ∪ ((non p').filter (fun z => z ∈ S)) :=
          Finset.eq_of_subset_of_card_le hsubAB ((Finset.card_union_le _ _).trans (by omega))
        have hgbad : g ∈ NS.filter (fun z => z ∉ Good2) := by
          rw [heqAB]; exact Finset.mem_union_left _ hgA
        exact absurd hgG (Finset.mem_filter.mp hgbad).2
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
    have hGood5 : 5 ≤ Good.card := by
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
        have hbad_nz : ∀ z ∈ T, z ∉ Good → va ∈ non z ∧ vb ∈ non z := by
          intro z hzT hzG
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
          have hsub : non z ⊆ {va, vb} := fun s hs => by
            rcases hall_nz s hs with h | h <;> simp [h]
          have heq : non z = {va, vb} :=
            Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hva_vb, hc2])
          exact ⟨by rw [heq]; simp, by rw [heq]; simp⟩
        have hbadT : T.filter (fun z => z ∉ Good) ⊆ (non va).erase a := by
          intro z hz
          obtain ⟨hzT, hzG⟩ := Finset.mem_filter.mp hz
          obtain ⟨⟨⟨hxz, hyz⟩, _⟩, hzva, _⟩ := (hmemT z).mp hzT
          obtain ⟨_, _, hnzva⟩ := (hnon z va).mp (hbad_nz z hzT hzG).1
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
        by_cases hb0 : (T.filter (fun z => z ∉ Good)).card = 0
        · omega
        obtain ⟨u, hu⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hb0)
        obtain ⟨huT, huG⟩ := Finset.mem_filter.mp hu
        obtain ⟨hvau, hvbu⟩ := hbad_nz u huT huG
        obtain ⟨⟨⟨hxu, hyu⟩, _⟩, huva, huvb⟩ := (hmemT u).mp huT
        obtain ⟨g, hg⟩ : (T.filter (fun z => z ∈ Good)).Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨hgT, hgG⟩ := Finset.mem_filter.mp hg
        obtain ⟨⟨⟨hxg, hyg⟩, hneg⟩, hgva, hgvb⟩ := (hmemT g).mp hgT
        obtain ⟨_, s, hxs, hys, hsg, hsa, hsb, hngs⟩ := (hmemGood g).mp hgG
        have hsva : s ≠ va := fun h => hsa (h ▸ hcva)
        have hsvb : s ≠ vb := fun h => hsb (h ▸ hcvb)
        have hgnon_s : g ∈ non s := (hnon s g).mpr ⟨hxg, hsg.symm, fun h => hngs h.symm⟩
        have hsT : s ∈ T := (hmemT s).mpr ⟨⟨⟨hxs, hys⟩, ⟨g, hgnon_s⟩⟩, hsva, hsvb⟩
        have hga := hcol_ne_a g hxg hyg hgva
        have hgb := hcol_ne_b g hxg hyg hgvb
        have hsG : s ∈ Good := (hmemGood s).mpr
          ⟨⟨hxs, hys⟩, g, hxg, hyg, hsg.symm, hga, hgb, fun h => hngs h.symm⟩
        have hc2g := hcard2 g hxg hneg
        obtain ⟨p, hp, hps⟩ := Finset.exists_mem_ne (by omega : 1 < (non g).card) s
        obtain ⟨hxp, hpg, hngp⟩ := (hnon g p).mp hp
        obtain ⟨hag, hbg⟩ := hz_ab g hxg hyg hgva hgvb
        have hpy : p ≠ y := fun h => hngp (h ▸ hyg.symm)
        have hyp : G.Adj y p := by
          rcases hsplit p hxp hpy with h | h | h
          · exact h
          · exact absurd (h ▸ hag.symm) hngp
          · exact absurd (h ▸ hbg.symm) hngp
        have hgu : g ≠ u := fun h => huG (h ▸ hgG)
        have hpva : p ≠ va := by
          intro h
          rw [h] at hngp
          have e1 : g ∈ non va := (hnon va g).mpr ⟨hxg, hgva, fun h' => hngp h'.symm⟩
          have e2 : a ∈ non va := (hnon va a).mpr ⟨hxa, hva_a.symm, fun h' => hnava h'.symm⟩
          obtain ⟨_, _, hnuva⟩ := (hnon u va).mp hvau
          have e3 : u ∈ non va := (hnon va u).mpr ⟨hxu, huva, fun h' => hnuva h'.symm⟩
          have := three_le_card e1 e2 e3 (fun h' => ha.2.2 (h' ▸ hyg)) hgu
            (fun h' => ha.2.2 (h' ▸ hyu))
          have := hle2 va hxva; omega
        have hpvb : p ≠ vb := by
          intro h
          rw [h] at hngp
          have e1 : g ∈ non vb := (hnon vb g).mpr ⟨hxg, hgvb, fun h' => hngp h'.symm⟩
          have e2 : b ∈ non vb := (hnon vb b).mpr ⟨hxb, hvb_b.symm, fun h' => hnbvb h'.symm⟩
          obtain ⟨_, _, hnuvb⟩ := (hnon u vb).mp hvbu
          have e3 : u ∈ non vb := (hnon vb u).mpr ⟨hxu, huvb, fun h' => hnuvb h'.symm⟩
          have := three_le_card e1 e2 e3 (fun h' => hb.2.2 (h' ▸ hyg)) hgu
            (fun h' => hb.2.2 (h' ▸ hyu))
          have := hle2 vb hxvb; omega
        have hpT : p ∈ T := (hmemT p).mpr
          ⟨⟨⟨hxp, hyp⟩, ⟨g, (hnon p g).mpr ⟨hxg, hpg.symm, fun h => hngp h.symm⟩⟩⟩, hpva, hpvb⟩
        have hpG : p ∈ Good := (hmemGood p).mpr
          ⟨⟨hxp, hyp⟩, g, hxg, hyg, hpg.symm, hga, hgb, fun h => hngp h.symm⟩
        have h3 : 3 ≤ (T.filter (fun z => z ∈ Good)).card :=
          three_le_card (Finset.mem_filter.mpr ⟨hgT, hgG⟩) (Finset.mem_filter.mpr ⟨hsT, hsG⟩)
            (Finset.mem_filter.mpr ⟨hpT, hpG⟩) hsg.symm hpg.symm hps.symm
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
        have hT5 : 5 ≤ T.card := by
          by_contra hlt
          rcases (by omega : T.card = 3 ∨ T.card = 4) with hT3' | hT4'
          ·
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
          · obtain ⟨p, hpT⟩ : T.Nonempty := Finset.card_pos.mp (by omega)
            obtain ⟨⟨⟨hxp, _⟩, hnep⟩, _, _⟩ := (hmemT p).mp hpT
            have hc2p := hcard2 p hxp hnep
            obtain ⟨a', b', hab', hnp⟩ := Finset.card_eq_two.mp hc2p
            have ha'n : a' ∈ non p := by rw [hnp]; simp
            have hb'n : b' ∈ non p := by rw [hnp]; simp
            obtain ⟨hxa', ha'p, hnpa'⟩ := (hnon p a').mp ha'n
            obtain ⟨hxb', hb'p, hnpb'⟩ := (hnon p b').mp hb'n
            have ha'b' : G.Adj a' b' := by
              by_contra h
              exact htriple p a' b' hxp hxa' hxb' ha'p.symm hb'p.symm hab' hnpa' hnpb' h
            have ha'T := hnonT p hpT a' ha'n
            have hb'T := hnonT p hpT b' hb'n
            have hm1 : a' ∈ T.erase p := Finset.mem_erase.mpr ⟨ha'p, ha'T⟩
            have hm2 : b' ∈ (T.erase p).erase a' :=
              Finset.mem_erase.mpr ⟨fun h => hab' h.symm, Finset.mem_erase.mpr ⟨hb'p, hb'T⟩⟩
            have hcr : (((T.erase p).erase a').erase b').card = 1 := by
              rw [Finset.card_erase_of_mem hm2, Finset.card_erase_of_mem hm1,
                Finset.card_erase_of_mem hpT, hT4']
            obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hcr
            have honly : ∀ t ∈ T, t ≠ p → t ≠ a' → t ≠ b' → t = w := by
              intro t ht e1 e2 e3
              have : t ∈ ((T.erase p).erase a').erase b' :=
                Finset.mem_erase.mpr ⟨e3, Finset.mem_erase.mpr ⟨e2, Finset.mem_erase.mpr ⟨e1, ht⟩⟩⟩
              rw [hw] at this
              exact Finset.mem_singleton.mp this
            refine no_C4_nat (by omega) G hnot hdbl (x := x) (z := p) (a := a') (b := b') (w := w)
              hxp hxa' hxb' ha'p hb'p hnpa' hnpb' ha'b' ?_ ?_
            · intro t hxt hta htp htw
              by_contra hat
              have htn : t ∈ non a' := (hnon a' t).mpr ⟨hxt, hta, hat⟩
              have htT := hnonT a' ha'T t htn
              have htb : t ≠ b' := fun h => hat (h ▸ ha'b')
              exact htw (honly t htT htp hta htb)
            · intro t hxt htb htp htw
              by_contra hbt
              have htn : t ∈ non b' := (hnon b' t).mpr ⟨hxt, htb, hbt⟩
              have htT := hnonT b' hb'T t htn
              have hta : t ≠ a' := fun h => hbt (h ▸ ha'b'.symm)
              exact htw (honly t htT htp hta htb)
        exact hT5.trans (Finset.card_le_card hTGood)
    omega

/-! ## Part 5 — Corollaries -/

/-- **Corollary 1 (`dc_no_adj_deg_kp1_le_kp3`, Rolek–Song Cor. 1.5)**: no degree-`(k + 1)` non-apex
vertex is adjacent to a vertex of degree `k + 1`, `k + 2` or `k + 3` (all `k ≥ 4`, all `n`). -/
theorem dc_no_adj_deg_kp1_le_kp3 {n k : ℕ} (hk : 4 ≤ k) (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (k - 1))
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable (k - 2))
    (hno_iso : ∀ v : Fin n, ∃ w : Fin n, G.Adj v w)
    {x y : Fin n} (hxy : G.Adj x y)
    (hdx : (Finset.univ.filter (fun z : Fin n => G.Adj x z)).card = k + 1)
    (hnon_apex : ∃ b : Fin n, b ≠ x ∧ ¬ G.Adj x b)
    (hdy : (Finset.univ.filter (fun z : Fin n => G.Adj y z)).card ≤ k + 3) : False := by
  have := dc_deg_kp1_nbr_deg_ge_kp4 hk G hnot hdbl hno_iso hxy hdx hnon_apex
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
    have h := dc_deg_kp1_nbr_deg_ge_kp4 (k := 8) (by omega) G hnot hdbl hno_iso huy h9 (hno_apex u)
    rcases hdeg y with h | h <;> omega
  · exact h10

/-- **Corollary 3 (`dc_k9_no_deg_10`)**: a `9`-chromatic double-critical graph without isolated
vertices, with no apex vertex and all degrees in `{10, 11, 12}` (the claw-free degree window
`k + 1 ≤ deg ≤ 2k − 6` at `k = 9`), has **all degrees in `{11, 12}`**. -/
theorem dc_k9_no_deg_10 {n : ℕ} (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable 8)
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable 7)
    (hno_iso : ∀ v : Fin n, ∃ w : Fin n, G.Adj v w)
    (hno_apex : ∀ u : Fin n, ∃ b : Fin n, b ≠ u ∧ ¬ G.Adj u b)
    (hdeg : ∀ u : Fin n, 10 ≤ (Finset.univ.filter (fun v : Fin n => G.Adj u v)).card ∧
      (Finset.univ.filter (fun v : Fin n => G.Adj u v)).card ≤ 12) :
    ∀ u : Fin n, (Finset.univ.filter (fun v : Fin n => G.Adj u v)).card = 11 ∨
      (Finset.univ.filter (fun v : Fin n => G.Adj u v)).card = 12 := by
  intro u
  rcases (by have := hdeg u; omega :
      (Finset.univ.filter (fun v : Fin n => G.Adj u v)).card = 10 ∨
      (Finset.univ.filter (fun v : Fin n => G.Adj u v)).card = 11 ∨
      (Finset.univ.filter (fun v : Fin n => G.Adj u v)).card = 12) with h10 | h | h
  · exfalso
    obtain ⟨y, huy⟩ := hno_iso u
    have h := dc_deg_kp1_nbr_deg_ge_kp4 (k := 9) (by omega) G hnot hdbl hno_iso huy h10 (hno_apex u)
    have := (hdeg y).2
    omega
  · exact Or.inl h
  · exact Or.inr h

end Erdos628DegKp1NbrsKp4
