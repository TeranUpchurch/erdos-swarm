import Mathlib

/-!
# Erdős Problem #628 — All-`k` (`k ≥ 4`) No Adjacent Degree-`(k + 1)` Non-Apex Theorem

Proves for ALL `k ≥ 4` and ALL `n ∈ ℕ` (with NO claw-free assumption!) that in ANY
`k`-chromatic double-critical graph `G`, NO TWO ADJACENT vertices `u, v` can both have
degree `k + 1` unless `v` is a local apex of `N(u)` (Rolek–Song 2017 general-`k` theorem,
simultaneously generalizing `dc_k7_no_adj_deg8` and `dc_k8_no_adj_K9_minus_C9` to ALL `k ≥ 4`!).

Pure-math, standard Lean 4 axioms only.
-/

open SimpleGraph Finset
open scoped Classical

namespace Erdos628DeltaKPlus1

open SimpleGraph
open scoped Classical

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

/-- **Theorem 4 (`no_non_nbr_C4`)**:
In ANY `k`-chromatic double-critical graph (`k ≥ 2`), `H̄` cannot contain a `C_4` component
`(a - b - c - d - a)` in `N(u)` (i.e. `a` is non-adjacent to `b, d`, `b` is adjacent to `d`,
and both `b` and `d` are adjacent to every vertex of `N(u) \ {a, b, c, d}`). -/
theorem no_non_nbr_C4 {n k : ℕ} (hk : 2 ≤ k) (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (k - 1))
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable (k - 2))
    {u a b c d : Fin n}
    (hua : G.Adj u a) (hub : G.Adj u b) (hud : G.Adj u d)
    (hba : b ≠ a) (hda : d ≠ a) (hbd : G.Adj b d)
    (hnab : ¬ G.Adj a b) (hnad : ¬ G.Adj a d)
    (hb_all : ∀ z : Fin n, G.Adj u z → z ≠ a → z ≠ b → z ≠ c → z ≠ d → G.Adj b z)
    (hd_all : ∀ z : Fin n, G.Adj u z → z ≠ a → z ≠ b → z ≠ c → z ≠ d → G.Adj d z) : False := by
  obtain ⟨col⟩ := hdbl hua
  have hb_in : b ∈ ({u, a} : Set (Fin n))ᶜ := by simp [hub.ne.symm, hba]
  have hd_in : d ∈ ({u, a} : Set (Fin n))ᶜ := by simp [hud.ne.symm, hda]
  -- Every common neighbor of `u` and `a` other than `c` is adjacent to BOTH `b` and `d`.
  have hcb : ∀ z : Fin n, ∀ hz : z ∈ ({u, a} : Set (Fin n))ᶜ,
      G.Adj u z → G.Adj a z → col ⟨z, hz⟩ = col ⟨b, hb_in⟩ → z = c := by
    intro z hz huz haz hcol
    by_contra hzc
    have hza : z ≠ a := haz.ne.symm
    have hzb : z ≠ b := fun h => hnab (h ▸ haz)
    have hzd : z ≠ d := fun h => hnad (h ▸ haz)
    exact col.valid (show (G.induce ({u, a} : Set (Fin n))ᶜ).Adj ⟨b, hb_in⟩ ⟨z, hz⟩ from
      hb_all z huz hza hzb hzc hzd) hcol.symm
  have hcd : ∀ z : Fin n, ∀ hz : z ∈ ({u, a} : Set (Fin n))ᶜ,
      G.Adj u z → G.Adj a z → col ⟨z, hz⟩ = col ⟨d, hd_in⟩ → z = c := by
    intro z hz huz haz hcol
    by_contra hzc
    have hza : z ≠ a := haz.ne.symm
    have hzb : z ≠ b := fun h => hnab (h ▸ haz)
    have hzd : z ≠ d := fun h => hnad (h ▸ haz)
    exact col.valid (show (G.induce ({u, a} : Set (Fin n))ᶜ).Adj ⟨d, hd_in⟩ ⟨z, hz⟩ from
      hd_all z huz hza hzb hzc hzd) hcol.symm
  obtain ⟨z₁, hz₁, huz₁, haz₁, hcz₁⟩ := common_color_in_every_col hk G hnot hua col (col ⟨b, hb_in⟩)
  obtain ⟨z₂, hz₂, huz₂, haz₂, hcz₂⟩ := common_color_in_every_col hk G hnot hua col (col ⟨d, hd_in⟩)
  have hz1c : z₁ = c := hcb z₁ hz₁ huz₁ haz₁ hcz₁
  have hz2c : z₂ = c := hcd z₂ hz₂ huz₂ haz₂ hcz₂
  have heq_bd : col ⟨b, hb_in⟩ = col ⟨d, hd_in⟩ := by
    have hsub : (⟨z₁, hz₁⟩ : ↥(({u, a} : Set (Fin n))ᶜ)) = ⟨z₂, hz₂⟩ :=
      Subtype.ext (hz1c.trans hz2c.symm)
    exact hcz₁.symm.trans ((congrArg col hsub).trans hcz₂)
  exact col.valid (show (G.induce ({u, a} : Set (Fin n))ᶜ).Adj ⟨b, hb_in⟩ ⟨d, hd_in⟩ from hbd) heq_bd

/-- **Theorem 5 (`no_outside_hits_cycle_arc`)**:
For ALL `k ≥ 5` and ALL `n ∈ ℕ`, if `u` has degree `k + 1` with neighborhood `H = G[N(u)] ≅ K_{k+1} - C_{k+1}`
(vertices `e 0, ..., e k` with `e 1` non-adjacent only to `e 0, e 2` and `e 0` adjacent to `e 3, ..., e (k - 1)`),
then NO outside vertex `b ∉ N[u]` can be adjacent to `{e 0} ∪ {e 3, ..., e (k - 1)}`!
(Immediately rules out adjacent degree-`(k + 1)` vertices with `H̄ ≅ C_{k+1}` for ALL `k ≥ 7`!) -/
theorem no_outside_hits_cycle_arc {n k : ℕ} (hk : 5 ≤ k) (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (k - 1))
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable (k - 2))
    {u b : Fin n} (hbu : b ≠ u) (hnub : ¬ G.Adj u b)
    (e : Fin (k + 1) → Fin n) (he_inj : Function.Injective e)
    (he_nbr : ∀ i : Fin (k + 1), G.Adj u (e i))
    (he_cover : ∀ z : Fin n, G.Adj u z → ∃ i : Fin (k + 1), e i = z)
    (h1_non0 : ¬ G.Adj (e ⟨1, by omega⟩) (e ⟨0, by omega⟩))
    (h1_non2 : ¬ G.Adj (e ⟨1, by omega⟩) (e ⟨2, by omega⟩))
    (h0_adj : ∀ i : Fin (k + 1), 3 ≤ i.val → i.val ≤ k - 1 → G.Adj (e ⟨0, by omega⟩) (e i))
    (hb0 : G.Adj b (e ⟨0, by omega⟩))
    (hb_arc : ∀ i : Fin (k + 1), 3 ≤ i.val → i.val ≤ k - 1 → G.Adj b (e i)) : False := by
  have hu1 : G.Adj u (e ⟨1, by omega⟩) := he_nbr ⟨1, by omega⟩
  obtain ⟨col⟩ := hdbl hu1
  have h0_ne_1 : e ⟨0, by omega⟩ ≠ e ⟨1, by omega⟩ := fun h => by
    have h01 := congrArg Fin.val (he_inj h)
    simp at h01
  have h0_in : e ⟨0, by omega⟩ ∈ ({u, e ⟨1, by omega⟩} : Set (Fin n))ᶜ := by
    intro h
    rcases h with h | h
    · exact (he_nbr ⟨0, by omega⟩).ne.symm h
    · exact h0_ne_1 h
  have hb_in : b ∈ ({u, e ⟨1, by omega⟩} : Set (Fin n))ᶜ := by
    intro h
    rcases h with h | h
    · exact hbu h
    · exact hnub (h ▸ hu1)
  -- Helper: any common neighbor `z` of `u` and `e 1` is `e i` with `3 ≤ i.val`.
  have hcn_ge3 : ∀ z : Fin n, G.Adj u z → G.Adj (e ⟨1, by omega⟩) z →
      ∃ i : Fin (k + 1), e i = z ∧ 3 ≤ i.val := by
    intro z huz h1z
    obtain ⟨i, rfl⟩ := he_cover z huz
    refine ⟨i, rfl, ?_⟩
    by_contra hlt
    have hi : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
    rcases hi with h0 | h1 | h2
    · have : i = ⟨0, by omega⟩ := Fin.ext h0; rw [this] at h1z; exact h1_non0 h1z
    · have : i = ⟨1, by omega⟩ := Fin.ext h1; rw [this] at h1z; exact h1z.ne rfl
    · have : i = ⟨2, by omega⟩ := Fin.ext h2; rw [this] at h1z; exact h1_non2 h1z
  -- In `G - {u, e 1}`, `col (e 0)` appears on some common neighbor `e i` (`i ≥ 3`), forcing `i = k`!
  obtain ⟨z₀, hz₀, huz₀, h1z₀, hcz₀⟩ :=
    common_color_in_every_col (by omega) G hnot hu1 col (col ⟨e ⟨0, by omega⟩, h0_in⟩)
  obtain ⟨i₀, rfl, hi₀_ge3⟩ := hcn_ge3 z₀ huz₀ h1z₀
  have hi₀_eq_k : i₀.val = k := by
    by_contra hnek
    have hle : i₀.val ≤ k - 1 := by have := i₀.isLt; omega
    exact col.valid (show (G.induce ({u, e ⟨1, by omega⟩} : Set (Fin n))ᶜ).Adj
      ⟨e ⟨0, by omega⟩, h0_in⟩ ⟨e i₀, hz₀⟩ from h0_adj i₀ hi₀_ge3 hle) hcz₀.symm
  -- Likewise `col b` appears on some common neighbor `e i₁` (`i₁ ≥ 3`), forcing `i₁ = k`, hence `col b = col (e 0)`!
  obtain ⟨z₁, hz₁, huz₁, h1z₁, hcz₁⟩ :=
    common_color_in_every_col (by omega) G hnot hu1 col (col ⟨b, hb_in⟩)
  obtain ⟨i₁, rfl, hi₁_ge3⟩ := hcn_ge3 z₁ huz₁ h1z₁
  have hi₁_eq_k : i₁.val = k := by
    by_contra hnek
    have hle : i₁.val ≤ k - 1 := by have := i₁.isLt; omega
    exact col.valid (show (G.induce ({u, e ⟨1, by omega⟩} : Set (Fin n))ᶜ).Adj
      ⟨b, hb_in⟩ ⟨e i₁, hz₁⟩ from hb_arc i₁ hi₁_ge3 hle) hcz₁.symm
  have hsub : (⟨e i₁, hz₁⟩ : ↥(({u, e ⟨1, by omega⟩} : Set (Fin n))ᶜ)) = ⟨e i₀, hz₀⟩ :=
    Subtype.ext (congrArg e (Fin.ext (hi₁_eq_k.trans hi₀_eq_k.symm)))
  have hcb0 : col ⟨b, hb_in⟩ = col ⟨e ⟨0, by omega⟩, h0_in⟩ :=
    hcz₁.symm.trans ((congrArg col hsub).trans hcz₀)
  exact col.valid (show (G.induce ({u, e ⟨1, by omega⟩} : Set (Fin n))ᶜ).Adj
    ⟨b, hb_in⟩ ⟨e ⟨0, by omega⟩, h0_in⟩ from hb0) hcb0

end Erdos628DeltaKPlus1


namespace Erdos628DCAllKNoAdjDegKp1

open SimpleGraph Finset
open scoped Classical

/-- **ALL-`k` BREAKTHROUGH THEOREM (`dc_all_k_no_adj_deg_kp1_non_apex`)**:
For ALL `k ≥ 4` and ALL `n ∈ ℕ` (with NO claw-free assumption!), in ANY `k`-chromatic
double-critical graph `G`, NO TWO ADJACENT vertices `u, v` can both have degree `k + 1`
unless `v` is a local apex of `N(u)` (which is already impossible for `k ≤ 7`, and makes
`u, v` true twins at `k ≥ 8`)!

Pure-algebraic 8-step proof using ONLY `Erdos628DeltaKPlus1` (`non_nbr_deg_le_two`,
`no_non_nbr_deg_one`, `no_non_nbr_C3`, `no_non_nbr_C4`, `common_color_in_every_col`) —
simultaneously generalizing `dc_k7_no_adj_deg8` and `dc_k8_no_adj_K9_minus_C9` to ALL `k ≥ 4`! -/
theorem dc_all_k_no_adj_deg_kp1_non_apex {n k : ℕ} (hk : 4 ≤ k) (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (k - 1))
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable (k - 2))
    {u v : Fin n} (huv : G.Adj u v)
    (hdu : (Finset.univ.filter (fun z : Fin n => G.Adj u z)).card = k + 1)
    (hdv : (Finset.univ.filter (fun z : Fin n => G.Adj v z)).card = k + 1)
    (hv_not_apex : ∃ x : Fin n, G.Adj u x ∧ x ≠ v ∧ ¬ G.Adj v x) :
    False := by
  -- Helper: any non-apex `w ∈ N(p)` of a degree-`(k+1)` vertex `p` has EXACTLY 2 non-neighbors in `N(p) \ {w}`!
  have hnon_eq2 : ∀ {p w : Fin n},
      (Finset.univ.filter (fun z : Fin n => G.Adj p z)).card = k + 1 →
      G.Adj p w →
      (∃ x : Fin n, G.Adj p x ∧ x ≠ w ∧ ¬ G.Adj w x) →
      (Finset.univ.filter (fun z : Fin n => G.Adj p z ∧ z ≠ w ∧ ¬ G.Adj w z)).card = 2 := by
    intro p w hdp hpw ⟨x0, hpx0, hx0w, hnwx0⟩
    let non := Finset.univ.filter (fun z : Fin n => G.Adj p z ∧ z ≠ w ∧ ¬ G.Adj w z)
    have hle2 : non.card ≤ 2 :=
      Erdos628DeltaKPlus1.non_nbr_deg_le_two (by omega) G hnot hdbl hdp hpw
    have hge1 : 1 ≤ non.card :=
      Finset.card_pos.mpr ⟨x0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpx0, hx0w, hnwx0⟩⟩
    have hne1 : non.card ≠ 1 := by
      intro h1
      obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp h1
      have hx_mem : x ∈ non := by rw [hx_eq]; simp
      obtain ⟨hpx, hxw, hnwx⟩ := (Finset.mem_filter.mp hx_mem).2
      exact Erdos628DeltaKPlus1.no_non_nbr_deg_one (by omega) G hnot hdbl hpx hpw hxw.symm
        (fun h => hnwx h.symm)
        (fun z hpz hzw hzx => by
          by_contra hnwz
          have hz_mem : z ∈ non := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpz, hzw, hnwz⟩
          rw [hx_eq, Finset.mem_singleton] at hz_mem
          exact hzx hz_mem)
    show non.card = 2; omega
  let nonVu := Finset.univ.filter (fun z : Fin n => G.Adj u z ∧ z ≠ v ∧ ¬ G.Adj v z)
  have hnonVu_card : nonVu.card = 2 := hnon_eq2 hdu huv hv_not_apex
  obtain ⟨x1, x2, hx12, hnonVu_eq⟩ := Finset.card_eq_two.mp hnonVu_card
  have hcn_card : (Finset.univ.filter (fun z : Fin n => G.Adj u z ∧ G.Adj v z)).card = k - 2 := by
    let Nu := Finset.univ.filter (fun z : Fin n => G.Adj u z)
    let cn := Finset.univ.filter (fun z : Fin n => G.Adj u z ∧ G.Adj v z)
    have hpart : Nu = insert v (cn ∪ nonVu) := by
      ext z; simp only [Nu, cn, nonVu, Finset.mem_insert, Finset.mem_union, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · intro huz
        by_cases hzv : z = v
        · exact Or.inl hzv
        · by_cases hvz : G.Adj v z
          · exact Or.inr (Or.inl ⟨huz, hvz⟩)
          · exact Or.inr (Or.inr ⟨huz, hzv, hvz⟩)
      · rintro (rfl | ⟨huz, _⟩ | ⟨huz, _, _⟩)
        · exact huv
        · exact huz
        · exact huz
    have hv_not : v ∉ cn ∪ nonVu := by
      simp only [cn, nonVu, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      rintro (⟨_, hvv⟩ | ⟨_, hvv, _⟩)
      · exact hvv.ne rfl
      · exact hvv rfl
    have hdisj : Disjoint cn nonVu := by
      rw [Finset.disjoint_left]; intro z h1 h2
      exact (Finset.mem_filter.mp h2).2.2.2 (Finset.mem_filter.mp h1).2.2
    have hcard : Nu.card = 1 + (cn.card + nonVu.card) := by
      rw [hpart, Finset.card_insert_of_notMem hv_not, Finset.card_union_of_disjoint hdisj]; omega
    have hNu_card : Nu.card = k + 1 := hdu
    show cn.card = k - 2; omega
  let nonUv := Finset.univ.filter (fun z : Fin n => G.Adj v z ∧ z ≠ u ∧ ¬ G.Adj u z)
  have hnonUv_card : nonUv.card = 2 := by
    let Nv := Finset.univ.filter (fun z : Fin n => G.Adj v z)
    let cn := Finset.univ.filter (fun z : Fin n => G.Adj u z ∧ G.Adj v z)
    have hpart : Nv = insert u (cn ∪ nonUv) := by
      ext z; simp only [Nv, cn, nonUv, Finset.mem_insert, Finset.mem_union, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · intro hvz
        by_cases hzu : z = u
        · exact Or.inl hzu
        · by_cases huz : G.Adj u z
          · exact Or.inr (Or.inl ⟨huz, hvz⟩)
          · exact Or.inr (Or.inr ⟨hvz, hzu, huz⟩)
      · rintro (rfl | ⟨_, hvz⟩ | ⟨hvz, _, _⟩)
        · exact huv.symm
        · exact hvz
        · exact hvz
    have hu_not : u ∉ cn ∪ nonUv := by
      simp only [cn, nonUv, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      rintro (⟨huu, _⟩ | ⟨_, huu, _⟩)
      · exact huu.ne rfl
      · exact huu rfl
    have hdisj : Disjoint cn nonUv := by
      rw [Finset.disjoint_left]; intro z h1 h2
      exact (Finset.mem_filter.mp h2).2.2.2 (Finset.mem_filter.mp h1).2.1
    have hcard : Nv.card = 1 + (cn.card + nonUv.card) := by
      rw [hpart, Finset.card_insert_of_notMem hu_not, Finset.card_union_of_disjoint hdisj]; omega
    have hNv_card : Nv.card = k + 1 := hdv
    have hcn_c : cn.card = k - 2 := hcn_card
    show nonUv.card = 2; omega
  obtain ⟨b1, b2, hb12, hnonUv_eq⟩ := Finset.card_eq_two.mp hnonUv_card
  have hb1_mem : b1 ∈ nonUv := by rw [hnonUv_eq]; simp
  have hb2_mem : b2 ∈ nonUv := by rw [hnonUv_eq]; simp
  obtain ⟨hvb1, hb1u, hnub1⟩ := (Finset.mem_filter.mp hb1_mem).2
  obtain ⟨hvb2, hb2u, hnub2⟩ := (Finset.mem_filter.mp hb2_mem).2
  -- Step 3: `G.Adj b1 b2` (by `no_non_nbr_C3` at `v` on `u, b1, b2`!)
  have hb1b2 : G.Adj b1 b2 := by
    by_contra hnb12
    exact Erdos628DeltaKPlus1.no_non_nbr_C3 (by omega) G hnot hdbl hvb1 huv.symm hb1u.symm
      (fun h => hnub1 h.symm) hnb12
      (fun z hvz hzb1 hzu hzb2 => by
        by_contra hnuz
        have hz_mem : z ∈ nonUv := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvz, hzu, hnuz⟩
        rw [hnonUv_eq, Finset.mem_insert, Finset.mem_singleton] at hz_mem
        rcases hz_mem with rfl | rfl
        · exact hzb1 rfl
        · exact hzb2 rfl)
  -- Step 4: Inside `N(v)`, `b1` has exactly 2 non-neighbors: `u` and a unique `y ∈ N(u) ∩ N(v)`!
  let nonB1v := Finset.univ.filter (fun z : Fin n => G.Adj v z ∧ z ≠ b1 ∧ ¬ G.Adj b1 z)
  have hnonB1v_card : nonB1v.card = 2 :=
    hnon_eq2 hdv hvb1 ⟨u, huv.symm, hb1u.symm, fun h => hnub1 h.symm⟩
  have hu_in_B1v : u ∈ nonB1v :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv.symm, hb1u.symm, fun h => hnub1 h.symm⟩
  have herase_B1v : (nonB1v.erase u).card = 1 := by
    rw [Finset.card_erase_of_mem hu_in_B1v, hnonB1v_card]
  obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.mp herase_B1v
  have hy_mem : y ∈ nonB1v.erase u := by rw [hy_eq]; simp
  have hyu : y ≠ u := (Finset.mem_erase.mp hy_mem).1
  obtain ⟨hvy, hyb1, hnb1y⟩ := (Finset.mem_filter.mp (Finset.mem_erase.mp hy_mem).2).2
  have hyb2 : y ≠ b2 := fun h => hnb1y (h ▸ hb1b2)
  have huy : G.Adj u y := by
    by_contra hnuy
    have hy_in : y ∈ nonUv := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvy, hyu, hnuy⟩
    rw [hnonUv_eq, Finset.mem_insert, Finset.mem_singleton] at hy_in
    rcases hy_in with rfl | rfl
    · exact hyb1 rfl
    · exact hyb2 rfl
  -- Helper: `b1` is adjacent to EVERY `z ∈ N(v) \ {u, b1, y}`!
  have hb1_adj_all : ∀ z : Fin n, G.Adj v z → z ≠ u → z ≠ b1 → z ≠ y → G.Adj b1 z := by
    intro z hvz hzu hzb1 hzy
    by_contra hnb1z
    have hz_in : z ∈ nonB1v.erase u :=
      Finset.mem_erase.mpr ⟨hzu, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvz, hzb1, hnb1z⟩⟩
    rw [hy_eq, Finset.mem_singleton] at hz_in
    exact hzy hz_in
  -- Step 5: `y` is adjacent to `b2` (else `u - b1 - y - b2 - u` is a `C_4` in complement of `N(v)`!)
  have hyb2_adj : G.Adj y b2 := by
    by_contra hnyb2
    -- First show `b2` has ONLY `u` and `y` as non-neighbors in `N(v)`!
    let nonB2v := Finset.univ.filter (fun z : Fin n => G.Adj v z ∧ z ≠ b2 ∧ ¬ G.Adj b2 z)
    have hnonB2v_card : nonB2v.card = 2 :=
      hnon_eq2 hdv hvb2 ⟨u, huv.symm, hb2u.symm, fun h => hnub2 h.symm⟩
    have hsub2 : ({u, y} : Finset (Fin n)) ⊆ nonB2v := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv.symm, hb2u.symm, fun h => hnub2 h.symm⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvy, hyb2, fun h => hnyb2 h.symm⟩
    have hEq2 := Finset.eq_of_subset_of_card_le hsub2 (by rw [Finset.card_pair hyu.symm, hnonB2v_card])
    exact Erdos628DeltaKPlus1.no_non_nbr_C4 (by omega) G hnot hdbl huv.symm hvb1 hvb2
      hb1u hb2u hb1b2 hnub1 hnub2
      (fun z hvz hzu hzb1 hzy _ => hb1_adj_all z hvz hzu hzb1 hzy)
      (fun z hvz hzu _ hzy hzb2 => by
        by_contra hnb2z
        have hz_in : z ∈ ({u, y} : Finset (Fin n)) := by
          rw [hEq2]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvz, hzb2, hnb2z⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz_in
        rcases hz_in with rfl | rfl
        · exact hzu rfl
        · exact hzy rfl)
  -- Step 6: Inside `N(v)`, `y` has exactly 2 non-neighbors: `b1` and a unique `w ∈ N(u) ∩ N(v)`!
  let nonYv := Finset.univ.filter (fun z : Fin n => G.Adj v z ∧ z ≠ y ∧ ¬ G.Adj y z)
  have hnonYv_card : nonYv.card = 2 :=
    hnon_eq2 hdv hvy ⟨b1, hvb1, hyb1.symm, fun h => hnb1y h.symm⟩
  have hb1_in_Yv : b1 ∈ nonYv :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvb1, hyb1.symm, fun h => hnb1y h.symm⟩
  have herase_Yv : (nonYv.erase b1).card = 1 := by
    rw [Finset.card_erase_of_mem hb1_in_Yv, hnonYv_card]
  obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp herase_Yv
  have hw_mem : w ∈ nonYv.erase b1 := by rw [hw_eq]; simp
  have hwb1 : w ≠ b1 := (Finset.mem_erase.mp hw_mem).1
  obtain ⟨hvw, hwy, hnyw⟩ := (Finset.mem_filter.mp (Finset.mem_erase.mp hw_mem).2).2
  have hwu : w ≠ u := fun h => hnyw (h ▸ huy.symm)
  have hwb2 : w ≠ b2 := fun h => hnyw (h ▸ hyb2_adj)
  have huw : G.Adj u w := by
    by_contra hnuw
    have hw_in : w ∈ nonUv := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvw, hwu, hnuw⟩
    rw [hnonUv_eq, Finset.mem_insert, Finset.mem_singleton] at hw_in
    rcases hw_in with rfl | rfl
    · exact hwb1 rfl
    · exact hwb2 rfl
  -- Step 7: Inside `N(u)`, `y` has `w` as a non-neighbor, so `y` has a SECOND non-neighbor `x ∈ N(u) \ {y, w}`,
  -- which CANNOT be in `N(v)` (since `nonYv = {b1, w}`!) and `≠ v`, hence `x ∈ {x1, x2}`!
  let nonYu := Finset.univ.filter (fun z : Fin n => G.Adj u z ∧ z ≠ y ∧ ¬ G.Adj y z)
  have hnonYu_card : nonYu.card = 2 :=
    hnon_eq2 hdu huy ⟨w, huw, hwy, hnyw⟩
  have hw_in_Yu : w ∈ nonYu := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huw, hwy, hnyw⟩
  have herase_Yu : (nonYu.erase w).card = 1 := by
    rw [Finset.card_erase_of_mem hw_in_Yu, hnonYu_card]
  obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp herase_Yu
  have hx_mem : x ∈ nonYu.erase w := by rw [hx_eq]; simp
  have hxw : x ≠ w := (Finset.mem_erase.mp hx_mem).1
  obtain ⟨hux, hxy, hnyx⟩ := (Finset.mem_filter.mp (Finset.mem_erase.mp hx_mem).2).2
  have hxv : x ≠ v := fun h => hnyx (h ▸ hvy.symm)
  have hnvx : ¬ G.Adj v x := by
    intro hvx
    have hx_in_Yv : x ∈ nonYv.erase b1 := by
      refine Finset.mem_erase.mpr ⟨fun h => hnub1 (h ▸ hux),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvx, hxy, hnyx⟩⟩
    rw [hw_eq, Finset.mem_singleton] at hx_in_Yv
    exact hxw hx_in_Yv
  -- Now `x` has ONLY TWO non-neighbors in `N(u) \ {x}`: namely `v` and `y`!
  let nonXu := Finset.univ.filter (fun z : Fin n => G.Adj u z ∧ z ≠ x ∧ ¬ G.Adj x z)
  have hnonXu_card : nonXu.card = 2 := hnon_eq2 hdu hux ⟨v, huv, hxv.symm, fun h => hnvx h.symm⟩
  have hsubX : ({v, y} : Finset (Fin n)) ⊆ nonXu := by
    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv, hxv.symm, fun h => hnvx h.symm⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, huy, hxy.symm, fun h => hnyx h.symm⟩
  have hvy_ne : v ≠ y := hvy.ne
  have hEqX := Finset.eq_of_subset_of_card_le hsubX (by rw [Finset.card_pair hvy_ne, hnonXu_card])
  -- Therefore `x` is adjacent to EVERY `z ∈ N(u) \ {v, y, x}`!
  have hx_adj_all : ∀ z : Fin n, G.Adj u z → z ≠ v → z ≠ y → z ≠ x → G.Adj x z := by
    intro z huz hzv hzy hzx
    by_contra hnxz
    have hz_in : z ∈ ({v, y} : Finset (Fin n)) := by
      rw [hEqX]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, huz, hzx, hnxz⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz_in
    rcases hz_in with rfl | rfl
    · exact hzv rfl
    · exact hzy rfl
  -- Step 8: Take ANY `(k - 2)`-coloring `c` of `G - {v, b1}` — `x` has ZERO available colors!
  obtain ⟨c⟩ := hdbl hvb1
  have hx_in : x ∈ ({v, b1} : Set (Fin n))ᶜ := by
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro (rfl | rfl)
    · exact hxv rfl
    · exact hnub1 hux
  have hu_in : u ∈ ({v, b1} : Set (Fin n))ᶜ := by
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro (rfl | rfl)
    · exact huv.ne rfl
    · exact hb1u.symm rfl
  -- Look at the color `col = c ⟨x, hx_in⟩`: it MUST appear on some common neighbor `z` of `v` and `b1`!
  obtain ⟨z, hz_in, hvz, hb1z, hcz⟩ :=
    Erdos628DeltaKPlus1.common_color_in_every_col (by omega) G hnot hvb1 c (c ⟨x, hx_in⟩)
  -- `z ≠ u` (since `¬ G.Adj u b1`), `z ≠ y` (since `¬ G.Adj b1 y`), `z ≠ v, b1` (since `z ∈ {v, b1}ᶜ`)!
  have hzu : z ≠ u := fun h => hnub1 (h ▸ hb1z.symm)
  have hzy : z ≠ y := fun h => hnb1y (h ▸ hb1z)
  have hzv : z ≠ v := fun h => hz_in (by simp [h])
  have hzb1 : z ≠ b1 := fun h => hz_in (by simp [h])
  -- Either `z = b2`, OR `z ∈ N(u) ∩ N(v) \ {y}`!
  by_cases hzb2 : z = b2
  · -- If `z = b2`: wait, what about color `c ⟨u, hu_in⟩`?!
    -- `c ⟨x, hx_in⟩ ≠ c ⟨u, hu_in⟩` since `G.Adj u x`!
    -- Apply `common_color_in_every_col` to `c ⟨u, hu_in⟩`: it MUST ALSO appear on some `z' ∈ N(v) ∩ N(b1)`!
    -- Since `c(z') = c(u)`, `z'` CANNOT be adjacent to `u`, so `z' ∈ nonUv = {b1, b2}`, hence `z' = b2`!
    -- Thus `c(b2) = c(u)` AND `c(b2) = c(x)`, contradicting `G.Adj u x`!
    obtain ⟨z', hz'_in, hvz', hb1z', hcz'⟩ :=
      Erdos628DeltaKPlus1.common_color_in_every_col (by omega) G hnot hvb1 c (c ⟨u, hu_in⟩)
    have hz'u : z' ≠ u := fun h => hnub1 (h ▸ hb1z'.symm)
    have hz'b1 : z' ≠ b1 := fun h => hz'_in (by simp [h])
    have hnuz' : ¬ G.Adj u z' := fun huz' =>
      c.valid (show (G.induce ({v, b1} : Set (Fin n))ᶜ).Adj ⟨u, hu_in⟩ ⟨z', hz'_in⟩ from huz') hcz'.symm
    have hz'_in_nonUv : z' ∈ nonUv := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvz', hz'u, hnuz'⟩
    rw [hnonUv_eq, Finset.mem_insert, Finset.mem_singleton] at hz'_in_nonUv
    have hz'b2 : z' = b2 := by
      rcases hz'_in_nonUv with rfl | rfl
      · exact absurd rfl hz'b1
      · rfl
    have heq_zz' : (⟨z, hz_in⟩ : {t : Fin n // t ∈ ({v, b1} : Set (Fin n))ᶜ}) = ⟨z', hz'_in⟩ :=
      Subtype.ext (hzb2.trans hz'b2.symm)
    have hcxu : c ⟨x, hx_in⟩ = c ⟨u, hu_in⟩ := hcz.symm.trans ((congrArg c heq_zz').trans hcz')
    exact c.valid (show (G.induce ({v, b1} : Set (Fin n))ᶜ).Adj ⟨u, hu_in⟩ ⟨x, hx_in⟩ from hux) hcxu.symm
  · -- Otherwise `z ∈ N(u) ∩ N(v) \ {y}`!
    have huz : G.Adj u z := by
      by_contra hnuz
      have hz_in_nonUv : z ∈ nonUv := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvz, hzu, hnuz⟩
      rw [hnonUv_eq, Finset.mem_insert, Finset.mem_singleton] at hz_in_nonUv
      rcases hz_in_nonUv with rfl | rfl
      · exact hzb1 rfl
      · exact hzb2 rfl
    have hzx : z ≠ x := fun h => hnvx (h ▸ hvz)
    exact c.valid (show (G.induce ({v, b1} : Set (Fin n))ᶜ).Adj ⟨x, hx_in⟩ ⟨z, hz_in⟩ from
      hx_adj_all z huz hzv hzy hzx) hcz.symm

end Erdos628DCAllKNoAdjDegKp1
