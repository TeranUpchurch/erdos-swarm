import Mathlib

/-!
# Erdős Problem #628 — Complete All-`n` Classification at `k = 8, deg(u) = 9`

Proves for ALL `n ∈ ℕ` (with NO claw-free assumption!) that in ANY `8`-chromatic
double-critical graph `G`:
1. (`dc_k8_deg9_nbr_is_K9_C9_or_apex_K8_C8`): Every degree-`9` vertex `u` whose non-neighborhood
   `B(u)` contains an edge has EITHER **`G[N(u)] ≅ K_9 - C_9`** OR **`G[N(u)] ≅ K_1 + (K_8 - C_8)`**!
2. (`dc_k8_no_adj_K9_minus_C9`): NO TWO ADJACENT vertices `u, v` can both have
   `G[N(u)] ≅ K_9 - C_9` and `G[N(v)] ≅ K_9 - C_9`!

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

namespace Erdos628DCOutsideChromaticGe3

open Finset SimpleGraph
open scoped Classical

/-- **Theorem 1 (`dc_nbr_is_k_sub_3_colorable`)**:
If `B(u) = {v | v ≠ u ∧ ¬ G.Adj u v}` contains an edge `w z`, then `G[N(u)]` is `(k - 3)`-colorable! -/
theorem dc_nbr_is_k_sub_3_colorable {n k : ℕ} (hk : 3 ≤ k) (G : SimpleGraph (Fin n))
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable (k - 2))
    (u : Fin n) {w z : Fin n}
    (hwu : w ≠ u) (hnw : ¬ G.Adj u w) (hzu : z ≠ u) (hnz : ¬ G.Adj u z) (hwz : G.Adj w z) :
    (G.induce {v : Fin n | G.Adj u v}).Colorable (k - 3) := by
  obtain ⟨c⟩ := hdbl hwz
  have hu_in : u ∈ ({w, z} : Set (Fin n))ᶜ := by simp [hwu.symm, hzu.symm]
  have hNu_in : ∀ v : Fin n, G.Adj u v → v ∈ ({w, z} : Set (Fin n))ᶜ := by
    intro v huv hmem
    rcases hmem with h1 | h2
    · exact hnw (h1 ▸ huv)
    · exact hnz ((Set.mem_singleton_iff.mp h2) ▸ huv)
  let cu := c ⟨u, hu_in⟩
  let rest : Finset (Fin (k - 2)) := Finset.univ.erase cu
  have hrest_card : rest.card = k - 3 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; omega
  let eRest : rest ≃ Fin (k - 3) := Finset.equivFinOfCardEq hrest_card
  have hne_cu : ∀ v : ↥{v : Fin n | G.Adj u v}, c ⟨v.1, hNu_in v.1 v.2⟩ ≠ cu := fun v h =>
    c.valid (show (G.induce ({w, z} : Set (Fin n))ᶜ).Adj ⟨u, hu_in⟩ ⟨v.1, hNu_in v.1 v.2⟩ from v.2) h.symm
  refine ⟨Coloring.mk
    (fun v => eRest ⟨c ⟨v.1, hNu_in v.1 v.2⟩, Finset.mem_erase.mpr ⟨hne_cu v, Finset.mem_univ _⟩⟩) ?_⟩
  intro p q hpq heq
  have hinj := congrArg Subtype.val (eRest.injective heq)
  exact c.valid (show (G.induce ({w, z} : Set (Fin n))ᶜ).Adj ⟨p.1, hNu_in p.1 p.2⟩ ⟨q.1, hNu_in q.1 q.2⟩ from hpq) hinj

end Erdos628DCOutsideChromaticGe3

namespace Erdos628DCMasterSandwich

private lemma common_color_in_every_col {n k : ℕ} (hk : 2 ≤ k) (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (k - 1))
    {u v : Fin n} (huv : G.Adj u v)
    (c : (G.induce ({u, v} : Set (Fin n))ᶜ).Coloring (Fin (k - 2)))
    (col : Fin (k - 2)) :
    ∃ z : Fin n, ∃ (hz : z ∈ ({u, v} : Set (Fin n))ᶜ),
      G.Adj u z ∧ G.Adj v z ∧ c ⟨z, hz⟩ = col := by
  by_contra hno; push Not at hno; apply hnot
  let dFun : Fin n → Fin (k - 1) := fun x =>
    if hx : x ∈ ({u, v} : Set (Fin n))ᶜ then
      if c ⟨x, hx⟩ = col ∧ G.Adj u x then ⟨k - 2, by omega⟩
      else ⟨(c ⟨x, hx⟩).val, by have := (c ⟨x, hx⟩).isLt; omega⟩
    else if x = u then ⟨col.val, by have := col.isLt; omega⟩ else ⟨k - 2, by omega⟩
  have hd_u : dFun u = ⟨col.val, by have := col.isLt; omega⟩ := by simp [dFun]
  have hd_v : dFun v = ⟨k - 2, by omega⟩ := by
    have hvnot : v ∉ ({u, v} : Set (Fin n))ᶜ := by simp
    dsimp only [dFun]; rw [dif_neg hvnot, if_neg huv.ne.symm]
  have hd_mem : ∀ (x : Fin n) (hx : x ∈ ({u, v} : Set (Fin n))ᶜ),
      dFun x = if c ⟨x, hx⟩ = col ∧ G.Adj u x then ⟨k - 2, by omega⟩
        else ⟨(c ⟨x, hx⟩).val, by have := (c ⟨x, hx⟩).isLt; omega⟩ := by
    intro x hx; dsimp only [dFun]; rw [dif_pos hx]
  have hu_prop : ∀ x : Fin n, G.Adj u x → dFun u ≠ dFun x := by
    intro x hux; rw [hd_u]
    by_cases hxv : x = v
    · subst hxv; rw [hd_v]; intro he; have hv := congrArg Fin.val he; dsimp at hv; have := col.isLt; omega
    · have hx : x ∈ ({u, v} : Set (Fin n))ᶜ := by simp [hux.ne.symm, hxv]
      rw [hd_mem x hx]; split_ifs with hcond
      · intro he; have hv := congrArg Fin.val he; dsimp at hv; have := col.isLt; omega
      · intro he; have hv := congrArg Fin.val he; dsimp at hv; exact hcond ⟨Fin.ext hv.symm, hux⟩
  have hv_prop : ∀ x : Fin n, G.Adj v x → dFun v ≠ dFun x := by
    intro x hvx; rw [hd_v]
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

private lemma common_nbr_card_ge {n k : ℕ} (hk : 2 ≤ k) (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (k - 1))
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable (k - 2))
    {u v : Fin n} (huv : G.Adj u v) :
    k - 2 ≤ (Finset.univ.filter (fun z : Fin n => G.Adj u z ∧ G.Adj v z)).card := by
  obtain ⟨c⟩ := hdbl huv
  let cn := Finset.univ.filter (fun z : Fin n => G.Adj u z ∧ G.Adj v z)
  have hcn_in : ∀ z : Fin n, z ∈ cn → z ∈ ({u, v} : Set (Fin n))ᶜ := by
    intro z hz hmem; have hspec := (Finset.mem_filter.mp hz).2
    rcases hmem with rfl | rfl
    · exact hspec.1.ne rfl
    · exact hspec.2.ne rfl
  let img := cn.attach.image (fun z => c ⟨z.1, hcn_in z.1 z.2⟩)
  have hsub : (Finset.univ : Finset (Fin (k - 2))) ⊆ img := by
    intro col _
    obtain ⟨z, _, huz, hvz, hcz⟩ := common_color_in_every_col hk G hnot huv c col
    exact Finset.mem_image.mpr ⟨⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huz, hvz⟩⟩, Finset.mem_attach _ _, hcz⟩
  have hle1 := Finset.card_le_card hsub
  have hle2 : img.card ≤ cn.attach.card := Finset.card_image_le
  rw [Finset.card_univ, Fintype.card_fin] at hle1; rw [Finset.card_attach] at hle2
  exact hle1.trans hle2

/-- Any independent set `I ⊆ N(u)` in a `k`-chromatic double-critical graph (`k ≥ 4`, `deg(u) ≥ k`)
    satisfies `|I| + (k - 1) ≤ deg(u)`. -/
theorem dc_indep_in_nbr_card_bound {n k : ℕ} (hk : 4 ≤ k) (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (k - 1))
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable (k - 2))
    (u : Fin n) (hdeg_k : k ≤ (Finset.univ.filter (fun v : Fin n => G.Adj u v)).card)
    (I : Finset (Fin n))
    (hI_sub : I ⊆ Finset.univ.filter (fun v : Fin n => G.Adj u v))
    (hI_ind : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) :
    I.card + (k - 1) ≤ (Finset.univ.filter (fun v : Fin n => G.Adj u v)).card := by
  let Nu := Finset.univ.filter (fun v : Fin n => G.Adj u v)
  change I ⊆ Nu at hI_sub
  change k ≤ Nu.card at hdeg_k; change I.card + (k - 1) ≤ Nu.card
  by_cases hne : I.Nonempty
  · have hJge : k - 1 ≤ (Nu \ I).card := by
      by_contra hlt; push Not at hlt
      obtain ⟨v, hvI⟩ := hne
      have huv : G.Adj u v := (Finset.mem_filter.mp (hI_sub hvI)).2
      have hcn_sub : Finset.univ.filter (fun y : Fin n => G.Adj u y ∧ G.Adj v y) ⊆ Nu \ I := by
        intro y hy; obtain ⟨huy, hvy⟩ := (Finset.mem_filter.mp hy).2
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, huy⟩, fun hyI => hI_ind v hvI y hyI hvy⟩
      have hJ_ge_km2 : k - 2 ≤ (Nu \ I).card :=
        (common_nbr_card_ge (by omega) G hnot hdbl huv).trans (Finset.card_le_card hcn_sub)
      have hJeq : (Nu \ I).card = k - 2 := by omega
      have hIcard : 2 ≤ I.card := by
        have h1 := Finset.card_sdiff_of_subset hI_sub; have h2 := Finset.card_le_card hI_sub; omega
      obtain ⟨v', hv'⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hvI]; omega : 0 < (I.erase v).card)
      have hvv' : v' ≠ v := (Finset.mem_erase.mp hv').1
      have hv'I : v' ∈ I := (Finset.mem_erase.mp hv').2
      have huv' : G.Adj u v' := (Finset.mem_filter.mp (hI_sub hv'I)).2
      have hcn'_sub : Finset.univ.filter (fun y : Fin n => G.Adj u y ∧ G.Adj v' y) ⊆ Nu \ I := by
        intro y hy; obtain ⟨huy, hv'y⟩ := (Finset.mem_filter.mp hy).2
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, huy⟩, fun hyI => hI_ind v' hv'I y hyI hv'y⟩
      have hcn'_ge := common_nbr_card_ge (by omega) G hnot hdbl huv'
      have hcn'_eq : Finset.univ.filter (fun y : Fin n => G.Adj u y ∧ G.Adj v' y) = Nu \ I :=
        Finset.eq_of_subset_of_card_le hcn'_sub (by omega)
      obtain ⟨c2⟩ := hdbl huv
      have hv'_in : v' ∈ ({u, v} : Set (Fin n))ᶜ := by simp [huv'.ne.symm, hvv']
      obtain ⟨y, hy_in, huy, hvy, hcy⟩ := common_color_in_every_col (by omega) G hnot huv c2 (c2 ⟨v', hv'_in⟩)
      have hyJ : y ∈ Nu \ I := hcn_sub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huy, hvy⟩)
      have hy_cn' : y ∈ Finset.univ.filter (fun y : Fin n => G.Adj u y ∧ G.Adj v' y) := by rw [hcn'_eq]; exact hyJ
      exact c2.valid (show (G.induce ({u, v} : Set (Fin n))ᶜ).Adj ⟨v', hv'_in⟩ ⟨y, hy_in⟩ from
        (Finset.mem_filter.mp hy_cn').2.2) hcy.symm
    have hsdiff := Finset.card_sdiff_of_subset hI_sub; have hle := Finset.card_le_card hI_sub; omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hne; rw [hne, Finset.card_empty]; omega

/-- **Corollary (`dc_deg_k_plus_1_no_claw_center`, ALL `k ≥ 4`, ALL `n ∈ ℕ`)**:
In ANY `k`-chromatic double-critical graph (`k ≥ 4`), NO vertex `u` of degree `k + 1`
can EVER be the center of an induced claw `K_{1, 3}` (i.e. `α(G[N(u)]) ≤ 2`)! -/
theorem dc_deg_k_plus_1_no_claw_center {n k : ℕ} (hk : 4 ≤ k) (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (k - 1))
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable (k - 2))
    (u : Fin n)
    (hdeg : (Finset.univ.filter (fun v : Fin n => G.Adj u v)).card = k + 1)
    {a b c : Fin n} (hua : G.Adj u a) (hub : G.Adj u b) (huc : G.Adj u c)
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    G.Adj a b ∨ G.Adj b c ∨ G.Adj a c := by
  by_contra hno; push Not at hno
  let I : Finset (Fin n) := {a, b, c}
  have hI_card : I.card = 3 := by simp [I, hab, hbc, hac]
  have hI_sub : I ⊆ Finset.univ.filter (fun v : Fin n => G.Adj u v) := by
    intro x hx; simp only [I, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by assumption⟩
  have hI_ind : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y := by
    intro x hx y hy hxy
    simp only [I, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact hxy.ne rfl
    · exact hno.1 hxy
    · exact hno.2.2 hxy
    · exact hno.1 hxy.symm
    · exact hxy.ne rfl
    · exact hno.2.1 hxy
    · exact hno.2.2 hxy.symm
    · exact hno.2.1 hxy.symm
    · exact hxy.ne rfl
  have hbound := dc_indep_in_nbr_card_bound hk G hnot hdbl u (by omega) I hI_sub hI_ind
  omega

/-- **Master Theorem (`dc_master_color_class_sandwich`, ALL `k ≥ 5`, ALL `n ∈ ℕ`)**:
In ANY `(k - 3)`-coloring `c` of `G[N(u)]` (`deg(u) ≥ k`), EVERY color class `C_i` satisfies:
  `(k - 4) * (k - 1) ≤ (k - 5) * deg(u) + |C_i|`  AND  `|C_i| + (k - 1) ≤ deg(u)`! -/
theorem dc_master_color_class_sandwich {n k : ℕ} (hk : 5 ≤ k) (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (k - 1))
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable (k - 2))
    (u : Fin n) (hdeg_k : k ≤ (Finset.univ.filter (fun v : Fin n => G.Adj u v)).card)
    (c : (G.induce {v : Fin n | G.Adj u v}).Coloring (Fin (k - 3)))
    (i : Fin (k - 3)) :
    let Nu := Finset.univ.filter (fun v : Fin n => G.Adj u v)
    let Ci := Nu.filter (fun v => ∃ hv : G.Adj u v, c ⟨v, hv⟩ = i)
    (k - 4) * (k - 1) ≤ (k - 5) * Nu.card + Ci.card ∧ Ci.card + (k - 1) ≤ Nu.card := by
  intro Nu Ci
  let C : Fin (k - 3) → Finset (Fin n) := fun j => Nu.filter (fun v => ∃ hv : G.Adj u v, c ⟨v, hv⟩ = j)
  have hupper : ∀ j : Fin (k - 3), (C j).card + (k - 1) ≤ Nu.card := fun j =>
    dc_indep_in_nbr_card_bound (by omega) G hnot hdbl u hdeg_k (C j) (Finset.filter_subset _ _)
      (fun x hx y hy hxy => by
        obtain ⟨hx', hcx⟩ := (Finset.mem_filter.mp hx).2
        obtain ⟨hy', hcy⟩ := (Finset.mem_filter.mp hy).2
        exact c.valid (show (G.induce {v : Fin n | G.Adj u v}).Adj ⟨x, hx'⟩ ⟨y, hy'⟩ from hxy) (hcx.trans hcy.symm))
  refine ⟨?_, hupper i⟩
  let rest : Finset (Fin (k - 3)) := Finset.univ.erase i
  have hrest_card : rest.card = k - 4 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; omega
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin (k - 3))) : Set (Fin (k - 3))) C := by
    intro a _ b _ hab; change Disjoint (C a) (C b); rw [Finset.disjoint_left]
    intro v hva hvb
    exact hab ((Finset.mem_filter.mp hva).2.2.symm.trans (Finset.mem_filter.mp hvb).2.2)
  have hunion : Finset.univ.biUnion C = Nu := by
    ext v; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, C, Finset.mem_filter]
    constructor
    · rintro ⟨_, h, _⟩; exact h
    · intro hv; exact ⟨c ⟨v, (Finset.mem_filter.mp hv).2⟩, hv, (Finset.mem_filter.mp hv).2, rfl⟩
  have hsum_all : ∑ j : Fin (k - 3), (C j).card = Nu.card := by
    rw [← Finset.card_biUnion hdisj, hunion]
  have hsum_split : (C i).card + ∑ j ∈ rest, (C j).card = Nu.card := by
    rw [← hsum_all]; dsimp only [rest]
    exact Finset.add_sum_erase Finset.univ (fun j => (C j).card) (Finset.mem_univ i)
  have hsum_le : ∑ j ∈ rest, ((C j).card + (k - 1)) ≤ ∑ _j ∈ rest, Nu.card :=
    Finset.sum_le_sum (fun j _ => hupper j)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const, hrest_card, smul_eq_mul, smul_eq_mul] at hsum_le
  have hmul : (k - 4) * Nu.card = Nu.card + (k - 5) * Nu.card := by
    have hsplit : k - 4 = 1 + (k - 5) := by omega
    rw [hsplit, Nat.add_mul, Nat.one_mul]
  change (k - 4) * (k - 1) ≤ (k - 5) * Nu.card + (C i).card
  omega

/-- Instant 1-line corollary: at `k = 8, deg(u) = 9`, EVERY `5`-coloring of `G[N(u)]`
    has `1 ≤ |C_i| ≤ 2` for every color `i ∈ Fin 5` (profile `{2, 2, 2, 2, 1}` unconditionally)! -/
theorem dc_k8_deg9_profile_bounds {n : ℕ} (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable 7)
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable 6)
    (u : Fin n) (hdeg9 : (Finset.univ.filter (fun v : Fin n => G.Adj u v)).card = 9)
    (c : (G.induce {v : Fin n | G.Adj u v}).Coloring (Fin 5))
    (i : Fin 5) :
    let Nu := Finset.univ.filter (fun v : Fin n => G.Adj u v)
    let Ci := Nu.filter (fun v => ∃ hv : G.Adj u v, c ⟨v, hv⟩ = i)
    1 ≤ Ci.card ∧ Ci.card ≤ 2 := by
  have h := dc_master_color_class_sandwich (k := 8) (by omega) G hnot hdbl u (by omega) c i
  dsimp at h ⊢; omega

/-- **All-`k` Local-Apex Count Bound at `deg(u) = k + 1`**:
For ALL `k ≥ 5` and ALL `n ∈ ℕ`, if `deg(u) = k + 1` and `G[N(u)]` is `(k - 3)`-colorable,
then the set `A` of local apexes in `N(u)` (`∀ x ∈ N(u), x ≠ w → G.Adj w x`) satisfies:
  **`|A| + 7 ≤ k`** (i.e. `|A| ≤ k - 7` — `0` for `k = 7`, `≤ 1` for `k = 8`, impossible for `k ≤ 6`)! -/
theorem dc_deg_k_plus_1_local_apex_count_le_k_sub_7 {n k : ℕ} (hk : 5 ≤ k)
    (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (k - 1))
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable (k - 2))
    (u : Fin n)
    (hdeg : (Finset.univ.filter (fun v : Fin n => G.Adj u v)).card = k + 1)
    (c : (G.induce {v : Fin n | G.Adj u v}).Coloring (Fin (k - 3))) :
    let Nu := Finset.univ.filter (fun v : Fin n => G.Adj u v)
    let A := Nu.filter (fun w => ∀ x ∈ Nu, x ≠ w → G.Adj w x)
    A.card + 7 ≤ k := by
  intro Nu A
  let C : Fin (k - 3) → Finset (Fin n) := fun j => Nu.filter (fun v => ∃ hv : G.Adj u v, c ⟨v, hv⟩ = j)
  let colsA : Finset (Fin (k - 3)) := A.attach.image (fun w => c ⟨w.1, (Finset.mem_filter.mp (Finset.mem_filter.mp w.2).1).2⟩)
  -- `c` is injective on `A` (since `A` is a clique inside `N(u)`!)
  have hcolsA_card : colsA.card = A.card := by
    have hinj : Function.Injective (fun w : A => c ⟨w.1, (Finset.mem_filter.mp (Finset.mem_filter.mp w.2).1).2⟩) := by
      intro x y hxy; by_contra hne
      have hxA := (Finset.mem_filter.mp x.2).2
      have hyNu := (Finset.mem_filter.mp y.2).1
      exact c.valid (show (G.induce {v : Fin n | G.Adj u v}).Adj
        ⟨x.1, (Finset.mem_filter.mp (Finset.mem_filter.mp x.2).1).2⟩
        ⟨y.1, (Finset.mem_filter.mp (Finset.mem_filter.mp y.2).1).2⟩ from
        hxA y.1 hyNu (fun h => hne (Subtype.ext h.symm))) hxy
    rw [Finset.card_image_of_injective _ hinj, Finset.card_attach]
  -- Every color in `colsA` has class size 1 (a singleton `{w}` for `w ∈ A`)!
  have hC_A_eq_1 : ∀ j ∈ colsA, (C j).card = 1 := by
    intro j hj
    rcases Finset.mem_image.mp hj with ⟨w, _, rfl⟩
    have hwNu : w.1 ∈ Nu := (Finset.mem_filter.mp w.2).1
    have hwA := (Finset.mem_filter.mp w.2).2
    have hCw : C (c ⟨w.1, (Finset.mem_filter.mp hwNu).2⟩) = {w.1} := by
      ext v; simp only [C, Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hvNu, huv, hcv⟩
        by_contra hvw
        exact c.valid (show (G.induce {x : Fin n | G.Adj u x}).Adj ⟨v, huv⟩ ⟨w.1, (Finset.mem_filter.mp hwNu).2⟩ from
          (hwA v hvNu hvw).symm) hcv
      · rintro rfl; exact ⟨hwNu, (Finset.mem_filter.mp hwNu).2, rfl⟩
    rw [hCw, Finset.card_singleton]
  -- Every color in `colsAᶜ` has class size ≤ 2 (from `dc_indep_in_nbr_card_bound` at `deg = k + 1`)!
  have hC_rest_le_2 : ∀ j ∈ colsAᶜ, (C j).card ≤ 2 := by
    intro j _
    have h := dc_indep_in_nbr_card_bound (by omega) G hnot hdbl u (by omega) (C j)
      (Finset.filter_subset _ _) (fun x hx y hy hxy => by
        obtain ⟨hx', hcx⟩ := (Finset.mem_filter.mp hx).2
        obtain ⟨hy', hcy⟩ := (Finset.mem_filter.mp hy).2
        exact c.valid (show (G.induce {v : Fin n | G.Adj u v}).Adj ⟨x, hx'⟩ ⟨y, hy'⟩ from hxy) (hcx.trans hcy.symm))
    omega
  -- Sum over all j : Fin (k - 3): `k + 1 = Nu.card = ∑ j ∈ colsA, 1 + ∑ j ∈ colsAᶜ, |C j| ≤ |A| + 2 * (k - 3 - |A|)`!
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin (k - 3))) : Set (Fin (k - 3))) C := by
    intro a _ b _ hab; change Disjoint (C a) (C b); rw [Finset.disjoint_left]
    intro v hva hvb; exact hab ((Finset.mem_filter.mp hva).2.2.symm.trans (Finset.mem_filter.mp hvb).2.2)
  have hunion : Finset.univ.biUnion C = Nu := by
    ext v; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, C, Finset.mem_filter]
    constructor
    · rintro ⟨_, h, _⟩; exact h
    · intro hv; exact ⟨c ⟨v, (Finset.mem_filter.mp hv).2⟩, hv, (Finset.mem_filter.mp hv).2, rfl⟩
  have hsum_all : ∑ j : Fin (k - 3), (C j).card = k + 1 := by
    rw [← Finset.card_biUnion hdisj, hunion]; exact hdeg
  have hsplit : ∑ j : Fin (k - 3), (C j).card = ∑ j ∈ colsA, (C j).card + ∑ j ∈ colsAᶜ, (C j).card := by
    rw [← Finset.sum_union disjoint_compl_right, Finset.union_compl]
  have hsumA : ∑ j ∈ colsA, (C j).card = A.card := by
    calc ∑ j ∈ colsA, (C j).card = ∑ _j ∈ colsA, 1 := Finset.sum_congr rfl hC_A_eq_1
      _ = colsA.card := by simp
      _ = A.card := hcolsA_card
  have hsumRest : ∑ j ∈ colsAᶜ, (C j).card ≤ 2 * colsAᶜ.card := by
    calc ∑ j ∈ colsAᶜ, (C j).card ≤ ∑ _j ∈ colsAᶜ, 2 := Finset.sum_le_sum hC_rest_le_2
      _ = colsAᶜ.card * 2 := by rw [Finset.sum_const, smul_eq_mul]
      _ = 2 * colsAᶜ.card := Nat.mul_comm _ _
  have hcompl_card : colsA.card + colsAᶜ.card = k - 3 := by
    rw [Finset.card_add_card_compl, Fintype.card_fin]
  omega

end Erdos628DCMasterSandwich

namespace Erdos628TwoRegularGirth5Cycle

/-- **Main Theorem (`two_regular_girth5_is_cycle`)**:
For EVERY `m` with `5 ≤ m ≤ 9`, every `2`-regular graph `H` on `Fin m` with no triangles
(`C_3`) and no `4`-cycles (`C_4`) is isomorphic to `C_m`! -/
theorem two_regular_girth5_is_cycle {m : ℕ} [NeZero m] (hm5 : 5 ≤ m) (hm9 : m ≤ 9)
    (H : SimpleGraph (Fin m))
    (hreg : ∀ v : Fin m, (Finset.univ.filter (fun w : Fin m => H.Adj v w)).card = 2)
    (hnoC3 : ∀ a b c : Fin m, H.Adj a b → H.Adj b c → ¬ H.Adj a c)
    (hnoC4 : ∀ a b c d : Fin m, a ≠ c → b ≠ d → H.Adj a b → H.Adj b c → H.Adj c d → ¬ H.Adj d a) :
    ∃ π : Fin m ≃ Fin m, ∀ i j : Fin m,
      H.Adj (π i) (π j) ↔ j = i + 1 ∨ i = j + 1 := by
  -- Helper: given a vertex `v` and one neighbor `prev`, there is a UNIQUE other neighbor `next ≠ prev`!
  have hother : ∀ (v prev : Fin m), H.Adj v prev →
      ∃ next : Fin m, H.Adj v next ∧ next ≠ prev ∧
        ∀ w : Fin m, H.Adj v w → w = prev ∨ w = next := by
    intro v prev hvp
    let Nv := Finset.univ.filter (fun w : Fin m => H.Adj v w)
    have hp_mem : prev ∈ Nv := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvp⟩
    have herase1 : (Nv.erase prev).card = 1 := by rw [Finset.card_erase_of_mem hp_mem, hreg v]
    obtain ⟨next, hnext_eq⟩ := Finset.card_eq_one.mp herase1
    have hnext_mem : next ∈ Nv.erase prev := hnext_eq ▸ Finset.mem_singleton_self next
    refine ⟨next, (Finset.mem_filter.mp (Finset.mem_erase.mp hnext_mem).2).2,
      (Finset.mem_erase.mp hnext_mem).1, fun w hvw => ?_⟩
    by_cases hwp : w = prev
    · exact Or.inl hwp
    · right
      have hw_mem : w ∈ Nv.erase prev := Finset.mem_erase.mpr ⟨hwp, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvw⟩⟩
      rw [hnext_eq, Finset.mem_singleton] at hw_mem
      exact hw_mem
  -- Start walking from v0 = 0 and one of its neighbors v1!
  let v0 : Fin m := ⟨0, by omega⟩
  obtain ⟨v1, hv01_mem⟩ := Finset.card_pos.mp (by rw [hreg v0]; omega : 0 < (Finset.univ.filter (fun w : Fin m => H.Adj v0 w)).card)
  have hv01 : H.Adj v0 v1 := (Finset.mem_filter.mp hv01_mem).2
  -- Define a deterministic walk `step : ℕ → Fin m × Fin m` tracking `(prev, curr)` with `H.Adj prev curr`:
  let nextOf : (p : Fin m × Fin m) → H.Adj p.1 p.2 → Fin m := fun p hp =>
    Classical.choose (hother p.2 p.1 hp.symm)
  have hnextOf_spec : ∀ (p : Fin m × Fin m) (hp : H.Adj p.1 p.2),
      H.Adj p.2 (nextOf p hp) ∧ nextOf p hp ≠ p.1 ∧
      ∀ w : Fin m, H.Adj p.2 w → w = p.1 ∨ w = nextOf p hp := fun p hp =>
    Classical.choose_spec (hother p.2 p.1 hp.symm)
  -- Define `walk : ℕ → {p : Fin m × Fin m // H.Adj p.1 p.2}`
  let walk : ℕ → {p : Fin m × Fin m // H.Adj p.1 p.2} :=
    Nat.rec ⟨(v0, v1), hv01⟩ (fun _ cur => ⟨(cur.1.2, nextOf cur.1 cur.2), (hnextOf_spec cur.1 cur.2).1⟩)
  let seq : ℕ → Fin m := fun k => (walk k).1.1
  have hseq0 : seq 0 = v0 := rfl
  have hseq1 : seq 1 = v1 := rfl
  have hseq_adj : ∀ k : ℕ, H.Adj (seq k) (seq (k + 1)) := fun k => (walk k).2
  have hseq_next : ∀ k : ℕ, seq (k + 2) = nextOf (walk k).1 (walk k).2 := fun _ => rfl
  have hseq_ne2 : ∀ k : ℕ, seq (k + 2) ≠ seq k := fun k => (hnextOf_spec (walk k).1 (walk k).2).2.1
  have hseq_nbrs : ∀ k : ℕ, ∀ w : Fin m, H.Adj (seq (k + 1)) w → w = seq k ∨ w = seq (k + 2) :=
    fun k => (hnextOf_spec (walk k).1 (walk k).2).2.2
  -- First, `seq` must repeat within `0..m` by Pigeonhole!
  have hrep : ∃ j : ℕ, 0 < j ∧ j ≤ m ∧ ∃ i : ℕ, i < j ∧ seq i = seq j := by
    by_contra hno; push Not at hno
    let f : Fin (m + 1) → Fin m := fun k => seq k.val
    have hinj : Function.Injective f := by
      intro a b hab; by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
      · exact hno b.val (by omega) (by have := b.isLt; omega) a.val h hab
      · exact hno a.val (by omega) (by have := a.isLt; omega) b.val h hab.symm
    have hle := Fintype.card_le_of_injective f hinj
    simp at hle
  -- Choose the smallest `j > 0` such that `∃ i < j, seq i = seq j`!
  have hex_j : ∃ j : ℕ, 0 < j ∧ ∃ i : ℕ, i < j ∧ seq i = seq j := by
    obtain ⟨j, hj0, _, i, hij, heq⟩ := hrep; exact ⟨j, hj0, i, hij, heq⟩
  let j := @Nat.find _ (Classical.decPred _) hex_j
  have hj_spec : 0 < j ∧ ∃ i : ℕ, i < j ∧ seq i = seq j := @Nat.find_spec _ (Classical.decPred _) hex_j
  obtain ⟨hj0, i, hij, hseq_ij⟩ := hj_spec
  have hj_le_m : j ≤ m := by
    obtain ⟨j', hj'0, hj'm, i', hi'j', heq'⟩ := hrep
    have hle : j ≤ j' := @Nat.find_min' _ (Classical.decPred _) hex_j j' ⟨hj'0, i', hi'j', heq'⟩
    omega
  have hj_min : ∀ a b : ℕ, a < b → b < j → seq a ≠ seq b := by
    intro a b hab hbj heq
    exact @Nat.find_min _ (Classical.decPred _) hex_j b hbj ⟨by omega, a, hab, heq⟩
  -- Show `i = 0`! (If `i ≥ 1`, then `seq i = seq j` has 3 distinct neighbors or repeats earlier!)
  have hi0 : i = 0 := by
    by_contra hi_pos
    -- `seq i = seq j` (`1 ≤ i < j`). Its neighbors include `seq (i - 1)`, `seq (i + 1)`, and `seq (j - 1)`.
    -- By `hseq_nbrs (i - 1)`, `seq (j - 1)` must equal `seq (i - 1)` or `seq (i + 1)`!
    have hadj_ji : H.Adj (seq i) (seq (j - 1)) := by
      rw [hseq_ij]
      have h1 : j - 1 + 1 = j := by omega
      exact (h1 ▸ hseq_adj (j - 1)).symm
    have h1 : i - 1 + 1 = i := by omega
    have h2 : i - 1 + 2 = i + 1 := by omega
    have hnbr := hseq_nbrs (i - 1) (seq (j - 1)) (h1.symm ▸ hadj_ji)
    rw [h2] at hnbr
    rcases hnbr with hprev | hnext
    · -- `seq (j - 1) = seq (i - 1)`, contradicting minimality of `j` (since `i - 1 < j - 1 < j`)!
      exact hj_min (i - 1) (j - 1) (by omega) (by omega) hprev.symm
    · -- `seq (j - 1) = seq (i + 1)`: either `j - 1 = i + 1` (contradicts `hseq_ne2`) or `i + 1 < j - 1 < j` (contradicts `hj_min`)!
      by_cases heq_idx : i + 1 = j - 1
      · have : j = i + 2 := by omega
        rw [this] at hseq_ij; exact hseq_ne2 i hseq_ij.symm
      · by_cases hlt : i + 1 < j - 1
        · exact hj_min (i + 1) (j - 1) hlt (by omega) hnext.symm
        · -- `j - 1 = i`, impossible since `H.Adj (seq (j - 1)) (seq j)` and `seq i = seq j`!
          have : j = i + 1 := by omega
          rw [this] at hseq_ij; exact (hseq_adj i).ne hseq_ij
  subst hi0
  -- So `seq 0, seq 1, ..., seq (j - 1)` is a simple cycle of length `j` (`j ≤ m`)!
  -- Show `5 ≤ j` (using no loops, no 2-cycles, no C_3, no C_4)!
  have hj5 : 5 ≤ j := by
    by_contra hlt
    have hcases : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
    rcases hcases with h1 | h2 | h3 | h4
    · rw [h1] at hseq_ij; exact (hseq_adj 0).ne hseq_ij
    · rw [h2] at hseq_ij; exact hseq_ne2 0 hseq_ij.symm
    · rw [h3] at hseq_ij; exact hnoC3 (seq 0) (seq 1) (seq 2) (hseq_adj 0) (hseq_adj 1) (hseq_ij.symm ▸ (hseq_adj 2).symm)
    · rw [h4] at hseq_ij
      exact hnoC4 (seq 0) (seq 1) (seq 2) (seq 3) (hj_min 0 2 (by omega) (by omega))
        (hj_min 1 3 (by omega) (by omega)) (hseq_adj 0) (hseq_adj 1) (hseq_adj 2) (hseq_ij ▸ hseq_adj 3)
  -- Show `j = m`! (If `j < m`, the remaining `m - j ≤ 4` vertices form a 2-regular girth ≥ 5 graph, impossible!)
  have hjm : j = m := by
    by_contra hne
    have hj_lt : j < m := by omega
    -- Let `C = {seq 0, ..., seq (j - 1)}` (`|C| = j`). Every vertex in `C` ALREADY has 2 neighbors in `C`!
    let C : Finset (Fin m) := (Finset.range j).image seq
    have hC_card : C.card = j := by
      have hinj : Set.InjOn seq (Finset.range j : Set ℕ) := by
        intro a ha b hb hab; by_contra hne_ab
        have ha' : a < j := Finset.mem_range.mp ha
        have hb' : b < j := Finset.mem_range.mp hb
        rcases lt_or_gt_of_ne hne_ab with h | h
        · exact hj_min a b h hb' hab
        · exact hj_min b a h ha' hab.symm
      rw [Finset.card_image_of_injOn hinj, Finset.card_range]
    -- Every vertex of `Cᶜ` has NO neighbor in `C` (since every `v ∈ C` already has 2 distinct neighbors in `C`)!
    have hC_closed : ∀ v ∈ C, ∀ w : Fin m, H.Adj v w → w ∈ C := by
      intro v hv w hvw
      rcases Finset.mem_image.mp hv with ⟨t, ht, rfl⟩
      have ht_lt : t < j := Finset.mem_range.mp ht
      by_cases ht0 : t = 0
      · subst ht0
        -- Neighbors of `seq 0` are `seq 1` and `seq (j - 1)` (both in `C`!)
        have h1 : seq 1 ∈ C := Finset.mem_image.mpr ⟨1, Finset.mem_range.mpr (by omega), rfl⟩
        have h2 : seq (j - 1) ∈ C := Finset.mem_image.mpr ⟨j - 1, Finset.mem_range.mpr (by omega), rfl⟩
        have hne12 : seq 1 ≠ seq (j - 1) := hj_min 1 (j - 1) (by omega) (by omega)
        have hadj1 : H.Adj (seq 0) (seq 1) := hseq_adj 0
        have hadj2 : H.Adj (seq 0) (seq (j - 1)) := by
          rw [hseq_ij]; have hjeq : j - 1 + 1 = j := by omega
          have := (hseq_adj (j - 1)).symm; rwa [hjeq] at this
        obtain ⟨next, _, _, hall⟩ := hother (seq 0) (seq 1) hadj1
        have hnext_eq : next = seq (j - 1) := (hall (seq (j - 1)) hadj2).resolve_left hne12.symm |>.symm
        rcases hall w hvw with rfl | rfl
        · exact h1
        · rw [hnext_eq]; exact h2
      · have ht1 : t - 1 + 1 = t := by omega
        have ht2 : t - 1 + 2 = t + 1 := by omega
        have hnbr := hseq_nbrs (t - 1) w (ht1.symm ▸ hvw)
        rw [ht2] at hnbr
        rcases hnbr with rfl | rfl
        · exact Finset.mem_image.mpr ⟨t - 1, Finset.mem_range.mpr (by omega), rfl⟩
        · by_cases htj : t + 1 = j
          · rw [htj, ← hseq_ij]; exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩
          · exact Finset.mem_image.mpr ⟨t + 1, Finset.mem_range.mpr (by omega), rfl⟩
    -- Pick a vertex `x ∈ Cᶜ` (`|Cᶜ| = m - j ≤ 4`). Since `x` has 2 neighbors `y, z ∈ Cᶜ`, and `y` has
    -- a second neighbor `w ∈ Cᶜ \ {x, y}`, `w ≠ z` (no C_3), so `{x, y, z, w} ⊆ Cᶜ` (`|Cᶜ| = 4`),
    -- and `z`'s second neighbor in `Cᶜ` must be `w`, forming a `C_4 = x - y - w - z - x`!!
    have hCc_card : Cᶜ.card = m - j := by rw [Finset.card_compl, Fintype.card_fin, hC_card]
    obtain ⟨x, hxCc⟩ := Finset.card_pos.mp (by omega : 0 < Cᶜ.card)
    have hNx_sub : Finset.univ.filter (fun w : Fin m => H.Adj x w) ⊆ Cᶜ := by
      intro w hw; rw [Finset.mem_compl]; intro hwC
      exact (Finset.mem_compl.mp hxCc) (hC_closed w hwC x (Finset.mem_filter.mp hw).2.symm)
    obtain ⟨y, hy_mem⟩ := Finset.card_pos.mp (by rw [hreg x]; omega : 0 < (Finset.univ.filter (fun w : Fin m => H.Adj x w)).card)
    have hxy : H.Adj x y := (Finset.mem_filter.mp hy_mem).2
    obtain ⟨z, hxz, hzy, _⟩ := hother x y hxy
    have hyCc : y ∈ Cᶜ := hNx_sub hy_mem
    have hzCc : z ∈ Cᶜ := hNx_sub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxz⟩)
    obtain ⟨w, hyw, hwx, _⟩ := hother y x hxy.symm
    have hwCc : w ∈ Cᶜ := by
      rw [Finset.mem_compl]; intro hwC; exact (Finset.mem_compl.mp hyCc) (hC_closed w hwC y hyw.symm)
    have hwz : w ≠ z := fun h => hnoC3 x y z hxy (h ▸ hyw) hxz
    -- `{x, y, z, w} ⊆ Cᶜ` are 4 distinct vertices, so `Cᶜ = {x, y, z, w}`!
    have h4sub : ({x, y, z, w} : Finset (Fin m)) ⊆ Cᶜ := by
      intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl <;> assumption
    have h4card : ({x, y, z, w} : Finset (Fin m)).card = 4 := by
      simp [hxy.ne, hxz.ne, hwx.symm, hzy.symm, hyw.ne, hwz.symm]
    have hCc_eq : Cᶜ = {x, y, z, w} := (Finset.eq_of_subset_of_card_le h4sub (by omega)).symm
    -- Now `z` has a second neighbor `u ≠ x` in `Cᶜ = {x, y, z, w}`; `u ≠ z` (loopless), `u ≠ y` (no C_3), so `u = w` ⇒ `C_4`!
    obtain ⟨u, hzu, hux, _⟩ := hother z x hxz.symm
    have huCc : u ∈ Cᶜ := by
      rw [Finset.mem_compl]; intro huC; exact (Finset.mem_compl.mp hzCc) (hC_closed u huC z hzu.symm)
    rw [hCc_eq] at huCc
    simp only [Finset.mem_insert, Finset.mem_singleton] at huCc
    rcases huCc with hu | hu | hu | hu
    · exact hux hu
    · exact hnoC3 x y z hxy (hu ▸ hzu.symm) hxz
    · exact hzu.ne hu.symm
    · exact hnoC4 x y w z hwx.symm hzy.symm hxy hyw (hu ▸ hzu.symm) hxz.symm
  -- Now `j = m`, so `k ↦ seq k.val` is a bijection `Fin m ≃ Fin m`!
  have hfn_inj : Function.Injective (fun k : Fin m => seq k.val) := by
    intro a b hab; by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
    · exact hj_min a.val b.val h (by have := b.isLt; omega) hab
    · exact hj_min b.val a.val h (by have := a.isLt; omega) hab.symm
  let π : Fin m ≃ Fin m := Equiv.ofBijective (fun k : Fin m => seq k.val)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hfn_inj, rfl⟩)
  refine ⟨π, fun a b => ?_⟩
  -- Helper: `H.Adj (π a) (π (a + 1))` for all `a : Fin m`!
  have h1val : (1 : Fin m).val = 1 := by change 1 % m = 1; exact Nat.mod_eq_of_lt (by omega)
  have hstep_adj : ∀ t : Fin m, H.Adj (π t) (π (t + 1)) := by
    intro t
    change H.Adj (seq t.val) (seq (t + 1).val)
    by_cases hlast : t.val + 1 = m
    · have hval : (t + 1).val = 0 := by rw [Fin.val_add, h1val, hlast, Nat.mod_self]
      rw [hval, hseq_ij, hjm]
      have hadj := hseq_adj t.val
      rwa [hlast] at hadj
    · have hval : (t + 1).val = t.val + 1 := by
        rw [Fin.val_add, h1val, Nat.mod_eq_of_lt (by have := t.isLt; omega)]
      rw [hval]; exact hseq_adj t.val
  constructor
  · intro hab
    have h1 : H.Adj (π a) (π (a + 1)) := hstep_adj a
    have h2 : H.Adj (π a) (π (a - 1)) := by
      have htmp := hstep_adj (a - 1)
      rw [sub_add_cancel] at htmp
      exact htmp.symm
    have hne12 : π (a + 1) ≠ π (a - 1) := by
      intro h; have heq := π.injective h
      have h0 : (1 : Fin m) + 1 = 0 := by
        have := congrArg (fun z => z - a + 1) heq
        simpa [add_sub_cancel_left, sub_add_cancel] using this
      have hv := congrArg Fin.val h0
      rw [Fin.val_add, h1val, Fin.val_zero, Nat.mod_eq_of_lt (by omega)] at hv; omega
    obtain ⟨next, _, _, hall⟩ := hother (π a) (π (a + 1)) h1
    have hnext_eq : next = π (a - 1) := (hall (π (a - 1)) h2).resolve_left hne12.symm |>.symm
    rcases hall (π b) hab with h | h
    · left; exact π.injective h
    · right; rw [hnext_eq] at h
      have hba : b = a - 1 := π.injective h
      rw [hba, sub_add_cancel]
  · rintro (rfl | rfl)
    · exact hstep_adj a
    · exact (hstep_adj b).symm

end Erdos628TwoRegularGirth5Cycle


namespace Erdos628DCK8Deg9Complete

open Finset SimpleGraph
open scoped Classical

/-- Helper: given a subset `S ⊆ Nu` of size `m` (`5 ≤ m ≤ 9`) such that every `x ∈ S` has
non-neighbor degree `2` inside `S` (and all non-neighbors of `x` in `Nu` lie in `S`),
`G[S]` is isomorphic to `K_m - C_m`! -/
private lemma sub_nbr_is_Km_minus_Cm {n m : ℕ} [NeZero m] (hm5 : 5 ≤ m) (hm9 : m ≤ 9)
    (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable 7)
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable 6)
    (u : Fin n) (S : Finset (Fin n)) (hScard : S.card = m)
    (hSsub : ∀ v ∈ S, G.Adj u v)
    (hSclosed : ∀ v ∈ S, ∀ z : Fin n, G.Adj u z → z ≠ v → ¬ G.Adj v z → z ∈ S)
    (hSreg : ∀ v ∈ S, (S.filter (fun z => z ≠ v ∧ ¬ G.Adj v z)).card = 2) :
    ∃ e : Fin m → Fin n,
      Function.Injective e ∧
      (∀ i : Fin m, e i ∈ S) ∧
      (∀ v ∈ S, ∃ i : Fin m, e i = v) ∧
      (∀ i j : Fin m, i ≠ j → (G.Adj (e i) (e j) ↔ j ≠ i + 1 ∧ i ≠ j + 1)) := by
  let e0 : Fin m ≃ S := (Finset.equivFinOfCardEq hScard).symm
  let H : SimpleGraph (Fin m) :=
    { Adj := fun i j => i ≠ j ∧ ¬ G.Adj (e0 i).1 (e0 j).1
      symm := ⟨fun _ _ ⟨hne, hnadj⟩ => ⟨hne.symm, fun h => hnadj h.symm⟩⟩
      loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩ }
  have hreg : ∀ i : Fin m, (Finset.univ.filter (fun j : Fin m => H.Adj i j)).card = 2 := by
    intro i
    have hcard_eq : (Finset.univ.filter (fun j : Fin m => H.Adj i j)).card =
        (S.filter (fun z => z ≠ (e0 i).1 ∧ ¬ G.Adj (e0 i).1 z)).card := by
      refine Finset.card_bij (fun j _ => (e0 j).1) ?_ ?_ ?_
      · intro j hj
        obtain ⟨hij, hnadj⟩ := (Finset.mem_filter.mp hj).2
        refine Finset.mem_filter.mpr ⟨(e0 j).2, ?_, hnadj⟩
        exact fun h => hij (e0.injective (Subtype.ext h.symm))
      · intro j₁ _ j₂ _ heq
        exact e0.injective (Subtype.ext heq)
      · intro z hz
        obtain ⟨hzS, hzi, hniz⟩ := Finset.mem_filter.mp hz
        let j := e0.symm ⟨z, hzS⟩
        have hjval : (e0 j).1 = z := congrArg Subtype.val (e0.apply_symm_apply _)
        refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hjval.symm ▸ hniz⟩, hjval⟩
        exact fun h => hzi (by rw [← hjval, ← h])
    rw [hcard_eq]
    exact hSreg (e0 i).1 (e0 i).2
  have hall : ∀ (x y₁ y₂ : Fin m), y₁ ≠ y₂ → H.Adj x y₁ → H.Adj x y₂ →
      ∀ z : Fin n, G.Adj u z → z ≠ (e0 y₁).1 → z ≠ (e0 x).1 → z ≠ (e0 y₂).1 → G.Adj (e0 x).1 z := by
    intro x y₁ y₂ hy12 hxy1 hxy2 z huz hzy1 hzx hzy2
    by_contra hnxz
    have hzS : z ∈ S := hSclosed (e0 x).1 (e0 x).2 z huz hzx hnxz
    let j := e0.symm ⟨z, hzS⟩
    have hjval : (e0 j).1 = z := congrArg Subtype.val (e0.apply_symm_apply _)
    have hxj : H.Adj x j := ⟨fun h => hzx (hjval ▸ h ▸ rfl), hjval.symm ▸ hnxz⟩
    have hsub : ({y₁, y₂} : Finset (Fin m)) ⊆ Finset.univ.filter (fun w => H.Adj x w) := by
      intro t ht; simp at ht; rcases ht with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy1⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy2⟩
    have heq := Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hy12, hreg x])
    have hj_in : j ∈ ({y₁, y₂} : Finset (Fin m)) := by
      rw [heq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxj⟩
    simp at hj_in
    rcases hj_in with rfl | rfl
    · exact hzy1 hjval.symm
    · exact hzy2 hjval.symm
  have hnoC3 : ∀ a b c : Fin m, H.Adj a b → H.Adj b c → ¬ H.Adj a c := by
    intro a b c hab hbc hac
    have hua : G.Adj u (e0 a).1 := hSsub _ (e0 a).2
    have hub : G.Adj u (e0 b).1 := hSsub _ (e0 b).2
    have hba : (e0 b).1 ≠ (e0 a).1 := fun h => hab.1 (e0.injective (Subtype.ext h.symm))
    exact Erdos628DeltaKPlus1.no_non_nbr_C3 (k := 8) (by omega) G hnot hdbl hua hub hba hab.2 hac.2
      (fun z huz hza hzb hzc => hall b a c hac.1 hab.symm hbc z huz hza hzb hzc)
  have hnoC4 : ∀ a b c d : Fin m, a ≠ c → b ≠ d → H.Adj a b → H.Adj b c → H.Adj c d → ¬ H.Adj d a := by
    intro a b c d hac hbd hab hbc hcd hda
    have hua : G.Adj u (e0 a).1 := hSsub _ (e0 a).2
    have hub : G.Adj u (e0 b).1 := hSsub _ (e0 b).2
    have hud : G.Adj u (e0 d).1 := hSsub _ (e0 d).2
    have hba : (e0 b).1 ≠ (e0 a).1 := fun h => hab.1 (e0.injective (Subtype.ext h.symm))
    have hda_ne : (e0 d).1 ≠ (e0 a).1 := fun h => hda.1 (e0.injective (Subtype.ext h))
    have hbd_adj : G.Adj (e0 b).1 (e0 d).1 := by
      by_contra hnbd
      exact hnoC3 a b d hab ⟨hbd, hnbd⟩ hda.symm
    exact Erdos628DeltaKPlus1.no_non_nbr_C4 (k := 8) (by omega) G hnot hdbl hua hub hud hba hda_ne hbd_adj
      hab.2 (fun h => hda.2 h.symm)
      (fun z huz hza hzb hzc _ => hall b a c hac hab.symm hbc z huz hza hzb hzc)
      (fun z huz hza _ hzc hzd => hall d a c hac hda hcd.symm z huz hza hzd hzc)
  obtain ⟨π, hπ⟩ := Erdos628TwoRegularGirth5Cycle.two_regular_girth5_is_cycle hm5 hm9 H (fun v => by convert hreg v) hnoC3 hnoC4
  let e : Fin m → Fin n := fun i => (e0 (π i)).1
  refine ⟨e, fun i j hij => π.injective (e0.injective (Subtype.ext hij)),
    fun i => (e0 (π i)).2,
    fun v hv => ⟨π.symm (e0.symm ⟨v, hv⟩), by dsimp only [e]; rw [π.apply_symm_apply, e0.apply_symm_apply]⟩,
    fun i j hij => ?_⟩
  have hiff := hπ i j
  have hne : π i ≠ π j := fun h => hij (π.injective h)
  change G.Adj (e0 (π i)).1 (e0 (π j)).1 ↔ j ≠ i + 1 ∧ i ≠ j + 1
  constructor
  · intro hadj
    have hnotH : ¬ H.Adj (π i) (π j) := fun h => h.2 hadj
    rw [hiff] at hnotH
    push Not at hnotH
    exact hnotH
  · intro ⟨h1, h2⟩
    by_contra hnadj
    have hH : H.Adj (π i) (π j) := ⟨hne, hnadj⟩
    rcases hiff.mp hH with rfl | rfl
    · exact h1 rfl
    · exact h2 rfl

/-- **MASTER THEOREM (`dc_k8_deg9_nbr_is_K9_C9_or_apex_K8_C8`)**:
For ALL `n ∈ ℕ` (with NO claw-free assumption!), in ANY `8`-chromatic double-critical graph `G`,
every degree-`9` vertex `u` whose non-neighborhood `B(u)` contains an edge has EITHER:
- **`G[N(u)] ≅ K_9 - C_9`**, OR
- **`G[N(u)] ≅ K_1 + (K_8 - C_8)`**! -/
theorem dc_k8_deg9_nbr_is_K9_C9_or_apex_K8_C8 {n : ℕ} (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable 7)
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable 6)
    (u : Fin n) (hdeg9 : (Finset.univ.filter (fun v : Fin n => G.Adj u v)).card = 9)
    {w z : Fin n} (hwu : w ≠ u) (hnw : ¬ G.Adj u w) (hzu : z ≠ u) (hnz : ¬ G.Adj u z) (hwz : G.Adj w z) :
    (∃ e : Fin 9 → Fin n,
      Function.Injective e ∧
      (∀ i : Fin 9, G.Adj u (e i)) ∧
      (∀ v : Fin n, G.Adj u v → ∃ i : Fin 9, e i = v) ∧
      (∀ i j : Fin 9, i ≠ j → (G.Adj (e i) (e j) ↔ j ≠ i + 1 ∧ i ≠ j + 1))) ∨
    (∃ a : Fin n, ∃ e : Fin 8 → Fin n,
      G.Adj u a ∧
      Function.Injective e ∧
      (∀ i : Fin 8, G.Adj u (e i)) ∧
      (∀ i : Fin 8, e i ≠ a) ∧
      (∀ i : Fin 8, G.Adj a (e i)) ∧
      (∀ v : Fin n, G.Adj u v → v = a ∨ ∃ i : Fin 8, e i = v) ∧
      (∀ i j : Fin 8, i ≠ j → (G.Adj (e i) (e j) ↔ j ≠ i + 1 ∧ i ≠ j + 1))) := by
  let Nu := Finset.univ.filter (fun v : Fin n => G.Adj u v)
  let A := Nu.filter (fun x => ∀ y ∈ Nu, y ≠ x → G.Adj x y)
  obtain ⟨c5⟩ := Erdos628DCOutsideChromaticGe3.dc_nbr_is_k_sub_3_colorable (k := 8) (by omega) G hdbl u hwu hnw hzu hnz hwz
  have hA_le1 : A.card ≤ 1 := by
    have h := Erdos628DCMasterSandwich.dc_deg_k_plus_1_local_apex_count_le_k_sub_7 (k := 8) (by omega)
      G hnot hdbl u hdeg9 c5
    dsimp only at h
    have hEq : A.card = ((Finset.univ.filter (fun v : Fin n => G.Adj u v)).filter
        (fun w => ∀ x ∈ Finset.univ.filter (fun v : Fin n => G.Adj u v), x ≠ w → G.Adj w x)).card := by
      congr 1
    omega
  -- Helper: any `v ∈ Nu \ A` has non-neighbor degree `= 2` in `Nu`!
  have hnon_eq2 : ∀ v ∈ Nu, v ∉ A →
      (Nu.filter (fun y => y ≠ v ∧ ¬ G.Adj v y)).card = 2 := by
    intro v hvNu hvNotA
    have huv : G.Adj u v := (Finset.mem_filter.mp hvNu).2
    let non := Finset.univ.filter (fun y : Fin n => G.Adj u y ∧ y ≠ v ∧ ¬ G.Adj v y)
    have hnon_eq : Nu.filter (fun y => y ≠ v ∧ ¬ G.Adj v y) = non := by
      ext y; simp only [Nu, non, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hnon_eq]
    have hle2 : non.card ≤ 2 :=
      Erdos628DeltaKPlus1.non_nbr_deg_le_two (k := 8) (by omega) G hnot hdbl hdeg9 huv
    have hge1 : 1 ≤ non.card := by
      by_contra h0
      have hcard0 : non.card = 0 := by omega
      apply hvNotA
      refine Finset.mem_filter.mpr ⟨hvNu, fun y hyNu hyne => ?_⟩
      by_contra hnadj
      have hy_mem : y ∈ non := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hyNu).2, hyne, hnadj⟩
      have hpos : 0 < non.card := Finset.card_pos.mpr ⟨y, hy_mem⟩
      omega
    have hne1 : non.card ≠ 1 := by
      intro h1
      obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp h1
      have hx_mem : x ∈ non := by rw [hx_eq]; simp
      obtain ⟨hux, hxv, hnvx⟩ := (Finset.mem_filter.mp hx_mem).2
      exact Erdos628DeltaKPlus1.no_non_nbr_deg_one (k := 8) (by omega) G hnot hdbl hux huv hxv.symm
        (fun h => hnvx h.symm)
        (fun y huy hyv hyx => by
          by_contra hnvy
          have hy_mem : y ∈ non := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huy, hyv, hnvy⟩
          rw [hx_eq, Finset.mem_singleton] at hy_mem
          exact hyx hy_mem)
    omega
  by_cases hA0 : A.card = 0
  · left
    obtain ⟨e, hinj, hmem, hcov, hadj⟩ :=
      sub_nbr_is_Km_minus_Cm (m := 9) (by omega) (by omega) G hnot hdbl u Nu hdeg9
        (fun v hv => (Finset.mem_filter.mp hv).2)
        (fun _ _ y huy _ _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, huy⟩)
        (fun v hv => hnon_eq2 v hv (fun hvA => by
          have := Finset.card_pos.mpr ⟨v, hvA⟩; omega))
    exact ⟨e, hinj, fun i => (Finset.mem_filter.mp (hmem i)).2,
      fun v huv => hcov v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩), hadj⟩
  · right
    have hA1 : A.card = 1 := by omega
    obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp hA1
    have ha_mem : a ∈ A := by rw [ha_eq]; simp
    have haNu : a ∈ Nu := (Finset.mem_filter.mp ha_mem).1
    have hua : G.Adj u a := (Finset.mem_filter.mp haNu).2
    have ha_apex : ∀ y ∈ Nu, y ≠ a → G.Adj a y := (Finset.mem_filter.mp ha_mem).2
    let S := Nu.erase a
    have hScard : S.card = 8 := by rw [Finset.card_erase_of_mem haNu, hdeg9]
    have hSsub : ∀ v ∈ S, G.Adj u v := fun v hv => (Finset.mem_filter.mp (Finset.mem_erase.mp hv).2).2
    have hSclosed : ∀ v ∈ S, ∀ y : Fin n, G.Adj u y → y ≠ v → ¬ G.Adj v y → y ∈ S := by
      intro v hv y huy hyv hnvy
      have hvNu : v ∈ Nu := (Finset.mem_erase.mp hv).2
      have hne_a : y ≠ a := by
        intro hya; subst hya
        exact hnvy (ha_apex v hvNu (Finset.mem_erase.mp hv).1).symm
      exact Finset.mem_erase.mpr ⟨hne_a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huy⟩⟩
    have hSreg : ∀ v ∈ S, (S.filter (fun y => y ≠ v ∧ ¬ G.Adj v y)).card = 2 := by
      intro v hv
      have hvNu : v ∈ Nu := (Finset.mem_erase.mp hv).2
      have hvNotA : v ∉ A := by rw [ha_eq, Finset.mem_singleton]; exact (Finset.mem_erase.mp hv).1
      have hfeq : S.filter (fun y => y ≠ v ∧ ¬ G.Adj v y) = Nu.filter (fun y => y ≠ v ∧ ¬ G.Adj v y) := by
        ext y; simp only [S, Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro ⟨⟨_, hyNu⟩, h⟩; exact ⟨hyNu, h⟩
        · rintro ⟨hyNu, hyv, hnvy⟩
          refine ⟨⟨?_, hyNu⟩, hyv, hnvy⟩
          intro hya; subst hya
          exact hnvy (ha_apex v hvNu (Finset.mem_erase.mp hv).1).symm
      rw [hfeq]
      exact hnon_eq2 v hvNu hvNotA
    obtain ⟨e, hinj, hmem, hcov, hadj⟩ :=
      sub_nbr_is_Km_minus_Cm (m := 8) (by omega) (by omega) G hnot hdbl u S hScard hSsub hSclosed hSreg
    refine ⟨a, e, hua, hinj, fun i => hSsub _ (hmem i),
      fun i => (Finset.mem_erase.mp (hmem i)).1,
      fun i => ha_apex _ (Finset.mem_erase.mp (hmem i)).2 (Finset.mem_erase.mp (hmem i)).1,
      fun v huv => ?_, hadj⟩
    by_cases hva : v = a
    · exact Or.inl hva
    · right
      exact hcov v (Finset.mem_erase.mpr ⟨hva, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩⟩)

/-- **COROLLARY (`dc_k8_no_adj_K9_minus_C9` — Pure Algebraic All-`n` Proof for `k = 8`!)**:
For ALL `n ∈ ℕ` (with NO claw-free assumption!), in ANY `8`-chromatic double-critical graph `G`,
NO TWO ADJACENT vertices `u, v` can both have `G[N(u)] ≅ K_9 - C_9` and `G[N(v)] ≅ K_9 - C_9`! -/
theorem dc_k8_no_adj_K9_minus_C9 {n : ℕ} (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable 7)
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable 6)
    {u v : Fin n} (huv : G.Adj u v)
    (e0 : Fin 9 → Fin n) (he0_inj : Function.Injective e0)
    (he0_nbr : ∀ i : Fin 9, G.Adj u (e0 i))
    (he0_cov : ∀ x : Fin n, G.Adj u x → ∃ i : Fin 9, e0 i = x)
    (he0_adj : ∀ i j : Fin 9, i ≠ j → (G.Adj (e0 i) (e0 j) ↔ j ≠ i + 1 ∧ i ≠ j + 1))
    (f : Fin 9 → Fin n) (hf_inj : Function.Injective f)
    (hf_nbr : ∀ i : Fin 9, G.Adj v (f i))
    (hf_cov : ∀ x : Fin n, G.Adj v x → ∃ i : Fin 9, f i = x)
    (hf_adj : ∀ i j : Fin 9, i ≠ j → (G.Adj (f i) (f j) ↔ j ≠ i + 1 ∧ i ≠ j + 1)) :
    False := by
  obtain ⟨iv, hiv⟩ := he0_cov v huv
  let e : Fin 9 → Fin n := fun i => e0 (iv + i)
  have he_inj : Function.Injective e := fun i j hij => add_left_cancel (he0_inj hij)
  have he_nbr : ∀ i : Fin 9, G.Adj u (e i) := fun i => he0_nbr (iv + i)
  have he_cov : ∀ x : Fin n, G.Adj u x → ∃ i : Fin 9, e i = x := by
    intro x hux; obtain ⟨j, hj⟩ := he0_cov x hux
    exact ⟨j - iv, by dsimp only [e]; rw [add_sub_cancel]; exact hj⟩
  have he_adj : ∀ i j : Fin 9, i ≠ j → (G.Adj (e i) (e j) ↔ j ≠ i + 1 ∧ i ≠ j + 1) := by
    intro i j hij
    have h1 := he0_adj (iv + i) (iv + j) (fun h => hij (add_left_cancel h))
    have ha : iv + j ≠ iv + i + 1 ↔ j ≠ i + 1 := by rw [add_assoc]; exact not_congr add_left_cancel_iff
    have hb : iv + i ≠ iv + j + 1 ↔ i ≠ j + 1 := by rw [add_assoc]; exact not_congr add_left_cancel_iff
    rwa [ha, hb] at h1
  have he0_eq_v : e 0 = v := by dsimp only [e]; rw [add_zero]; exact hiv
  obtain ⟨iu, hiu⟩ := hf_cov u huv.symm
  let f' : Fin 9 → Fin n := fun i => f (iu + i)
  have hf'_inj : Function.Injective f' := fun i j hij => add_left_cancel (hf_inj hij)
  have hf'_nbr : ∀ i : Fin 9, G.Adj v (f' i) := fun i => hf_nbr (iu + i)
  have hf'_cov : ∀ x : Fin n, G.Adj v x → ∃ i : Fin 9, f' i = x := by
    intro x hvx; obtain ⟨j, hj⟩ := hf_cov x hvx
    exact ⟨j - iu, by dsimp only [f']; rw [add_sub_cancel]; exact hj⟩
  have hf'_adj : ∀ i j : Fin 9, i ≠ j → (G.Adj (f' i) (f' j) ↔ j ≠ i + 1 ∧ i ≠ j + 1) := by
    intro i j hij
    have h1 := hf_adj (iu + i) (iu + j) (fun h => hij (add_left_cancel h))
    have ha : iu + j ≠ iu + i + 1 ↔ j ≠ i + 1 := by rw [add_assoc]; exact not_congr add_left_cancel_iff
    have hb : iu + i ≠ iu + j + 1 ↔ i ≠ j + 1 := by rw [add_assoc]; exact not_congr add_left_cancel_iff
    rwa [ha, hb] at h1
  have hf'0_eq_u : f' 0 = u := by dsimp only [f']; rw [add_zero]; exact hiu
  have hb1_ne_u : f' 1 ≠ u := fun h => by
    have := hf'_inj (h.trans hf'0_eq_u.symm); revert this; decide
  have hb1_nadj_u : ¬ G.Adj u (f' 1) := by
    rw [← hf'0_eq_u]; intro hadj; exact ((hf'_adj 0 1 (by decide)).mp hadj).1 (by decide)
  have he_in_f : ∀ i : Fin 9, 2 ≤ i.val → i.val ≤ 7 →
      ∃ j : Fin 9, f' j = e i ∧ 2 ≤ j.val ∧ j.val ≤ 7 := by
    intro i hi2 hi7
    have hv_ei : G.Adj v (e i) := by
      rw [← he0_eq_v]
      exact (he_adj 0 i (by revert hi2 hi7; fin_cases i <;> decide)).mpr
        (by revert hi2 hi7; fin_cases i <;> decide)
    obtain ⟨j, hj⟩ := hf'_cov (e i) hv_ei
    refine ⟨j, hj, ?_, ?_⟩
    · by_contra hlt
      have h01 : j = 0 ∨ j = 1 := by revert hlt; fin_cases j <;> decide
      rcases h01 with rfl | rfl
      · rw [hf'0_eq_u] at hj; exact (he_nbr i).ne hj
      · exact hb1_nadj_u (hj ▸ he_nbr i)
    · by_contra hgt
      have h8 : j = 8 := by revert hgt; fin_cases j <;> decide
      subst h8
      have h8nadj : ¬ G.Adj u (f' 8) := by
        rw [← hf'0_eq_u]; intro hadj
        exact ((hf'_adj 0 8 (by decide)).mp hadj).2 (by decide)
      exact h8nadj (hj ▸ he_nbr i)
  have hf2_adj_u : G.Adj u (f' 2) := by
    rw [← hf'0_eq_u]; exact (hf'_adj 0 2 (by decide)).mpr (by decide)
  obtain ⟨k2, hk2⟩ := he_cov (f' 2) hf2_adj_u
  have hk2_not_018 : k2 ≠ 0 ∧ k2 ≠ 1 ∧ k2 ≠ 8 := by
    refine ⟨?_, ?_, ?_⟩
    · intro h; rw [h, he0_eq_v] at hk2; exact (hf'_nbr 2).ne hk2
    · intro h; rw [h] at hk2
      have hv1 : G.Adj v (e 1) := hk2 ▸ hf'_nbr 2
      rw [← he0_eq_v] at hv1; exact ((he_adj 0 1 (by decide)).mp hv1).1 (by decide)
    · intro h; rw [h] at hk2
      have hv8 : G.Adj v (e 8) := hk2 ▸ hf'_nbr 2
      rw [← he0_eq_v] at hv8; exact ((he_adj 0 8 (by decide)).mp hv8).2 (by decide)
  have hk2_2_or_7 : k2 = 2 ∨ k2 = 7 := by
    by_contra hnot27
    have hk2_mid : k2 = 3 ∨ k2 = 4 ∨ k2 = 5 ∨ k2 = 6 := by
      revert hnot27 hk2_not_018; fin_cases k2 <;> decide
    have hprev_range : 2 ≤ (k2 - 1).val ∧ (k2 - 1).val ≤ 7 := by
      rcases hk2_mid with rfl | rfl | rfl | rfl <;> decide
    have hnext_range : 2 ≤ (k2 + 1).val ∧ (k2 + 1).val ≤ 7 := by
      rcases hk2_mid with rfl | rfl | rfl | rfl <;> decide
    obtain ⟨j1, hj1, hj1_lo, hj1_hi⟩ := he_in_f (k2 - 1) hprev_range.1 hprev_range.2
    obtain ⟨j2, hj2, hj2_lo, hj2_hi⟩ := he_in_f (k2 + 1) hnext_range.1 hnext_range.2
    have h1ne : k2 - 1 ≠ k2 := by rcases hk2_mid with rfl | rfl | rfl | rfl <;> decide
    have h2ne : k2 + 1 ≠ k2 := by rcases hk2_mid with rfl | rfl | rfl | rfl <;> decide
    have h12ne : k2 - 1 ≠ k2 + 1 := by rcases hk2_mid with rfl | rfl | rfl | rfl <;> decide
    have hn1 : ¬ G.Adj (f' 2) (f' j1) := by
      rw [← hk2, hj1]; intro hadj
      exact ((he_adj k2 (k2 - 1) h1ne.symm).mp hadj).2 (by rcases hk2_mid with rfl | rfl | rfl | rfl <;> decide)
    have hn2 : ¬ G.Adj (f' 2) (f' j2) := by
      rw [← hk2, hj2]; intro hadj
      exact ((he_adj k2 (k2 + 1) h2ne.symm).mp hadj).1 (by rcases hk2_mid with rfl | rfl | rfl | rfl <;> decide)
    have hj1_eq3 : j1 = 3 := by
      have hj1_ne2 : j1 ≠ 2 := fun h => h1ne (he_inj (by rw [← hj1, h, ← hk2]))
      by_contra hne3
      exact hn1 ((hf'_adj 2 j1 hj1_ne2.symm).mpr (by revert hj1_lo hj1_hi hj1_ne2 hne3; fin_cases j1 <;> decide))
    have hj2_eq3 : j2 = 3 := by
      have hj2_ne2 : j2 ≠ 2 := fun h => h2ne (he_inj (by rw [← hj2, h, ← hk2]))
      by_contra hne3
      exact hn2 ((hf'_adj 2 j2 hj2_ne2.symm).mpr (by revert hj2_lo hj2_hi hj2_ne2 hne3; fin_cases j2 <;> decide))
    exact h12ne (he_inj (by rw [← hj1, ← hj2, hj1_eq3, hj2_eq3]))
  have hb1_adj_e : ∀ i : Fin 9, 2 ≤ i.val → i.val ≤ 7 → i ≠ k2 → G.Adj (f' 1) (e i) := by
    intro i hi2 hi7 hik2
    obtain ⟨j, hj, hjlo, hjhi⟩ := he_in_f i hi2 hi7
    have hjne2 : j ≠ 2 := fun h => hik2 (he_inj (by rw [← hj, h, ← hk2]))
    rw [← hj]
    exact (hf'_adj 1 j (by revert hjlo hjhi; fin_cases j <;> decide)).mpr
      (by revert hjlo hjhi hjne2; fin_cases j <;> decide)
  rcases hk2_2_or_7 with rfl | rfl
  · exact Erdos628DeltaKPlus1.no_outside_hits_cycle_arc (k := 8) (by omega) G hnot hdbl
      hb1_ne_u hb1_nadj_u e he_inj he_nbr he_cov
      (fun h => ((he_adj 1 0 (by decide)).mp h).2 (by decide))
      (fun h => ((he_adj 1 2 (by decide)).mp h).1 (by decide))
      (fun i hi3 hi7 => (he_adj 0 i (by revert hi3 hi7; fin_cases i <;> decide)).mpr
        (by revert hi3 hi7; fin_cases i <;> decide))
      (by change G.Adj (f' 1) (e 0); rw [he0_eq_v]; exact (hf'_nbr 1).symm)
      (fun i hi3 hi7 => hb1_adj_e i (by omega) hi7 (by revert hi3 hi7; fin_cases i <;> decide))
  · let eR : Fin 9 → Fin n := fun i => e (-i)
    exact Erdos628DeltaKPlus1.no_outside_hits_cycle_arc (k := 8) (by omega) G hnot hdbl
      hb1_ne_u hb1_nadj_u eR
      (fun i j hij => neg_inj.mp (he_inj hij))
      (fun i => he_nbr (-i))
      (fun x hux => by obtain ⟨i, hi⟩ := he_cov x hux; exact ⟨-i, by dsimp only [eR]; rw [neg_neg]; exact hi⟩)
      (by intro h; change G.Adj (e (-1)) (e (-0)) at h; rw [neg_zero] at h; exact ((he_adj (-1) 0 (by decide)).mp h).1 (by decide))
      (by intro h; change G.Adj (e (-1)) (e (-2)) at h; exact ((he_adj (-1) (-2) (by decide)).mp h).2 (by decide))
      (fun i hi3 hi7 => by
        change G.Adj (e (-0)) (e (-i))
        exact (he_adj (-0) (-i) (by revert hi3 hi7; fin_cases i <;> decide)).mpr
          (by revert hi3 hi7; fin_cases i <;> decide))
      (by change G.Adj (f' 1) (e (-0)); rw [neg_zero, he0_eq_v]; exact (hf'_nbr 1).symm)
      (fun i hi3 hi7 => by
        dsimp only [eR]
        exact hb1_adj_e (-i) (by revert hi3 hi7; fin_cases i <;> decide)
          (by revert hi3 hi7; fin_cases i <;> decide) (by revert hi3 hi7; fin_cases i <;> decide))

end Erdos628DCK8Deg9Complete
