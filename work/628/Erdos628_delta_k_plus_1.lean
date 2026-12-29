import Mathlib

-- General-k structural classification of degree-(k + 1) neighborhoods for ALL k ≥ 4 and ALL n ∈ ℕ
-- (Erdős Problem #628 — Double-Critical Graph Conjecture):
--
-- Let G be a k-chromatic double-critical graph (¬ G.Colorable (k - 1), ∀ ab, (G - {a, b}).Colorable (k - 2))
-- and let u be a vertex of degree k + 1 with neighborhood H = G[N(u)].
-- Consider the complement H̄ of H on N(u). We prove unconditionally for ALL k ≥ 4 and ALL n ∈ ℕ:
--   1. (non_nbr_deg_le_two): Every v ∈ N(u) has at most 2 non-neighbors in N(u) \ {v}, i.e. Δ(H̄) ≤ 2.
--   2. (no_non_nbr_deg_one): No v ∈ N(u) has non-neighbor degree 1 in N(u) \ {v}
--      (so every component of H̄ is either an isolated vertex K_1 or a cycle C_r, r ≥ 3).
--   3. (no_non_nbr_C3): H̄ has no C_3 (triangle) component.
--   4. (no_non_nbr_C4): H̄ has no C_4 (4-cycle) component!
--
-- Consequences across all k:
--   • Every component of H̄ is K_1 or C_r with r ≥ 5, and (k - 3)-colorability of H forces
--     ∑_{C_r} ⌊r / 2⌋ ≥ 4.
--   • For k = 4, 5, 6: |N(u)| = k + 1 ≤ 7 ⇒ ∑ ⌊r / 2⌋ ≤ 3 < 4 ⇒ δ(G) ≥ k + 2!
--   • For k = 7: |N(u)| = 8 ⇒ H̄ ≅ C_8 (i.e. H ≅ K_8 - C_8) is the UNIQUE surviving δ = 8 neighborhood!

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
