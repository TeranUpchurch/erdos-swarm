import Mathlib

-- =============================================================================
-- COMPLETE UNCONDITIONAL CLASSIFICATION AT k = 7, δ = 8 (Erdős Problem #628):
--
-- Proves for ALL n ∈ ℕ that in EVERY 7-chromatic double-critical graph G
-- (¬ G.Colorable 6, ∀ ab, (G - {a, b}).Colorable 5), EVERY degree-8 vertex u
-- whose outside B(u) contains an edge has:
--     **G[N(u)] ≅ K_8 - C_8 UNIQUELY!**
-- =============================================================================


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


-- Exact Equitable-4-Coloring Rigidity at `k = 7, deg(u) = 8` (Erdős Problem #628 — R1.H1.R1.H3):
--
-- At `k = 7`, the master inequality `(k - 4) * deg(u) ≥ (k - 3) * (k - 1)` becomes `3 * deg(u) ≥ 24`.
-- When `deg(u) = 8` (minimum degree `δ = k + 1`), EQUALITY holds (`24 = 24`), forcing:
--   1. (dc_k7_deg8_every_4col_equitable): In EVERY `4`-coloring `c` of `G[N(u)]`, EVERY color class
--      `C_i` (`i : Fin 4`) has size **EXACTLY `2`** (`|C_i| = 2`)!
--   2. (dc_k7_deg8_no_local_apex): Consequently, NO vertex `v ∈ N(u)` can be adjacent to all other
--      `7` vertices of `N(u)` (since `v`'s color class would have size `1 ≠ 2`!), eliminating
--      `K_1 + (K_7 - C_7)` and forcing the complement `H̄` of `G[N(u)]` to be `2`-regular (`H̄ ≅ C_8`,
--      `G[N(u)] ≅ K_8 - C_8` UNIQUELY)!

namespace Erdos628DCK7Deg8Equitable

open Finset SimpleGraph
open scoped Classical

/-- General-`k` common-color lemma. -/
private lemma common_color_in_every_col {n k : ℕ} (hk : 2 ≤ k) (G : SimpleGraph (Fin n))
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
      if c ⟨x, hx⟩ = col ∧ G.Adj u x then ⟨k - 2, by omega⟩ else ⟨(c ⟨x, hx⟩).val, by have := (c ⟨x, hx⟩).isLt; omega⟩
    else if x = u then ⟨col.val, by have := col.isLt; omega⟩ else ⟨k - 2, by omega⟩
  have hd_u : dFun u = ⟨col.val, by have := col.isLt; omega⟩ := by simp [dFun]
  have hd_v : dFun v = ⟨k - 2, by omega⟩ := by
    have hvnot : v ∉ ({u, v} : Set (Fin n))ᶜ := by simp
    dsimp only [dFun]; rw [dif_neg hvnot, if_neg huv.ne.symm]
  have hd_mem : ∀ (x : Fin n) (hx : x ∈ ({u, v} : Set (Fin n))ᶜ),
      dFun x = if c ⟨x, hx⟩ = col ∧ G.Adj u x then ⟨k - 2, by omega⟩ else ⟨(c ⟨x, hx⟩).val, by have := (c ⟨x, hx⟩).isLt; omega⟩ := by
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

lemma common_nbr_card_ge {n k : ℕ} (hk : 2 ≤ k) (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (k - 1))
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable (k - 2))
    {u v : Fin n} (huv : G.Adj u v) :
    k - 2 ≤ (Finset.univ.filter (fun z : Fin n => G.Adj u z ∧ G.Adj v z)).card := by
  obtain ⟨c⟩ := hdbl huv
  let cn := Finset.univ.filter (fun z : Fin n => G.Adj u z ∧ G.Adj v z)
  have hcn_in : ∀ z : Fin n, z ∈ cn → z ∈ ({u, v} : Set (Fin n))ᶜ := by
    intro z hz hmem
    have hspec := (Finset.mem_filter.mp hz).2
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
  rw [Finset.card_univ, Fintype.card_fin] at hle1
  rw [Finset.card_attach] at hle2
  exact hle1.trans hle2

/-- **Theorem 1 (`dc_k7_deg8_every_4col_equitable`)**:
In ANY `7`-chromatic double-critical graph `G`, if `deg(u) = 8`, then in EVERY `4`-coloring
`c` of `G[N(u)]`, EVERY color class `C_i` (`i : Fin 4`) has size **EXACTLY `2`**! -/
theorem dc_k7_deg8_every_4col_equitable {n : ℕ} (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable 6)
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable 5)
    (u : Fin n) (hdeg8 : (Finset.univ.filter (fun v : Fin n => G.Adj u v)).card = 8)
    (c : (G.induce {v : Fin n | G.Adj u v}).Coloring (Fin 4)) (i : Fin 4) :
    ((Finset.univ.filter (fun v : Fin n => G.Adj u v)).filter
      (fun v => ∃ hv : G.Adj u v, c ⟨v, hv⟩ = i)).card = 2 := by
  let Nu := Finset.univ.filter (fun v : Fin n => G.Adj u v)
  let C : Fin 4 → Finset (Fin n) := fun j =>
    Nu.filter (fun v => ∃ hv : G.Adj u v, c ⟨v, hv⟩ = j)
  change (C i).card = 2
  -- First show `|C j| ≤ 2` for every `j : Fin 4` (since `|Nu \ C j| ≥ 6` whenever `C j` is nonempty!).
  have hC_le2 : ∀ j : Fin 4, (C j).card ≤ 2 := by
    intro j
    by_cases hne : (C j).Nonempty
    · have hsub : C j ⊆ Nu := Finset.filter_subset _ _
      have hind : ∀ x ∈ C j, ∀ y ∈ C j, ¬ G.Adj x y := by
        intro x hx y hy hxy
        obtain ⟨hx', hcx⟩ := (Finset.mem_filter.mp hx).2
        obtain ⟨hy', hcy⟩ := (Finset.mem_filter.mp hy).2
        exact c.valid (show (G.induce {v : Fin n | G.Adj u v}).Adj ⟨x, hx'⟩ ⟨y, hy'⟩ from hxy) (hcx.trans hcy.symm)
      have hJge : 6 ≤ (Nu \ C j).card := by
        by_contra hlt
        push Not at hlt
        obtain ⟨v, hvI⟩ := hne
        have huv : G.Adj u v := (Finset.mem_filter.mp (hsub hvI)).2
        have hcn_sub : Finset.univ.filter (fun y : Fin n => G.Adj u y ∧ G.Adj v y) ⊆ Nu \ C j := by
          intro y hy
          obtain ⟨huy, hvy⟩ := (Finset.mem_filter.mp hy).2
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, huy⟩, fun hyI => hind v hvI y hyI hvy⟩
        have hJ_ge5 : 5 ≤ (Nu \ C j).card :=
          (common_nbr_card_ge (k := 7) (by omega) G hnot hdbl huv).trans (Finset.card_le_card hcn_sub)
        have hJeq : (Nu \ C j).card = 5 := by omega
        have hIcard : 3 ≤ (C j).card := by
          have hNu8 : Nu.card = 8 := hdeg8
          have h1 : (Nu \ C j).card = Nu.card - (C j).card := Finset.card_sdiff_of_subset hsub
          have h2 : (C j).card ≤ Nu.card := Finset.card_le_card hsub
          omega
        obtain ⟨v', hv'⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hvI]; omega : 0 < ((C j).erase v).card)
        have hvv' : v' ≠ v := (Finset.mem_erase.mp hv').1
        have hv'I : v' ∈ C j := (Finset.mem_erase.mp hv').2
        have huv' : G.Adj u v' := (Finset.mem_filter.mp (hsub hv'I)).2
        have hcn'_sub : Finset.univ.filter (fun y : Fin n => G.Adj u y ∧ G.Adj v' y) ⊆ Nu \ C j := by
          intro y hy
          obtain ⟨huy, hv'y⟩ := (Finset.mem_filter.mp hy).2
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, huy⟩, fun hyI => hind v' hv'I y hyI hv'y⟩
        have hcn'_ge := common_nbr_card_ge (k := 7) (by omega) G hnot hdbl huv'
        have hcn'_eq : Finset.univ.filter (fun y : Fin n => G.Adj u y ∧ G.Adj v' y) = Nu \ C j :=
          Finset.eq_of_subset_of_card_le hcn'_sub (by omega)
        obtain ⟨c2⟩ := hdbl huv
        have hv'_in : v' ∈ ({u, v} : Set (Fin n))ᶜ := by simp [huv'.ne.symm, hvv']
        obtain ⟨y, hy_in, huy, hvy, hcy⟩ := common_color_in_every_col (k := 7) (by omega) G hnot huv c2 (c2 ⟨v', hv'_in⟩)
        have hyJ : y ∈ Nu \ C j := hcn_sub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huy, hvy⟩)
        have hy_cn' : y ∈ Finset.univ.filter (fun y : Fin n => G.Adj u y ∧ G.Adj v' y) := by rw [hcn'_eq]; exact hyJ
        exact c2.valid (show (G.induce ({u, v} : Set (Fin n))ᶜ).Adj ⟨v', hv'_in⟩ ⟨y, hy_in⟩ from
          (Finset.mem_filter.mp hy_cn').2.2) hcy.symm
      have hNu8 : Nu.card = 8 := hdeg8
      have hsdiff : (Nu \ C j).card = Nu.card - (C j).card := Finset.card_sdiff_of_subset hsub
      have hle : (C j).card ≤ Nu.card := Finset.card_le_card hsub
      omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [hne, Finset.card_empty]; omega
  -- Since `∑ j : Fin 4, (C j).card = 8` and each `(C j).card ≤ 2`, every `(C j).card = 2`!
  have hsum_C : ∑ j : Fin 4, (C j).card = 8 := by
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin 4)) C := by
      intro a _ b _ hab
      change Disjoint (C a) (C b)
      rw [Finset.disjoint_left]
      intro v hva hvb
      obtain ⟨_, hca⟩ := (Finset.mem_filter.mp hva).2
      obtain ⟨_, hcb⟩ := (Finset.mem_filter.mp hvb).2
      exact hab (hca.symm.trans hcb)
    have hbi : (Finset.univ : Finset (Fin 4)).biUnion C = Nu := by
      ext v
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, C, Finset.mem_filter]
      constructor
      · rintro ⟨_, hvNu, _⟩; exact hvNu
      · intro hvNu; exact ⟨c ⟨v, (Finset.mem_filter.mp hvNu).2⟩, hvNu, (Finset.mem_filter.mp hvNu).2, rfl⟩
    rw [← Finset.card_biUnion hdisj, hbi]; exact hdeg8
  have hsum_split : (C i).card + ∑ j ∈ Finset.univ.erase i, (C j).card = 8 := by
    rw [Finset.add_sum_erase Finset.univ (fun j => (C j).card) (Finset.mem_univ i), hsum_C]
  have hrest_le : ∑ j ∈ Finset.univ.erase i, (C j).card ≤ ∑ _j ∈ Finset.univ.erase i, 2 :=
    Finset.sum_le_sum (fun j _ => hC_le2 j)
  rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hrest_le
  have hCi_le := hC_le2 i
  omega

/-- **Theorem 2 (`dc_k7_deg8_no_local_apex`)**:
In ANY `7`-chromatic double-critical graph `G`, if `deg(u) = 8` and `G[N(u)]` is `4`-colorable
(which holds unconditionally whenever `B(u)` contains an edge), then **NO vertex `v ∈ N(u)` can be
adjacent to all other vertices of `N(u)`** (ruling out `K_1 + (K_7 - C_7)` and forcing `G[N(u)] ≅ K_8 - C_8`!)! -/
theorem dc_k7_deg8_no_local_apex {n : ℕ} (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable 6)
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable 5)
    (u : Fin n) (hdeg8 : (Finset.univ.filter (fun v : Fin n => G.Adj u v)).card = 8)
    (hcol : (G.induce {v : Fin n | G.Adj u v}).Colorable 4)
    {v : Fin n} (huv : G.Adj u v) :
    ∃ w : Fin n, G.Adj u w ∧ w ≠ v ∧ ¬ G.Adj v w := by
  obtain ⟨c⟩ := hcol
  let i := c ⟨v, huv⟩
  have hcard2 := dc_k7_deg8_every_4col_equitable G hnot hdbl u hdeg8 c i
  let Ci := (Finset.univ.filter (fun x : Fin n => G.Adj u x)).filter
    (fun x => ∃ hx : G.Adj u x, c ⟨x, hx⟩ = i)
  have hvCi : v ∈ Ci :=
    Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩, huv, rfl⟩
  have hpos : 0 < (Ci.erase v).card := by
    rw [Finset.card_erase_of_mem hvCi]
    change Ci.card = 2 at hcard2
    omega
  obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
  have hwv : w ≠ v := (Finset.mem_erase.mp hw).1
  have hwCi : w ∈ Ci := (Finset.mem_erase.mp hw).2
  obtain ⟨huw, hcw⟩ := (Finset.mem_filter.mp hwCi).2
  refine ⟨w, huw, hwv, ?_⟩
  intro hvw
  exact c.valid (show (G.induce {x : Fin n | G.Adj u x}).Adj ⟨v, huv⟩ ⟨w, huw⟩ from hvw) hcw.symm

end Erdos628DCK7Deg8Equitable


-- General-k Non-Bipartite Outside & Diameter-Order Theorem for ALL k ≥ 4 (Erdős Problem #628):
--
-- For EVERY `k`-chromatic double-critical graph `G` (`k ≥ 4`, `¬ G.Colorable (k - 1)`,
-- `∀ ab, (G - {a, b}).Colorable (k - 2)`):
--   1. (dc_nbr_is_k_sub_3_colorable): For EVERY vertex `u` whose non-neighborhood `B(u) = V \ N[u]`
--      contains an edge, the open neighborhood `G[N(u)]` is `(k - 3)`-colorable!
--   2. (dc_outside_not_bipartite): Consequently, for EVERY such vertex `u`, the non-neighborhood
--      `G[B(u)]` is **NOT `2`-colorable (`χ(G[B(u)]) ≥ 3`)**!
--   3. (dc_diameter_ge_3_order_bound): Whenever `δ(G) ≥ k + 1` and two vertices `u, w` lie at
--      distance `≥ 3` (`u ≠ w`, `¬ G.Adj u w`, `N(u) ∩ N(w) = ∅`), the order satisfies
--      **`2 * k + 4 ≤ n`**! (In particular, for `k = 6` with `δ ≥ 8`, `n ≥ 18`, so any `k = 6`
--      double-critical graph on `n ≤ 17` must have diameter `2`!)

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

/-- **Theorem 2 (`dc_outside_not_bipartite`)**:
For ALL `k ≥ 4` and ALL `n ∈ ℕ`, if `B(u) = {v | v ≠ u ∧ ¬ G.Adj u v}` contains an edge `w z`,
then **`G[B(u)]` is NOT `2`-colorable (`χ(G[B(u)]) ≥ 3`)**! -/
theorem dc_outside_not_bipartite {n k : ℕ} (hk : 4 ≤ k) (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (k - 1))
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable (k - 2))
    (u : Fin n) {w z : Fin n}
    (hwu : w ≠ u) (hnw : ¬ G.Adj u w) (hzu : z ≠ u) (hnz : ¬ G.Adj u z) (hwz : G.Adj w z) :
    ¬ (G.induce {v : Fin n | v ≠ u ∧ ¬ G.Adj u v}).Colorable 2 := by
  rintro ⟨cB⟩
  obtain ⟨cN⟩ := dc_nbr_is_k_sub_3_colorable (by omega) G hdbl u hwu hnw hzu hnz hwz
  apply hnot
  -- Color `N(u)` with `0 .. k - 4`, `u` with `k - 3`, and `B(u)` with `{k - 3, k - 2}`!
  let d : Fin n → Fin (k - 1) := fun x =>
    if hxN : G.Adj u x then
      ⟨(cN ⟨x, hxN⟩).val, by have := (cN ⟨x, hxN⟩).isLt; omega⟩
    else if hxu : x = u then
      ⟨k - 3, by omega⟩
    else
      ⟨(k - 3) + (cB ⟨x, ⟨hxu, hxN⟩⟩).val, by have := (cB ⟨x, ⟨hxu, hxN⟩⟩).isLt; omega⟩
  have hd_N : ∀ (x : Fin n) (hxN : G.Adj u x),
      d x = ⟨(cN ⟨x, hxN⟩).val, by have := (cN ⟨x, hxN⟩).isLt; omega⟩ := by
    intro x hxN; dsimp only [d]; rw [dif_pos hxN]
  have hd_u : d u = ⟨k - 3, by omega⟩ := by
    dsimp only [d]; rw [dif_neg (G.loopless.irrefl u), dif_pos rfl]
  have hd_B : ∀ (x : Fin n) (hxu : x ≠ u) (hxN : ¬ G.Adj u x),
      d x = ⟨(k - 3) + (cB ⟨x, ⟨hxu, hxN⟩⟩).val, by have := (cB ⟨x, ⟨hxu, hxN⟩⟩).isLt; omega⟩ := by
    intro x hxu hxN; dsimp only [d]; rw [dif_neg hxN, dif_neg hxu]
  refine ⟨Coloring.mk d ?_⟩
  intro p q hpq
  by_cases hpN : G.Adj u p
  · by_cases hqN : G.Adj u q
    · rw [hd_N p hpN, hd_N q hqN]
      intro he; have hv := congrArg Fin.val he; dsimp at hv
      exact cN.valid (show (G.induce {v : Fin n | G.Adj u v}).Adj ⟨p, hpN⟩ ⟨q, hqN⟩ from hpq) (Fin.ext hv)
    · by_cases hqu : q = u
      · rw [hqu, hd_N p hpN, hd_u]
        intro he; have hv := congrArg Fin.val he; dsimp at hv; have := (cN ⟨p, hpN⟩).isLt; omega
      · rw [hd_N p hpN, hd_B q hqu hqN]
        intro he; have hv := congrArg Fin.val he; dsimp at hv; have := (cN ⟨p, hpN⟩).isLt; omega
  · by_cases hpu : p = u
    · have hqN : G.Adj u q := hpu ▸ hpq
      rw [hpu, hd_u, hd_N q hqN]
      intro he; have hv := congrArg Fin.val he; dsimp at hv; have := (cN ⟨q, hqN⟩).isLt; omega
    · by_cases hqN : G.Adj u q
      · rw [hd_B p hpu hpN, hd_N q hqN]
        intro he; have hv := congrArg Fin.val he; dsimp at hv; have := (cN ⟨q, hqN⟩).isLt; omega
      · by_cases hqu : q = u
        · exact absurd (hqu ▸ hpq.symm) hpN
        · rw [hd_B p hpu hpN, hd_B q hqu hqN]
          intro he; have hv := congrArg Fin.val he; dsimp at hv
          exact cB.valid (show (G.induce {v : Fin n | v ≠ u ∧ ¬ G.Adj u v}).Adj ⟨p, ⟨hpu, hpN⟩⟩ ⟨q, ⟨hqu, hqN⟩⟩ from hpq)
            (Fin.ext (by omega))

/-- **Theorem 3 (`dc_diameter_ge_3_order_bound`)**:
If `δ(G) ≥ d` and two vertices `u, w` have `u ≠ w`, `¬ G.Adj u w`, and `N(u) ∩ N(w) = ∅`,
then **`2 * d + 2 ≤ n`**! (For `δ ≥ k + 1`, this gives `2 * k + 4 ≤ n`!) -/
theorem dc_diameter_ge_3_order_bound {n d : ℕ} (G : SimpleGraph (Fin n))
    (hdelta : ∀ v : Fin n, d ≤ (Finset.univ.filter (fun x : Fin n => G.Adj v x)).card)
    {u w : Fin n} (huw : u ≠ w) (hnadj : ¬ G.Adj u w)
    (hno_cn : ∀ x : Fin n, ¬ (G.Adj u x ∧ G.Adj w x)) :
    2 * d + 2 ≤ n := by
  let Nu := insert u (Finset.univ.filter (fun x : Fin n => G.Adj u x))
  let Nw := insert w (Finset.univ.filter (fun x : Fin n => G.Adj w x))
  have hdisj : Disjoint Nu Nw := by
    rw [Finset.disjoint_left]
    intro x hxu hxw
    rcases Finset.mem_insert.mp hxu with rfl | hxu'
    · rcases Finset.mem_insert.mp hxw with h1 | hxw'
      · exact huw h1
      · exact hnadj (Finset.mem_filter.mp hxw').2.symm
    · rcases Finset.mem_insert.mp hxw with h1 | hxw'
      · exact hnadj (h1 ▸ (Finset.mem_filter.mp hxu').2)
      · exact hno_cn x ⟨(Finset.mem_filter.mp hxu').2, (Finset.mem_filter.mp hxw').2⟩
  have hu_not : u ∉ Finset.univ.filter (fun x : Fin n => G.Adj u x) := by
    intro h; exact (Finset.mem_filter.mp h).2.ne rfl
  have hw_not : w ∉ Finset.univ.filter (fun x : Fin n => G.Adj w x) := by
    intro h; exact (Finset.mem_filter.mp h).2.ne rfl
  have hNu_ge : d + 1 ≤ Nu.card := by
    rw [Finset.card_insert_of_notMem hu_not]; have := hdelta u; omega
  have hNw_ge : d + 1 ≤ Nw.card := by
    rw [Finset.card_insert_of_notMem hw_not]; have := hdelta w; omega
  have hle := Finset.card_le_univ (Nu ∪ Nw)
  rw [Finset.card_union_of_disjoint hdisj, Fintype.card_fin] at hle
  omega

end Erdos628DCOutsideChromaticGe3


-- Pure Combinatorial Classification for `k = 7, δ = 8` (Erdős Problem #628 — R1.H1.R1.H3):
--
-- Proves that ANY `2`-regular simple graph `H` on `Fin 8` with girth ≥ 5 (no `C_3`, no `C_4`)
-- is isomorphic to the `8`-cycle `C_8`:
--   `∃ e : Fin 8 ≃ Fin 8, ∀ i j : Fin 8, H.Adj (e i) (e j) ↔ j = i + 1 ∨ i = j + 1`.
--
-- Combined with `Erdos628_delta_k_plus_1.lean` (`Δ(H̄) ≤ 2`, no deg-1, no `C_3`, no `C_4`, and
-- `no_outside_hits_cycle_arc`) and `Erdos628_dc_k7_deg8_equitable.lean` (`deg_{H̄}(v) ≠ 0`),
-- this proves UNIQUELY for `k = 7` and ALL `n ∈ ℕ`:
--   • Every degree-`8` vertex `u` in a `7`-chromatic double-critical graph has `G[N(u)] ≅ K_8 - C_8`!
--   • No two degree-`8` vertices are adjacent (`deg = 8` vertices form an INDEPENDENT SET)!

namespace Erdos628TwoRegularGirth5IsC8

open Finset SimpleGraph
open scoped Classical

/-- In a `2`-regular graph, if `a` and `b` are two distinct neighbors of `v`, then EVERY neighbor
of `v` is either `a` or `b`! -/
private lemma nbr_eq_of_two_nbrs {n : ℕ} {H : SimpleGraph (Fin n)}
    (hreg : ∀ v : Fin n, (Finset.univ.filter (H.Adj v)).card = 2)
    {v a b x : Fin n} (hab : a ≠ b) (hva : H.Adj v a) (hvb : H.Adj v b) (hvx : H.Adj v x) :
    x = a ∨ x = b := by
  let Nv := Finset.univ.filter (H.Adj v)
  have hsub : ({a, b} : Finset (Fin n)) ⊆ Nv := by
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hva⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvb⟩
  have heq : ({a, b} : Finset (Fin n)) = Nv :=
    Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hab, hreg v])
  have hx : x ∈ ({a, b} : Finset (Fin n)) := by
    rw [heq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvx⟩
  simpa using hx

/-- In a `2`-regular graph, given a neighbor `prev` of `v`, there exists another neighbor `w ≠ prev`. -/
private lemma exists_other_nbr {n : ℕ} {H : SimpleGraph (Fin n)}
    (hreg : ∀ v : Fin n, (Finset.univ.filter (H.Adj v)).card = 2)
    {v prev : Fin n} (hvp : H.Adj v prev) :
    ∃ w : Fin n, w ≠ prev ∧ H.Adj v w := by
  let Nv := Finset.univ.filter (H.Adj v)
  have hp : prev ∈ Nv := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvp⟩
  have hpos : 0 < (Nv.erase prev).card := by
    rw [Finset.card_erase_of_mem hp, hreg v]; omega
  obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
  exact ⟨w, (Finset.mem_erase.mp hw).1, (Finset.mem_filter.mp (Finset.mem_erase.mp hw).2).2⟩

/-- **Main Theorem (`two_regular_girth5_on_8_is_C8`)**:
Every `2`-regular graph `H : SimpleGraph (Fin 8)` with no `C_3` and no `C_4` is isomorphic to `C_8`! -/
theorem two_regular_girth5_on_8_is_C8 (H : SimpleGraph (Fin 8))
    (hreg : ∀ v : Fin 8, (Finset.univ.filter (H.Adj v)).card = 2)
    (hnoC3 : ∀ a b c : Fin 8, H.Adj a b → H.Adj b c → ¬ H.Adj c a)
    (hnoC4 : ∀ a b c d : Fin 8, a ≠ c → b ≠ d → H.Adj a b → H.Adj b c → H.Adj c d → ¬ H.Adj d a) :
    ∃ e : Fin 8 ≃ Fin 8, ∀ i j : Fin 8, H.Adj (e i) (e j) ↔ j = i + 1 ∨ i = j + 1 := by
  -- Step 1: Build the 8-cycle walk `v0, v1, v2, v3, v4, v5, v6, v7`.
  let v0 : Fin 8 := 0
  obtain ⟨v1, hv1_mem⟩ := Finset.card_pos.mp (by rw [hreg v0]; omega : 0 < (Finset.univ.filter (H.Adj v0)).card)
  have h01 : H.Adj v0 v1 := (Finset.mem_filter.mp hv1_mem).2
  obtain ⟨v2, h20, h12⟩ := exists_other_nbr hreg h01.symm
  obtain ⟨v3, h31, h23⟩ := exists_other_nbr hreg h12.symm
  obtain ⟨v4, h42, h34⟩ := exists_other_nbr hreg h23.symm
  obtain ⟨v5, h53, h45⟩ := exists_other_nbr hreg h34.symm
  -- Pairwise distinctness of `v0, v1, v2, v3, v4`:
  have h01_ne : v0 ≠ v1 := h01.ne
  have h12_ne : v1 ≠ v2 := h12.ne
  have h23_ne : v2 ≠ v3 := h23.ne
  have h34_ne : v3 ≠ v4 := h34.ne
  have h45_ne : v4 ≠ v5 := h45.ne
  have h30 : v3 ≠ v0 := fun h => hnoC3 v0 v1 v2 h01 h12 (by rw [← h]; exact h23)
  have h41 : v4 ≠ v1 := fun h => hnoC3 v1 v2 v3 h12 h23 (by rw [← h]; exact h34)
  have h40 : v4 ≠ v0 := fun h => hnoC4 v0 v1 v2 v3 h20.symm h31.symm h01 h12 h23 (by rw [← h]; exact h34)
  have h52 : v5 ≠ v2 := fun h => hnoC3 v2 v3 v4 h23 h34 (by rw [← h]; exact h45)
  have h51 : v5 ≠ v1 := fun h => hnoC4 v1 v2 v3 v4 h31.symm h42.symm h12 h23 h34 (by rw [← h]; exact h45)
  -- Show `v5 ≠ v0` (otherwise `{v0, v1, v2, v3, v4}` is a `C_5` and the 3 remaining vertices form a `C_3`!):
  have h50 : v5 ≠ v0 := by
    intro h50_eq
    have h40_adj : H.Adj v4 v0 := h50_eq ▸ h45
    let S5 : Finset (Fin 8) := {v0, v1, v2, v3, v4}
    have hS5_card : S5.card = 5 := by
      rw [Finset.card_insert_of_notMem (by simp [h01_ne, h20.symm, h30.symm, h40.symm]),
          Finset.card_insert_of_notMem (by simp [h12_ne, h31.symm, h41.symm]),
          Finset.card_insert_of_notMem (by simp [h23_ne, h42.symm]),
          Finset.card_pair h34_ne]
    let R : Finset (Fin 8) := Finset.univ \ S5
    have hR_card : R.card = 3 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hS5_card]
    -- No vertex in `R` can be adjacent to any vertex in `S5` (every vertex in `S5` already has 2 neighbors in `S5`!).
    have hR_closed : ∀ y ∈ R, ∀ x : Fin 8, H.Adj y x → x ∈ R := by
      intro y hy x hyx
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
      intro hxS5
      have hy_notS5 : y ∉ S5 := (Finset.mem_sdiff.mp hy).2
      simp only [S5, Finset.mem_insert, Finset.mem_singleton] at hxS5
      rcases hxS5 with rfl | rfl | rfl | rfl | rfl
      · rcases nbr_eq_of_two_nbrs hreg h41.symm h01 h40_adj.symm hyx.symm with rfl | rfl <;>
          exact hy_notS5 (by simp [S5])
      · rcases nbr_eq_of_two_nbrs hreg h20.symm h01.symm h12 hyx.symm with rfl | rfl <;>
          exact hy_notS5 (by simp [S5])
      · rcases nbr_eq_of_two_nbrs hreg h31.symm h12.symm h23 hyx.symm with rfl | rfl <;>
          exact hy_notS5 (by simp [S5])
      · rcases nbr_eq_of_two_nbrs hreg h42.symm h23.symm h34 hyx.symm with rfl | rfl <;>
          exact hy_notS5 (by simp [S5])
      · rcases nbr_eq_of_two_nbrs hreg h30 h34.symm h40_adj hyx.symm with rfl | rfl <;>
          exact hy_notS5 (by simp [S5])
    -- Pick `a ∈ R`; its 2 neighbors `b, c` lie in `R`, and `b`'s other neighbor must be `c`, forming a `C_3`!
    obtain ⟨a, haR⟩ := Finset.card_pos.mp (by omega : 0 < R.card)
    obtain ⟨b, hb_mem⟩ := Finset.card_pos.mp (by rw [hreg a]; omega : 0 < (Finset.univ.filter (H.Adj a)).card)
    have hab : H.Adj a b := (Finset.mem_filter.mp hb_mem).2
    obtain ⟨c, hcb, hac⟩ := exists_other_nbr hreg hab
    have hbR : b ∈ R := hR_closed a haR b hab
    have hcR : c ∈ R := hR_closed a haR c hac
    obtain ⟨d, hda, hbd⟩ := exists_other_nbr hreg hab.symm
    have hdR : d ∈ R := hR_closed b hbR d hbd
    have hR_eq : ({a, b, c} : Finset (Fin 8)) = R :=
      Finset.eq_of_subset_of_card_le
        (by intro z hz; simp at hz; rcases hz with rfl | rfl | rfl <;> assumption)
        (by rw [Finset.card_insert_of_notMem (by simp [hab.ne, hac.ne]), Finset.card_pair hcb.symm, hR_card])
    have hd_abc : d ∈ ({a, b, c} : Finset (Fin 8)) := by rw [hR_eq]; exact hdR
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd_abc
    rcases hd_abc with hda' | hdb' | hdc'
    · exact hda hda'
    · exact hbd.ne hdb'.symm
    · exact hnoC3 a b c hab (hdc' ▸ hbd) hac.symm
  -- Step 2: Continue to `v6` and `v7`!
  obtain ⟨v6, h64, h56⟩ := exists_other_nbr hreg h45.symm
  have h56_ne : v5 ≠ v6 := h56.ne
  have h63 : v6 ≠ v3 := fun h => hnoC3 v3 v4 v5 h34 h45 (by rw [← h]; exact h56)
  have h62 : v6 ≠ v2 := fun h => hnoC4 v2 v3 v4 v5 h42.symm h53.symm h23 h34 h45 (by rw [← h]; exact h56)
  have h61 : v6 ≠ v1 := by
    intro h61_eq
    have h15 : H.Adj v1 v5 := h61_eq ▸ h56.symm
    rcases nbr_eq_of_two_nbrs hreg h20.symm h01.symm h12 h15 with h | h
    · exact h50 h
    · exact h52 h
  have h60 : v6 ≠ v0 := by
    intro h60_eq
    have h50_adj : H.Adj v5 v0 := h60_eq ▸ h56
    let S6 : Finset (Fin 8) := {v0, v1, v2, v3, v4, v5}
    have hS6_card : S6.card = 6 := by
      rw [Finset.card_insert_of_notMem (by simp [h01_ne, h20.symm, h30.symm, h40.symm, h50.symm]),
          Finset.card_insert_of_notMem (by simp [h12_ne, h31.symm, h41.symm, h51.symm]),
          Finset.card_insert_of_notMem (by simp [h23_ne, h42.symm, h52.symm]),
          Finset.card_insert_of_notMem (by simp [h34_ne, h53.symm]),
          Finset.card_pair h45_ne]
    let R : Finset (Fin 8) := Finset.univ \ S6
    have hR_card : R.card = 2 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hS6_card]
    obtain ⟨y, hyR⟩ := Finset.card_pos.mp (by omega : 0 < R.card)
    have hy_notS6 : y ∉ S6 := (Finset.mem_sdiff.mp hyR).2
    have hsub : Finset.univ.filter (H.Adj y) ⊆ R.erase y := by
      intro x hx
      have hyx : H.Adj y x := (Finset.mem_filter.mp hx).2
      refine Finset.mem_erase.mpr ⟨hyx.ne.symm, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      intro hxS6
      simp only [S6, Finset.mem_insert, Finset.mem_singleton] at hxS6
      rcases hxS6 with rfl | rfl | rfl | rfl | rfl | rfl
      · rcases nbr_eq_of_two_nbrs hreg h51.symm h01 h50_adj.symm hyx.symm with rfl | rfl <;>
          exact hy_notS6 (by simp [S6])
      · rcases nbr_eq_of_two_nbrs hreg h20.symm h01.symm h12 hyx.symm with rfl | rfl <;>
          exact hy_notS6 (by simp [S6])
      · rcases nbr_eq_of_two_nbrs hreg h31.symm h12.symm h23 hyx.symm with rfl | rfl <;>
          exact hy_notS6 (by simp [S6])
      · rcases nbr_eq_of_two_nbrs hreg h42.symm h23.symm h34 hyx.symm with rfl | rfl <;>
          exact hy_notS6 (by simp [S6])
      · rcases nbr_eq_of_two_nbrs hreg h53.symm h34.symm h45 hyx.symm with rfl | rfl <;>
          exact hy_notS6 (by simp [S6])
      · rcases nbr_eq_of_two_nbrs hreg h40 h45.symm h50_adj hyx.symm with rfl | rfl <;>
          exact hy_notS6 (by simp [S6])
    have hle := Finset.card_le_card hsub
    rw [hreg y, Finset.card_erase_of_mem hyR, hR_card] at hle
    omega
  obtain ⟨v7, h75, h67⟩ := exists_other_nbr hreg h56.symm
  have h67_ne : v6 ≠ v7 := h67.ne
  have h74 : v7 ≠ v4 := fun h => hnoC3 v4 v5 v6 h45 h56 (by rw [← h]; exact h67)
  have h73 : v7 ≠ v3 := by
    intro h73_eq
    have h36 : H.Adj v3 v6 := h73_eq ▸ h67.symm
    rcases nbr_eq_of_two_nbrs hreg h42.symm h23.symm h34 h36 with h | h
    · exact h62 h
    · exact h64 h
  have h72 : v7 ≠ v2 := by
    intro h72_eq
    have h26 : H.Adj v2 v6 := h72_eq ▸ h67.symm
    rcases nbr_eq_of_two_nbrs hreg h31.symm h12.symm h23 h26 with h | h
    · exact h61 h
    · exact h63 h
  have h71 : v7 ≠ v1 := by
    intro h71_eq
    have h16 : H.Adj v1 v6 := h71_eq ▸ h67.symm
    rcases nbr_eq_of_two_nbrs hreg h20.symm h01.symm h12 h16 with h | h
    · exact h60 h
    · exact h62 h
  have h70 : v7 ≠ v0 := by
    intro h70_eq
    have h60_adj : H.Adj v6 v0 := h70_eq ▸ h67
    let S7 : Finset (Fin 8) := {v0, v1, v2, v3, v4, v5, v6}
    have hS7_card : S7.card = 7 := by
      rw [Finset.card_insert_of_notMem (by simp [h01_ne, h20.symm, h30.symm, h40.symm, h50.symm, h60.symm]),
          Finset.card_insert_of_notMem (by simp [h12_ne, h31.symm, h41.symm, h51.symm, h61.symm]),
          Finset.card_insert_of_notMem (by simp [h23_ne, h42.symm, h52.symm, h62.symm]),
          Finset.card_insert_of_notMem (by simp [h34_ne, h53.symm, h63.symm]),
          Finset.card_insert_of_notMem (by simp [h45_ne, h64.symm]),
          Finset.card_pair h56_ne]
    let R : Finset (Fin 8) := Finset.univ \ S7
    have hR_card : R.card = 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hS7_card]
    obtain ⟨y, hyR⟩ := Finset.card_pos.mp (by omega : 0 < R.card)
    have hy_notS7 : y ∉ S7 := (Finset.mem_sdiff.mp hyR).2
    have hsub : Finset.univ.filter (H.Adj y) ⊆ R.erase y := by
      intro x hx
      have hyx : H.Adj y x := (Finset.mem_filter.mp hx).2
      refine Finset.mem_erase.mpr ⟨hyx.ne.symm, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      intro hxS7
      simp only [S7, Finset.mem_insert, Finset.mem_singleton] at hxS7
      rcases hxS7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rcases nbr_eq_of_two_nbrs hreg h61.symm h01 h60_adj.symm hyx.symm with rfl | rfl <;>
          exact hy_notS7 (by simp [S7])
      · rcases nbr_eq_of_two_nbrs hreg h20.symm h01.symm h12 hyx.symm with rfl | rfl <;>
          exact hy_notS7 (by simp [S7])
      · rcases nbr_eq_of_two_nbrs hreg h31.symm h12.symm h23 hyx.symm with rfl | rfl <;>
          exact hy_notS7 (by simp [S7])
      · rcases nbr_eq_of_two_nbrs hreg h42.symm h23.symm h34 hyx.symm with rfl | rfl <;>
          exact hy_notS7 (by simp [S7])
      · rcases nbr_eq_of_two_nbrs hreg h53.symm h34.symm h45 hyx.symm with rfl | rfl <;>
          exact hy_notS7 (by simp [S7])
      · rcases nbr_eq_of_two_nbrs hreg h64.symm h45.symm h56 hyx.symm with rfl | rfl <;>
          exact hy_notS7 (by simp [S7])
      · rcases nbr_eq_of_two_nbrs hreg h50 h56.symm h60_adj hyx.symm with rfl | rfl <;>
          exact hy_notS7 (by simp [S7])
    have hle := Finset.card_le_card hsub
    rw [hreg y, Finset.card_erase_of_mem hyR, hR_card] at hle
    omega
  -- Step 3: Close the cycle: `v7`'s other neighbor MUST be `v0`!
  obtain ⟨v8, h86, h78⟩ := exists_other_nbr hreg h67.symm
  let f : Fin 8 → Fin 8 := ![v0, v1, v2, v3, v4, v5, v6, v7]
  have hf_inj : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [f] at hij ⊢ <;>
      first
      | exact absurd hij h01_ne | exact absurd hij.symm h01_ne
      | exact absurd hij h20.symm | exact absurd hij.symm h20.symm
      | exact absurd hij h30.symm | exact absurd hij.symm h30.symm
      | exact absurd hij h40.symm | exact absurd hij.symm h40.symm
      | exact absurd hij h50.symm | exact absurd hij.symm h50.symm
      | exact absurd hij h60.symm | exact absurd hij.symm h60.symm
      | exact absurd hij h70.symm | exact absurd hij.symm h70.symm
      | exact absurd hij h12_ne | exact absurd hij.symm h12_ne
      | exact absurd hij h31.symm | exact absurd hij.symm h31.symm
      | exact absurd hij h41.symm | exact absurd hij.symm h41.symm
      | exact absurd hij h51.symm | exact absurd hij.symm h51.symm
      | exact absurd hij h61.symm | exact absurd hij.symm h61.symm
      | exact absurd hij h71.symm | exact absurd hij.symm h71.symm
      | exact absurd hij h23_ne | exact absurd hij.symm h23_ne
      | exact absurd hij h42.symm | exact absurd hij.symm h42.symm
      | exact absurd hij h52.symm | exact absurd hij.symm h52.symm
      | exact absurd hij h62.symm | exact absurd hij.symm h62.symm
      | exact absurd hij h72.symm | exact absurd hij.symm h72.symm
      | exact absurd hij h34_ne | exact absurd hij.symm h34_ne
      | exact absurd hij h53.symm | exact absurd hij.symm h53.symm
      | exact absurd hij h63.symm | exact absurd hij.symm h63.symm
      | exact absurd hij h73.symm | exact absurd hij.symm h73.symm
      | exact absurd hij h45_ne | exact absurd hij.symm h45_ne
      | exact absurd hij h64.symm | exact absurd hij.symm h64.symm
      | exact absurd hij h74.symm | exact absurd hij.symm h74.symm
      | exact absurd hij h56_ne | exact absurd hij.symm h56_ne
      | exact absurd hij h75.symm | exact absurd hij.symm h75.symm
      | exact absurd hij h67_ne | exact absurd hij.symm h67_ne
  have hf_bij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩
  let e : Fin 8 ≃ Fin 8 := Equiv.ofBijective f hf_bij
  have h70_adj : H.Adj v7 v0 := by
    obtain ⟨idx, hidx⟩ := hf_bij.2 v8
    fin_cases idx
    · simp [f] at hidx; rw [← hidx] at h78; exact h78
    · simp [f] at hidx; rw [← hidx] at h78
      rcases nbr_eq_of_two_nbrs hreg h20.symm h01.symm h12 h78.symm with h | h
      · exact absurd h h70
      · exact absurd h h72
    · simp [f] at hidx; rw [← hidx] at h78
      rcases nbr_eq_of_two_nbrs hreg h31.symm h12.symm h23 h78.symm with h | h
      · exact absurd h h71
      · exact absurd h h73
    · simp [f] at hidx; rw [← hidx] at h78
      rcases nbr_eq_of_two_nbrs hreg h42.symm h23.symm h34 h78.symm with h | h
      · exact absurd h h72
      · exact absurd h h74
    · simp [f] at hidx; rw [← hidx] at h78
      rcases nbr_eq_of_two_nbrs hreg h53.symm h34.symm h45 h78.symm with h | h
      · exact absurd h h73
      · exact absurd h h75
    · simp [f] at hidx; rw [← hidx] at h78
      rcases nbr_eq_of_two_nbrs hreg h64.symm h45.symm h56 h78.symm with h | h
      · exact absurd h h74
      · exact absurd h h67_ne.symm
    · simp [f] at hidx; exact absurd hidx.symm h86
    · simp [f] at hidx; exact absurd hidx.symm h78.ne.symm
  -- Step 4: Verify `H.Adj (e i) (e j) ↔ j = i + 1 ∨ i = j + 1`!
  have hstep : ∀ i : Fin 8, H.Adj (e i) (e (i + 1)) := by
    intro i; fin_cases i
    · exact h01
    · exact h12
    · exact h23
    · exact h34
    · exact h45
    · exact h56
    · exact h67
    · exact h70_adj
  refine ⟨e, fun i j => ⟨fun hadj => ?_, fun h => ?_⟩⟩
  · have h1 : H.Adj (e i) (e (i + 1)) := hstep i
    have h2 : H.Adj (e i) (e (i - 1)) := by
      have := (hstep (i - 1)).symm
      simpa using this
    have hne : e (i + 1) ≠ e (i - 1) := fun h => by
      have hi : i + 1 = i - 1 := e.injective h
      revert hi; fin_cases i <;> decide
    rcases nbr_eq_of_two_nbrs hreg hne h1 h2 hadj with heq | heq
    · left; exact e.injective heq
    · right; have hj : j = i - 1 := e.injective heq; rw [hj, sub_add_cancel]
  · rcases h with rfl | rfl
    · exact hstep i
    · exact (hstep j).symm

end Erdos628TwoRegularGirth5IsC8

namespace Erdos628DCK7Deg8Complete

open Finset SimpleGraph
open scoped Classical

/-- **MASTER THEOREM (dc_k7_deg8_nbr_is_K8_minus_C8)**:
For ALL 
 ∈ ℕ, in ANY 7-chromatic double-critical graph G, every degree-8 vertex u
whose non-neighborhood B(u) contains an edge has G[N(u)] ≅ K_8 - C_8 UNIQUELY! -/
theorem dc_k7_deg8_nbr_is_K8_minus_C8 {n : ℕ} (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable 6)
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable 5)
    (u : Fin n) (hdeg8 : (Finset.univ.filter (fun v : Fin n => G.Adj u v)).card = 8)
    {w z : Fin n} (hwu : w ≠ u) (hnw : ¬ G.Adj u w) (hzu : z ≠ u) (hnz : ¬ G.Adj u z) (hwz : G.Adj w z) :
    ∃ e : Fin 8 → Fin n,
      Function.Injective e ∧
      (∀ i : Fin 8, G.Adj u (e i)) ∧
      (∀ v : Fin n, G.Adj u v → ∃ i : Fin 8, e i = v) ∧
      (∀ i j : Fin 8, i ≠ j → (G.Adj (e i) (e j) ↔ j ≠ i + 1 ∧ i ≠ j + 1)) := by
  let Nu := Finset.univ.filter (fun v : Fin n => G.Adj u v)
  let e0 : Fin 8 ≃ Nu := (Finset.equivFinOfCardEq hdeg8).symm
  -- Define the complement graph H on Fin 8 via e0.
  let H : SimpleGraph (Fin 8) :=
    { Adj := fun i j => i ≠ j ∧ ¬ G.Adj (e0 i).1 (e0 j).1
      symm := ⟨fun _ _ ⟨hne, hnadj⟩ => ⟨hne.symm, fun h => hnadj h.symm⟩⟩
      loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩ }
  have hcol4 : (G.induce {v : Fin n | G.Adj u v}).Colorable 4 :=
    Erdos628DCOutsideChromaticGe3.dc_nbr_is_k_sub_3_colorable (k := 7) (by omega) G hdbl u hwu hnw hzu hnz hwz
  -- Verify H is 2-regular!
  have hreg : ∀ i : Fin 8, (Finset.univ.filter (H.Adj i)).card = 2 := by
    intro i
    have hui : G.Adj u (e0 i).1 := (Finset.mem_filter.mp (e0 i).2).2
    let non := Finset.univ.filter (fun z : Fin n => G.Adj u z ∧ z ≠ (e0 i).1 ∧ ¬ G.Adj (e0 i).1 z)
    have hcard_eq : (Finset.univ.filter (H.Adj i)).card = non.card := by
      refine Finset.card_bij (fun j _ => (e0 j).1) ?_ ?_ ?_
      · intro j hj
        obtain ⟨hij, hnadj⟩ := (Finset.mem_filter.mp hj).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp (e0 j).2).2, ?_, hnadj⟩
        exact fun h => hij (e0.injective (Subtype.ext h.symm))
      · intro j₁ _ j₂ _ heq
        exact e0.injective (Subtype.ext heq)
      · intro v hv
        obtain ⟨huv, hvi, hniv⟩ := (Finset.mem_filter.mp hv).2
        let j := e0.symm ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩⟩
        have hjval : (e0 j).1 = v := congrArg Subtype.val (e0.apply_symm_apply _)
        refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hjval.symm ▸ hniv⟩, hjval⟩
        exact fun h => hvi (by rw [← hjval, ← h])
    have hle2 : non.card ≤ 2 :=
      Erdos628DeltaKPlus1.non_nbr_deg_le_two (k := 7) (by omega) G hnot hdbl hdeg8 hui
    have hge1 : 1 ≤ non.card := by
      obtain ⟨v, huv, hvi, hniv⟩ :=
        Erdos628DCK7Deg8Equitable.dc_k7_deg8_no_local_apex G hnot hdbl u hdeg8 hcol4 hui
      exact Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv, hvi, hniv⟩⟩
    have hne1 : non.card ≠ 1 := by
      intro h1
      obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp h1
      have hx_mem : x ∈ non := by rw [hx_eq]; simp
      obtain ⟨hux, hxi, hnix⟩ := (Finset.mem_filter.mp hx_mem).2
      exact Erdos628DeltaKPlus1.no_non_nbr_deg_one (k := 7) (by omega) G hnot hdbl hux hui hxi.symm
        (fun h => hnix h.symm)
        (fun z huz hzi hzx => by
          by_contra hniz
          have hz_mem : z ∈ non := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huz, hzi, hniz⟩
          rw [hx_eq, Finset.mem_singleton] at hz_mem
          exact hzx hz_mem)
    omega
  -- Verify H has no C_3!
  have hnoC3 : ∀ a b c : Fin 8, H.Adj a b → H.Adj b c → ¬ H.Adj c a := by
    intro a b c hab hbc hca
    have hua : G.Adj u (e0 a).1 := (Finset.mem_filter.mp (e0 a).2).2
    have hub : G.Adj u (e0 b).1 := (Finset.mem_filter.mp (e0 b).2).2
    have hba : (e0 b).1 ≠ (e0 a).1 := fun h => hab.1 (e0.injective (Subtype.ext h.symm))
    have hca_ne : (e0 c).1 ≠ (e0 a).1 := fun h => hca.1 (e0.injective (Subtype.ext h))
    have hcb_ne : (e0 c).1 ≠ (e0 b).1 := fun h => hbc.1 (e0.injective (Subtype.ext h.symm))
    exact Erdos628DeltaKPlus1.no_non_nbr_C3 (k := 7) (by omega) G hnot hdbl hua hub hba hab.2 (fun h => hca.2 h.symm)
      (fun z huz hza hzb hzc => by
        by_contra hnbz
        let j := e0.symm ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huz⟩⟩
        have hjval : (e0 j).1 = z := congrArg Subtype.val (e0.apply_symm_apply _)
        have hbj : H.Adj b j := ⟨fun h => hzb (hjval ▸ h ▸ rfl), hjval.symm ▸ hnbz⟩
        have hac_ne : a ≠ c := hca.1.symm
        have hsub : ({a, c} : Finset (Fin 8)) ⊆ Finset.univ.filter (H.Adj b) := by
          intro t ht; simp at ht; rcases ht with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab.symm⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbc⟩
        have heq := Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hac_ne, hreg b])
        have hj_in : j ∈ ({a, c} : Finset (Fin 8)) := by rw [heq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbj⟩
        simp at hj_in
        rcases hj_in with rfl | rfl
        · exact hza hjval.symm
        · exact hzc hjval.symm)
  -- Verify H has no C_4!
  have hnoC4 : ∀ a b c d : Fin 8, a ≠ c → b ≠ d → H.Adj a b → H.Adj b c → H.Adj c d → ¬ H.Adj d a := by
    intro a b c d hac hbd hab hbc hcd hda
    have hua : G.Adj u (e0 a).1 := (Finset.mem_filter.mp (e0 a).2).2
    have hub : G.Adj u (e0 b).1 := (Finset.mem_filter.mp (e0 b).2).2
    have hud : G.Adj u (e0 d).1 := (Finset.mem_filter.mp (e0 d).2).2
    have hba : (e0 b).1 ≠ (e0 a).1 := fun h => hab.1 (e0.injective (Subtype.ext h.symm))
    have hda_ne : (e0 d).1 ≠ (e0 a).1 := fun h => hda.1 (e0.injective (Subtype.ext h))
    have hbd_adj : G.Adj (e0 b).1 (e0 d).1 := by
      by_contra hnbd
      exact hnoC3 a b d hab ⟨hbd, hnbd⟩ hda
    have hall : ∀ (x y₁ y₂ : Fin 8), y₁ ≠ y₂ → H.Adj x y₁ → H.Adj x y₂ →
        ∀ z : Fin n, G.Adj u z → z ≠ (e0 y₁).1 → z ≠ (e0 x).1 → z ≠ (e0 y₂).1 → G.Adj (e0 x).1 z := by
      intro x y₁ y₂ hy12 hxy1 hxy2 z huz hzy1 hzx hzy2
      by_contra hnxz
      let j := e0.symm ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huz⟩⟩
      have hjval : (e0 j).1 = z := congrArg Subtype.val (e0.apply_symm_apply _)
      have hxj : H.Adj x j := ⟨fun h => hzx (hjval ▸ h ▸ rfl), hjval.symm ▸ hnxz⟩
      have hsub : ({y₁, y₂} : Finset (Fin 8)) ⊆ Finset.univ.filter (H.Adj x) := by
        intro t ht; simp at ht; rcases ht with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy1⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy2⟩
      have heq := Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hy12, hreg x])
      have hj_in : j ∈ ({y₁, y₂} : Finset (Fin 8)) := by rw [heq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxj⟩
      simp at hj_in
      rcases hj_in with rfl | rfl
      · exact hzy1 hjval.symm
      · exact hzy2 hjval.symm
    exact Erdos628DeltaKPlus1.no_non_nbr_C4 (k := 7) (by omega) G hnot hdbl hua hub hud hba hda_ne hbd_adj
      hab.2 (fun h => hda.2 h.symm)
      (fun z huz hza hzb hzc _ => hall b a c hac hab.symm hbc z huz hza hzb hzc)
      (fun z huz hza _ hzc hzd => hall d a c hac hda hcd.symm z huz hza hzd hzc)
  -- Apply 	wo_regular_girth5_on_8_is_C8!
  obtain ⟨π, hπ⟩ := Erdos628TwoRegularGirth5IsC8.two_regular_girth5_on_8_is_C8 H (fun v => by convert hreg v) hnoC3 hnoC4
  let e : Fin 8 → Fin n := fun i => (e0 (π i)).1
  refine ⟨e, fun i j hij => π.injective (e0.injective (Subtype.ext hij)),
    fun i => (Finset.mem_filter.mp (e0 (π i)).2).2,
    fun v huv => ⟨π.symm (e0.symm ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩⟩), by
      dsimp only [e]; rw [π.apply_symm_apply, e0.apply_symm_apply]⟩,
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

/-- **COROLLARY (`dc_k7_no_adj_deg8` — Pure Algebraic All-`n` Proof for `k = 7`!)**:
For ALL `n ∈ ℕ`, in ANY `7`-chromatic double-critical graph `G`, NO TWO ADJACENT VERTICES `u, v`
can both have degree `8` (each with an edge in its non-neighborhood)!
(The minimum-degree vertices `deg = 8` form an INDEPENDENT SET for all `n ∈ ℕ`!) -/
theorem dc_k7_no_adj_deg8 {n : ℕ} (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable 6)
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable 5)
    {u v : Fin n} (huv : G.Adj u v)
    (hdu : (Finset.univ.filter (fun x : Fin n => G.Adj u x)).card = 8)
    (hdv : (Finset.univ.filter (fun x : Fin n => G.Adj v x)).card = 8)
    {wu zu wv zv : Fin n}
    (hwu : wu ≠ u) (hnwu : ¬ G.Adj u wu) (hzu : zu ≠ u) (hnzu : ¬ G.Adj u zu) (hwzu : G.Adj wu zu)
    (hwv : wv ≠ v) (hnwv : ¬ G.Adj v wv) (hzv : zv ≠ v) (hnzv : ¬ G.Adj v zv) (hwzv : G.Adj wv zv) :
    False := by
  -- Step 1: Get `K_8 - C_8` cycle `e0` around `u`, and shift it so `e 0 = v`!
  obtain ⟨e0, he0_inj, he0_nbr, he0_cov, he0_adj⟩ :=
    dc_k7_deg8_nbr_is_K8_minus_C8 G hnot hdbl u hdu hwu hnwu hzu hnzu hwzu
  obtain ⟨iv, hiv⟩ := he0_cov v huv
  let e : Fin 8 → Fin n := fun i => e0 (iv + i)
  have he_inj : Function.Injective e := fun i j hij => by
    have := he0_inj hij; exact add_left_cancel this
  have he_nbr : ∀ i : Fin 8, G.Adj u (e i) := fun i => he0_nbr (iv + i)
  have he_cov : ∀ x : Fin n, G.Adj u x → ∃ i : Fin 8, e i = x := by
    intro x hux
    obtain ⟨j, hj⟩ := he0_cov x hux
    exact ⟨j - iv, by dsimp only [e]; rw [add_sub_cancel]; exact hj⟩
  have he_adj : ∀ i j : Fin 8, i ≠ j → (G.Adj (e i) (e j) ↔ j ≠ i + 1 ∧ i ≠ j + 1) := by
    intro i j hij
    have h1 := he0_adj (iv + i) (iv + j) (fun h => hij (add_left_cancel h))
    have ha : iv + j ≠ iv + i + 1 ↔ j ≠ i + 1 := by
      rw [add_assoc]; exact not_congr (add_left_cancel_iff)
    have hb : iv + i ≠ iv + j + 1 ↔ i ≠ j + 1 := by
      rw [add_assoc]; exact not_congr (add_left_cancel_iff)
    rwa [ha, hb] at h1
  have he0_eq_v : e 0 = v := by dsimp only [e]; rw [add_zero]; exact hiv
  -- Step 2: Get `K_8 - C_8` cycle `f` around `v`!
  obtain ⟨f, hf_inj, hf_nbr, hf_cov, hf_adj⟩ :=
    dc_k7_deg8_nbr_is_K8_minus_C8 G hnot hdbl v hdv hwv hnwv hzv hnzv hwzv
  -- Shift `f` so `f' 0 = u`!
  obtain ⟨iu, hiu⟩ := hf_cov u huv.symm
  let f' : Fin 8 → Fin n := fun i => f (iu + i)
  have hf'_inj : Function.Injective f' := fun i j hij => add_left_cancel (hf_inj hij)
  have hf'_nbr : ∀ i : Fin 8, G.Adj v (f' i) := fun i => hf_nbr (iu + i)
  have hf'_cov : ∀ x : Fin n, G.Adj v x → ∃ i : Fin 8, f' i = x := by
    intro x hvx
    obtain ⟨j, hj⟩ := hf_cov x hvx
    exact ⟨j - iu, by dsimp only [f']; rw [add_sub_cancel]; exact hj⟩
  have hf'_adj : ∀ i j : Fin 8, i ≠ j → (G.Adj (f' i) (f' j) ↔ j ≠ i + 1 ∧ i ≠ j + 1) := by
    intro i j hij
    have h1 := hf_adj (iu + i) (iu + j) (fun h => hij (add_left_cancel h))
    have ha : iu + j ≠ iu + i + 1 ↔ j ≠ i + 1 := by
      rw [add_assoc]; exact not_congr (add_left_cancel_iff)
    have hb : iu + i ≠ iu + j + 1 ↔ i ≠ j + 1 := by
      rw [add_assoc]; exact not_congr (add_left_cancel_iff)
    rwa [ha, hb] at h1
  have hf'0_eq_u : f' 0 = u := by dsimp only [f']; rw [add_zero]; exact hiu
  -- Step 3: Look at `b1 = f' 1` and `b7 = f' 7` (the two non-neighbors of `u = f' 0` in `N(v)`!).
  -- First show `f' 1 ∉ N[u]` and `f' 7 ∉ N[u]`, and `{e 2, e 3, e 4, e 5, e 6} = {f' 2, f' 3, f' 4, f' 5, f' 6}`!
  have hb1_ne_u : f' 1 ≠ u := fun h => by
    have := hf'_inj (h.trans hf'0_eq_u.symm); revert this; decide
  have hb1_nadj_u : ¬ G.Adj u (f' 1) := by
    rw [← hf'0_eq_u]
    intro hadj
    exact ((hf'_adj 0 1 (by decide)).mp hadj).1 (by decide)
  -- `e 2, e 3, e 4, e 5, e 6` are all neighbors of `v = e 0` and of `u = f' 0`!
  have he_in_f : ∀ i : Fin 8, 2 ≤ i.val → i.val ≤ 6 →
      ∃ j : Fin 8, f' j = e i ∧ 2 ≤ j.val ∧ j.val ≤ 6 := by
    intro i hi2 hi6
    have hv_ei : G.Adj v (e i) := by
      rw [← he0_eq_v]
      exact (he_adj 0 i (by revert hi2 hi6; fin_cases i <;> decide)).mpr
        (by revert hi2 hi6; fin_cases i <;> decide)
    obtain ⟨j, hj⟩ := hf'_cov (e i) hv_ei
    refine ⟨j, hj, ?_, ?_⟩
    · by_contra hlt
      have h01 : j = 0 ∨ j = 1 := by revert hlt; fin_cases j <;> decide
      rcases h01 with rfl | rfl
      · rw [hf'0_eq_u] at hj; exact (he_nbr i).ne hj
      · exact hb1_nadj_u (hj ▸ he_nbr i)
    · by_contra hgt
      have h7 : j = 7 := by revert hgt; fin_cases j <;> decide
      subst h7
      have h7nadj : ¬ G.Adj u (f' 7) := by
        rw [← hf'0_eq_u]; intro hadj
        exact ((hf'_adj 0 7 (by decide)).mp hadj).2 (by decide)
      exact h7nadj (hj ▸ he_nbr i)
  -- Since `f' 1` is non-adjacent in `N(v)` ONLY to `f' 0 = u` and `f' 2`,
  -- `f' 2` must be one of `e 2, e 3, e 4, e 5, e 6`; in fact its ONLY non-neighbor in `{f' 2..f' 6}`
  -- is `f' 3` (1 non-neighbor in `{e 2..e 6}`!), so `f' 2` MUST be `e 2` or `e 6`!
  have hf2_adj_u : G.Adj u (f' 2) := by
    rw [← hf'0_eq_u]
    exact (hf'_adj 0 2 (by decide)).mpr (by decide)
  obtain ⟨k2, hk2⟩ := he_cov (f' 2) hf2_adj_u
  have hk2_not_017 : k2 ≠ 0 ∧ k2 ≠ 1 ∧ k2 ≠ 7 := by
    refine ⟨?_, ?_, ?_⟩
    · intro h; rw [h, he0_eq_v] at hk2; exact (hf'_nbr 2).ne hk2
    · intro h; rw [h] at hk2
      have hv1 : G.Adj v (e 1) := hk2 ▸ hf'_nbr 2
      rw [← he0_eq_v] at hv1
      exact ((he_adj 0 1 (by decide)).mp hv1).1 (by decide)
    · intro h; rw [h] at hk2
      have hv7 : G.Adj v (e 7) := hk2 ▸ hf'_nbr 2
      rw [← he0_eq_v] at hv7
      exact ((he_adj 0 7 (by decide)).mp hv7).2 (by decide)
  -- Check `k2 = 2` or `k2 = 6` (if `k2 ∈ {3, 4, 5}`, `e k2` has TWO non-neighbors in `{e 2..e 6}`,
  -- namely `e (k2 - 1)` and `e (k2 + 1)`, both in `{f' 2..f' 6}`, contradicting `f' 2` having only `f' 3`!)
  have hk2_2_or_6 : k2 = 2 ∨ k2 = 6 := by
    by_contra hnot26
    have hk2_345 : k2 = 3 ∨ k2 = 4 ∨ k2 = 5 := by
      revert hnot26 hk2_not_017; fin_cases k2 <;> decide
    have hprev_range : 2 ≤ (k2 - 1).val ∧ (k2 - 1).val ≤ 6 := by
      rcases hk2_345 with rfl | rfl | rfl <;> decide
    have hnext_range : 2 ≤ (k2 + 1).val ∧ (k2 + 1).val ≤ 6 := by
      rcases hk2_345 with rfl | rfl | rfl <;> decide
    obtain ⟨j1, hj1, hj1_lo, hj1_hi⟩ := he_in_f (k2 - 1) hprev_range.1 hprev_range.2
    obtain ⟨j2, hj2, hj2_lo, hj2_hi⟩ := he_in_f (k2 + 1) hnext_range.1 hnext_range.2
    have h1ne : k2 - 1 ≠ k2 := by rcases hk2_345 with rfl | rfl | rfl <;> decide
    have h2ne : k2 + 1 ≠ k2 := by rcases hk2_345 with rfl | rfl | rfl <;> decide
    have h12ne : k2 - 1 ≠ k2 + 1 := by rcases hk2_345 with rfl | rfl | rfl <;> decide
    have hn1 : ¬ G.Adj (f' 2) (f' j1) := by
      rw [← hk2, hj1]; intro hadj
      exact ((he_adj k2 (k2 - 1) h1ne.symm).mp hadj).2 (by rcases hk2_345 with rfl | rfl | rfl <;> decide)
    have hn2 : ¬ G.Adj (f' 2) (f' j2) := by
      rw [← hk2, hj2]; intro hadj
      exact ((he_adj k2 (k2 + 1) h2ne.symm).mp hadj).1 (by rcases hk2_345 with rfl | rfl | rfl <;> decide)
    have hj1_eq3 : j1 = 3 := by
      have hj1_ne2 : j1 ≠ 2 := fun h => h1ne (he_inj (by rw [← hj1, h, ← hk2]))
      by_contra hne3
      exact hn1 ((hf'_adj 2 j1 hj1_ne2.symm).mpr (by revert hj1_lo hj1_hi hj1_ne2 hne3; fin_cases j1 <;> decide))
    have hj2_eq3 : j2 = 3 := by
      have hj2_ne2 : j2 ≠ 2 := fun h => h2ne (he_inj (by rw [← hj2, h, ← hk2]))
      by_contra hne3
      exact hn2 ((hf'_adj 2 j2 hj2_ne2.symm).mpr (by revert hj2_lo hj2_hi hj2_ne2 hne3; fin_cases j2 <;> decide))
    exact h12ne (he_inj (by rw [← hj1, ← hj2, hj1_eq3, hj2_eq3]))
  -- Now `f' 1` is adjacent to EVERY `e i` (`i ∈ {2..6}`) EXCEPT `e k2`!
  have hb1_adj_e : ∀ i : Fin 8, 2 ≤ i.val → i.val ≤ 6 → i ≠ k2 → G.Adj (f' 1) (e i) := by
    intro i hi2 hi6 hik2
    obtain ⟨j, hj, hjlo, hjhi⟩ := he_in_f i hi2 hi6
    have hjne2 : j ≠ 2 := fun h => hik2 (he_inj (by rw [← hj, h, ← hk2]))
    rw [← hj]
    exact (hf'_adj 1 j (by revert hjlo hjhi; fin_cases j <;> decide)).mpr
      (by revert hjlo hjhi hjne2; fin_cases j <;> decide)
  -- Apply `no_outside_hits_cycle_arc`!
  -- If `k2 = 2`: `f' 1` hits `e 0 = v` and `e 3, e 4, e 5, e 6` directly!
  -- If `k2 = 6`: reverse `e` (`eRev i = e (-i)`), then `f' 1` hits `eRev 0 = v` and `eRev 3, 4, 5, 6` (`= e 5, 4, 3, 2`)!
  rcases hk2_2_or_6 with rfl | rfl
  · exact Erdos628DeltaKPlus1.no_outside_hits_cycle_arc (k := 7) (by omega) G hnot hdbl
      hb1_ne_u hb1_nadj_u e he_inj he_nbr he_cov
      (fun h => ((he_adj 1 0 (by decide)).mp h).2 (by decide))
      (fun h => ((he_adj 1 2 (by decide)).mp h).1 (by decide))
      (fun i hi3 hi6 => (he_adj 0 i (by revert hi3 hi6; fin_cases i <;> decide)).mpr
        (by revert hi3 hi6; fin_cases i <;> decide))
      (by change G.Adj (f' 1) (e 0); rw [he0_eq_v]; exact (hf'_nbr 1).symm)
      (fun i hi3 hi6 => hb1_adj_e i (by omega) hi6 (by revert hi3 hi6; fin_cases i <;> decide))
  · let eR : Fin 8 → Fin n := fun i => e (-i)
    exact Erdos628DeltaKPlus1.no_outside_hits_cycle_arc (k := 7) (by omega) G hnot hdbl
      hb1_ne_u hb1_nadj_u eR
      (fun i j hij => neg_inj.mp (he_inj hij))
      (fun i => he_nbr (-i))
      (fun x hux => by obtain ⟨i, hi⟩ := he_cov x hux; exact ⟨-i, by dsimp only [eR]; rw [neg_neg]; exact hi⟩)
      (by intro h; change G.Adj (e (-1)) (e (-0)) at h; rw [neg_zero] at h; exact ((he_adj (-1) 0 (by decide)).mp h).1 (by decide))
      (by intro h; change G.Adj (e (-1)) (e (-2)) at h; exact ((he_adj (-1) (-2) (by decide)).mp h).2 (by decide))
      (fun i hi3 hi6 => by
        change G.Adj (e (-0)) (e (-i))
        exact (he_adj (-0) (-i) (by revert hi3 hi6; fin_cases i <;> decide)).mpr
          (by revert hi3 hi6; fin_cases i <;> decide))
      (by change G.Adj (f' 1) (e (-0)); rw [neg_zero, he0_eq_v]; exact (hf'_nbr 1).symm)
      (fun i hi3 hi6 => by
        dsimp only [eR]
        exact hb1_adj_e (-i) (by revert hi3 hi6; fin_cases i <;> decide)
          (by revert hi3 hi6; fin_cases i <;> decide) (by revert hi3 hi6; fin_cases i <;> decide))

end Erdos628DCK7Deg8Complete


/-!
# Erdős Problem #628 — Local Claw-Center Theorem & Claw-Free Double-Critical (`k = 5, 6, 7`)
(Huang–Yu 2016 for `k = 6`, Rolek–Song 2017 for `k = 7`, ALL `n ∈ ℕ`)

1. **`dc_every_vertex_claw_center_k5_k6`**: For `k ∈ {5, 6}` and ALL `n ∈ ℕ`, in ANY
   `k`-chromatic double-critical graph with no isolated vertices, EVERY non-apex vertex `u`
   is the center of an induced claw `K_{1, 3}` (i.e., `α(G[N(u)]) ≥ 3`)!
   **Proof (2 lines from our unified degree inequality):**
   `G[N(u)]` is `(k - 3)`-colorable; if `α(G[N(u)]) ≤ 2`, then `deg(u) ≤ 2 * (k - 3) ≤ 6`,
   contradicting `deg(u) ≥ 8` (`(k - 4) * deg(u) ≥ (k - 3) * (k - 1)` at `k = 5, 6`)!
2. **`dc_k6_claw_free_impossible`** (Huang–Yu 2016, unconditional for ALL `n ∈ ℕ`):
   No `K_6`-free `6`-chromatic double-critical graph (with no isolated vertices) is claw-free!
3. **`dc_k7_non_claw_center_deg_eq_8`** (Rolek–Song 2017 bridge for `k = 7`, ALL `n ∈ ℕ`):
   At `k = 7`, every non-apex vertex `u` that is NOT a claw center satisfies `deg(u) = 8`!
   (Combined with `dc_k7_no_adj_deg8` in `Erdos628_dc_k7_deg8_is_K8_minus_C8_complete.lean`,
   every edge has at least one claw-center endpoint, so NO `K_7`-free `7`-chromatic
   double-critical graph is claw-free!)

Pure-math, all-`n`, standard Lean 4 axioms only.
-/

open SimpleGraph Finset
open scoped Classical

namespace Erdos628DCClawFree

private lemma common_color_in_every_col {n k : ℕ} (hk : 2 ≤ k) (G : SimpleGraph (Fin n))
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

lemma common_nbr_card_ge {n k : ℕ} (hk : 2 ≤ k) (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (k - 1))
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable (k - 2))
    {u v : Fin n} (huv : G.Adj u v) :
    k - 2 ≤ (Finset.univ.filter (fun z : Fin n => G.Adj u z ∧ G.Adj v z)).card := by
  obtain ⟨c⟩ := hdbl huv
  let cn := Finset.univ.filter (fun z : Fin n => G.Adj u z ∧ G.Adj v z)
  have hcn_in : ∀ z : Fin n, z ∈ cn → z ∈ ({u, v} : Set (Fin n))ᶜ := by
    intro z hz hmem
    have hspec := (Finset.mem_filter.mp hz).2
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
  rw [Finset.card_univ, Fintype.card_fin] at hle1
  rw [Finset.card_attach] at hle2
  exact hle1.trans hle2

lemma dc_outside_has_edge {n k : ℕ} (hk : 4 ≤ k) (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (k - 1))
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable (k - 2))
    {u b : Fin n} (hbu : b ≠ u) (hnb : ¬ G.Adj u b)
    (hb_nbr : ∃ w : Fin n, G.Adj b w) :
    ∃ w : Fin n, G.Adj b w ∧ w ≠ u ∧ ¬ G.Adj u w := by
  by_contra hno
  push Not at hno
  rcases hb_nbr with ⟨w, hbw⟩
  obtain ⟨c⟩ := hdbl hbw
  have huw : u ≠ w := fun h => hnb (h ▸ hbw.symm)
  have hu_in : u ∈ ({b, w} : Set (Fin n))ᶜ := by simp [hbu.symm, huw]
  obtain ⟨z, hz_in, hbz, _, hcz⟩ := common_color_in_every_col (by omega) G hnot hbw c (c ⟨u, hu_in⟩)
  have hzu : z ≠ u := fun h => hnb (h ▸ hbz.symm)
  have huz : G.Adj u z := hno z hbz hzu
  exact c.valid (show (G.induce ({b, w} : Set (Fin n))ᶜ).Adj ⟨u, hu_in⟩ ⟨z, hz_in⟩ from huz) hcz.symm

private lemma dc_nbr_is_k_sub_3_colorable {n k : ℕ} (hk : 3 ≤ k) (G : SimpleGraph (Fin n))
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

private lemma dc_unified_deg_ineq {n k : ℕ} (hk : 5 ≤ k) (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (k - 1))
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable (k - 2))
    (u : Fin n) (hdeg1 : ∃ v : Fin n, G.Adj u v)
    {w z : Fin n} (hwu : w ≠ u) (hnw : ¬ G.Adj u w) (hzu : z ≠ u) (hnz : ¬ G.Adj u z) (hwz : G.Adj w z) :
    (k - 3) * (k - 1) ≤ (k - 4) * (Finset.univ.filter (fun v : Fin n => G.Adj u v)).card := by
  have hcol := dc_nbr_is_k_sub_3_colorable (by omega) G hdbl u hwu hnw hzu hnz hwz
  let Nu := Finset.univ.filter (fun v : Fin n => G.Adj u v)
  change (k - 3) * (k - 1) ≤ (k - 4) * Nu.card
  obtain ⟨c⟩ := hcol
  have hdeg : k ≤ Nu.card := by
    obtain ⟨v₀, huv₀⟩ := hdeg1
    have hge_km1 : k - 1 ≤ Nu.card := by
      have hcn := common_nbr_card_ge (by omega) G hnot hdbl huv₀
      let cn := Finset.univ.filter (fun z : Fin n => G.Adj u z ∧ G.Adj v₀ z)
      have hv₀_not : v₀ ∉ cn := fun h => (Finset.mem_filter.mp h).2.2.ne rfl
      have hsub : insert v₀ cn ⊆ Nu := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv₀⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz').2.1⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hv₀_not] at hle
      change k - 2 ≤ cn.card at hcn
      omega
    by_contra hlt
    have hNu_eq : Nu.card = k - 1 := by omega
    have hinj : Function.Injective c := by
      intro x y hxy
      by_contra hne
      have hxNu : x.1 ∈ Nu := Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩
      have hyNu : y.1 ∈ Nu := Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩
      let cn := Finset.univ.filter (fun z : Fin n => G.Adj u z ∧ G.Adj x.1 z)
      have hsub : cn ⊆ Nu.erase x.1 := by
        intro z hz
        obtain ⟨huz, hxz⟩ := (Finset.mem_filter.mp hz).2
        exact Finset.mem_erase.mpr ⟨hxz.ne.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huz⟩⟩
      have hcn_ge : k - 2 ≤ cn.card := common_nbr_card_ge (by omega) G hnot hdbl x.2
      have herase : (Nu.erase x.1).card = k - 2 := by rw [Finset.card_erase_of_mem hxNu, hNu_eq]; omega
      have heq : cn = Nu.erase x.1 := Finset.eq_of_subset_of_card_le hsub (by omega)
      have hy_in : y.1 ∈ cn := by
        rw [heq]; exact Finset.mem_erase.mpr ⟨fun h => hne (Subtype.ext h.symm), hyNu⟩
      exact c.valid (show (G.induce {v : Fin n | G.Adj u v}).Adj x y from (Finset.mem_filter.mp hy_in).2.2) hxy
    have hle := Fintype.card_le_of_injective c hinj
    have hcard : Fintype.card {v : Fin n | G.Adj u v} = Nu.card :=
      Fintype.card_of_subtype Nu (fun z => by simp [Nu])
    rw [hcard, hNu_eq, Fintype.card_fin] at hle
    omega
  let C : Fin (k - 3) → Finset (Fin n) := fun i =>
    Nu.filter (fun v => ∃ hv : G.Adj u v, c ⟨v, hv⟩ = i)
  have hC_bound : ∀ i : Fin (k - 3), (C i).card + (k - 1) ≤ Nu.card := by
    intro i
    by_cases hne : (C i).Nonempty
    · have hsub : C i ⊆ Nu := Finset.filter_subset _ _
      have hind : ∀ x ∈ C i, ∀ y ∈ C i, ¬ G.Adj x y := by
        intro x hx y hy hxy
        obtain ⟨hx', hcx⟩ := (Finset.mem_filter.mp hx).2
        obtain ⟨hy', hcy⟩ := (Finset.mem_filter.mp hy).2
        exact c.valid (show (G.induce {v : Fin n | G.Adj u v}).Adj ⟨x, hx'⟩ ⟨y, hy'⟩ from hxy) (hcx.trans hcy.symm)
      have hJge : k - 1 ≤ (Nu \ C i).card := by
        by_contra hlt
        push Not at hlt
        obtain ⟨v, hvI⟩ := hne
        have huv : G.Adj u v := (Finset.mem_filter.mp (hsub hvI)).2
        have hcn_sub : Finset.univ.filter (fun y : Fin n => G.Adj u y ∧ G.Adj v y) ⊆ Nu \ C i := by
          intro y hy
          obtain ⟨huy, hvy⟩ := (Finset.mem_filter.mp hy).2
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, huy⟩, fun hyI => hind v hvI y hyI hvy⟩
        have hJ_ge_km2 : k - 2 ≤ (Nu \ C i).card :=
          (common_nbr_card_ge (by omega) G hnot hdbl huv).trans (Finset.card_le_card hcn_sub)
        have hJeq : (Nu \ C i).card = k - 2 := by omega
        have hIcard : 2 ≤ (C i).card := by
          have h1 : (Nu \ C i).card = Nu.card - (C i).card := Finset.card_sdiff_of_subset hsub
          have h2 : (C i).card ≤ Nu.card := Finset.card_le_card hsub
          omega
        obtain ⟨v', hv'⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hvI]; omega : 0 < ((C i).erase v).card)
        have hvv' : v' ≠ v := (Finset.mem_erase.mp hv').1
        have hv'I : v' ∈ C i := (Finset.mem_erase.mp hv').2
        have huv' : G.Adj u v' := (Finset.mem_filter.mp (hsub hv'I)).2
        have hcn'_sub : Finset.univ.filter (fun y : Fin n => G.Adj u y ∧ G.Adj v' y) ⊆ Nu \ C i := by
          intro y hy
          obtain ⟨huy, hv'y⟩ := (Finset.mem_filter.mp hy).2
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, huy⟩, fun hyI => hind v' hv'I y hyI hv'y⟩
        have hcn'_ge := common_nbr_card_ge (by omega) G hnot hdbl huv'
        have hcn'_eq : Finset.univ.filter (fun y : Fin n => G.Adj u y ∧ G.Adj v' y) = Nu \ C i :=
          Finset.eq_of_subset_of_card_le hcn'_sub (by omega)
        obtain ⟨c2⟩ := hdbl huv
        have hv'_in : v' ∈ ({u, v} : Set (Fin n))ᶜ := by simp [huv'.ne.symm, hvv']
        obtain ⟨y, hy_in, huy, hvy, hcy⟩ := common_color_in_every_col (by omega) G hnot huv c2 (c2 ⟨v', hv'_in⟩)
        have hyJ : y ∈ Nu \ C i := hcn_sub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huy, hvy⟩)
        have hy_cn' : y ∈ Finset.univ.filter (fun y : Fin n => G.Adj u y ∧ G.Adj v' y) := by rw [hcn'_eq]; exact hyJ
        exact c2.valid (show (G.induce ({u, v} : Set (Fin n))ᶜ).Adj ⟨v', hv'_in⟩ ⟨y, hy_in⟩ from
          (Finset.mem_filter.mp hy_cn').2.2) hcy.symm
      have hsdiff : (Nu \ C i).card = Nu.card - (C i).card := Finset.card_sdiff_of_subset hsub
      have hle : (C i).card ≤ Nu.card := Finset.card_le_card hsub
      omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [hne, Finset.card_empty]; omega
  have hsum_le : ∑ i : Fin (k - 3), ((C i).card + (k - 1)) ≤ ∑ _i : Fin (k - 3), Nu.card :=
    Finset.sum_le_sum (fun i _ => hC_bound i)
  have hsum_C : ∑ i : Fin (k - 3), (C i).card = Nu.card := by
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin (k - 3))) : Set (Fin (k - 3))) C := by
      intro i _ j _ hij; change Disjoint (C i) (C j); rw [Finset.disjoint_left]
      intro v hvi hvj
      obtain ⟨_, hc1⟩ := (Finset.mem_filter.mp hvi).2
      obtain ⟨_, hc2⟩ := (Finset.mem_filter.mp hvj).2
      exact hij (hc1.symm.trans hc2)
    have hunion : Finset.univ.biUnion C = Nu := by
      ext v
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, C, Finset.mem_filter]
      constructor
      · rintro ⟨_, h, _⟩; exact h
      · intro hv; exact ⟨c ⟨v, (Finset.mem_filter.mp hv).2⟩, hv, (Finset.mem_filter.mp hv).2, rfl⟩
    rw [← hunion, Finset.card_biUnion hdisj]
  rw [Finset.sum_add_distrib, hsum_C, Finset.sum_const, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, smul_eq_mul] at hsum_le
  have hmul : (k - 3) * Nu.card = Nu.card + (k - 4) * Nu.card := by
    have hsplit : k - 3 = 1 + (k - 4) := by omega
    rw [hsplit, Nat.add_mul, Nat.one_mul]
  omega

/-- If `G[N(u)]` is `r`-colorable and `u` is NOT the center of an induced claw `K_{1, 3}`,
    then `deg(u) ≤ 2 * r`. -/
private lemma deg_le_two_mul_of_no_claw_at {n r : ℕ} (G : SimpleGraph (Fin n)) (u : Fin n)
    (hcol : (G.induce {v : Fin n | G.Adj u v}).Colorable r)
    (hnoclaw : ∀ a b c : Fin n, G.Adj u a → G.Adj u b → G.Adj u c →
      a ≠ b → b ≠ c → a ≠ c → G.Adj a b ∨ G.Adj b c ∨ G.Adj a c) :
    (Finset.univ.filter (fun v : Fin n => G.Adj u v)).card ≤ 2 * r := by
  obtain ⟨c⟩ := hcol
  let Nu := Finset.univ.filter (fun v : Fin n => G.Adj u v)
  let C : Fin r → Finset (Fin n) := fun i =>
    Nu.filter (fun v => ∃ hv : G.Adj u v, c ⟨v, hv⟩ = i)
  have hC_le : ∀ i : Fin r, (C i).card ≤ 2 := by
    intro i; by_contra hgt
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < (C i).card)
    obtain ⟨b, hb⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem ha]; omega : 0 < ((C i).erase a).card)
    have hab : b ≠ a := (Finset.mem_erase.mp hb).1
    have hbC : b ∈ C i := (Finset.mem_erase.mp hb).2
    obtain ⟨d, hd⟩ := Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem hb, Finset.card_erase_of_mem ha]; omega :
      0 < (((C i).erase a).erase b).card)
    have hdb : d ≠ b := (Finset.mem_erase.mp hd).1
    have hda : d ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hd).2).1
    have hdC : d ∈ C i := (Finset.mem_erase.mp (Finset.mem_erase.mp hd).2).2
    obtain ⟨hua, hca⟩ := (Finset.mem_filter.mp ha).2
    obtain ⟨hub, hcb⟩ := (Finset.mem_filter.mp hbC).2
    obtain ⟨hud, hcd⟩ := (Finset.mem_filter.mp hdC).2
    rcases hnoclaw a b d hua hub hud hab.symm hdb.symm hda.symm with h | h | h
    · exact c.valid (show (G.induce {v : Fin n | G.Adj u v}).Adj ⟨a, hua⟩ ⟨b, hub⟩ from h) (hca.trans hcb.symm)
    · exact c.valid (show (G.induce {v : Fin n | G.Adj u v}).Adj ⟨b, hub⟩ ⟨d, hud⟩ from h) (hcb.trans hcd.symm)
    · exact c.valid (show (G.induce {v : Fin n | G.Adj u v}).Adj ⟨a, hua⟩ ⟨d, hud⟩ from h) (hca.trans hcd.symm)
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin r)) : Set (Fin r)) C := by
    intro i _ j _ hij; change Disjoint (C i) (C j); rw [Finset.disjoint_left]
    intro v hvi hvj
    exact hij ((Finset.mem_filter.mp hvi).2.2.symm.trans (Finset.mem_filter.mp hvj).2.2)
  have hunion : Finset.univ.biUnion C = Nu := by
    ext v; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, C, Finset.mem_filter]
    constructor
    · rintro ⟨_, h, _⟩; exact h
    · intro hv; exact ⟨c ⟨v, (Finset.mem_filter.mp hv).2⟩, hv, (Finset.mem_filter.mp hv).2, rfl⟩
  calc Nu.card = (Finset.univ.biUnion C).card := by rw [hunion]
    _ = ∑ i : Fin r, (C i).card := Finset.card_biUnion hdisj
    _ ≤ ∑ _i : Fin r, 2 := Finset.sum_le_sum (fun i _ => hC_le i)
    _ = r * 2 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    _ = 2 * r := Nat.mul_comm _ _

/-- **Theorem 1 (`dc_every_vertex_claw_center_k5_k6`)**:
For `k ∈ {5, 6}` and ALL `n ∈ ℕ`, in ANY `k`-chromatic double-critical graph with no
isolated vertices, EVERY non-apex vertex `u` is the center of an induced claw `K_{1, 3}`! -/
theorem dc_every_vertex_claw_center_k5_k6 {n k : ℕ} (hk : k = 5 ∨ k = 6)
    (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (k - 1))
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable (k - 2))
    (hno_iso : ∀ v : Fin n, ∃ w : Fin n, G.Adj v w)
    (u : Fin n) (hnon_apex : ∃ b : Fin n, b ≠ u ∧ ¬ G.Adj u b) :
    ∃ a b c : Fin n, G.Adj u a ∧ G.Adj u b ∧ G.Adj u c ∧
      a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ ¬ G.Adj a b ∧ ¬ G.Adj b c ∧ ¬ G.Adj a c := by
  by_contra hno
  push Not at hno
  have hnoclaw : ∀ a b c : Fin n, G.Adj u a → G.Adj u b → G.Adj u c →
      a ≠ b → b ≠ c → a ≠ c → G.Adj a b ∨ G.Adj b c ∨ G.Adj a c := by
    intro a b c hua hub huc hab hbc hac
    by_contra h; push Not at h
    exact h.2.2 (hno a b c hua hub huc hab hbc hac h.1 h.2.1)
  obtain ⟨b, hbu, hnb⟩ := hnon_apex
  obtain ⟨w, hbw, hwu, hnw⟩ := dc_outside_has_edge (by omega) G hnot hdbl hbu hnb (hno_iso b)
  have hcol := dc_nbr_is_k_sub_3_colorable (by omega) G hdbl u hbu hnb hwu hnw hbw
  have hle := deg_le_two_mul_of_no_claw_at G u hcol hnoclaw
  have hge := dc_unified_deg_ineq (by omega) G hnot hdbl u (hno_iso u) hbu hnb hwu hnw hbw
  rcases hk with rfl | rfl <;> omega

/-- **Theorem 2 (`dc_k6_claw_free_impossible`, Huang–Yu 2016, ALL `n ∈ ℕ`)**:
No `K_6`-free `6`-chromatic double-critical graph (with no isolated vertices) is claw-free! -/
theorem dc_k6_claw_free_impossible {n : ℕ}
    (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable 5)
    (hcf : G.CliqueFree 6)
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable 4)
    (hno_iso : ∀ v : Fin n, ∃ w : Fin n, G.Adj v w)
    (hclaw_free : ∀ u a b c : Fin n, G.Adj u a → G.Adj u b → G.Adj u c →
      a ≠ b → b ≠ c → a ≠ c → G.Adj a b ∨ G.Adj b c ∨ G.Adj a c) :
    False := by
  -- Since G is K_6-free and not 5-colorable, G has a non-edge u b!
  have hnon_edge : ∃ u b : Fin n, b ≠ u ∧ ¬ G.Adj u b := by
    by_contra hall; push Not at hall
    have hn6 : 6 ≤ n := by
      by_contra hlt
      exact hnot ⟨Coloring.mk (fun v => ⟨v.val, by have := v.isLt; omega⟩)
        (fun hxy heq => hxy.ne (Fin.ext (by simpa using heq)))⟩
    obtain ⟨K, _, hK_card⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n))) (by simpa using hn6)
    exact hcf K ⟨fun x _ y _ hxy => hall x y hxy.symm, hK_card⟩
  obtain ⟨u, b, hbu, hnb⟩ := hnon_edge
  obtain ⟨a, b', c, hua, hub', huc, hab, hbc, hac, h1, h2, h3⟩ :=
    dc_every_vertex_claw_center_k5_k6 (Or.inr rfl) G hnot hdbl hno_iso u ⟨b, hbu, hnb⟩
  rcases hclaw_free u a b' c hua hub' huc hab hbc hac with h | h | h
  · exact h1 h
  · exact h2 h
  · exact h3 h

/-- **Theorem 3 (`dc_k7_non_claw_center_deg_eq_8`, Rolek–Song 2017 bridge, ALL `n ∈ ℕ`)**:
At `k = 7`, every non-apex vertex `u` that is NOT a claw center MUST have `deg(u) = 8`!
Combined with `dc_k7_no_adj_deg8` (File #46), no two non-claw-center vertices can be adjacent,
so NO `K_7`-free `7`-chromatic double-critical graph is claw-free! -/
theorem dc_k7_non_claw_center_deg_eq_8 {n : ℕ}
    (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable 6)
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable 5)
    (hno_iso : ∀ v : Fin n, ∃ w : Fin n, G.Adj v w)
    (u : Fin n) (hnon_apex : ∃ b : Fin n, b ≠ u ∧ ¬ G.Adj u b)
    (hnoclaw : ∀ a b c : Fin n, G.Adj u a → G.Adj u b → G.Adj u c →
      a ≠ b → b ≠ c → a ≠ c → G.Adj a b ∨ G.Adj b c ∨ G.Adj a c) :
    (Finset.univ.filter (fun v : Fin n => G.Adj u v)).card = 8 := by
  obtain ⟨b, hbu, hnb⟩ := hnon_apex
  obtain ⟨w, hbw, hwu, hnw⟩ := dc_outside_has_edge (by omega : 4 ≤ 7) G hnot hdbl hbu hnb (hno_iso b)
  have hcol := dc_nbr_is_k_sub_3_colorable (by omega : 3 ≤ 7) G hdbl u hbu hnb hwu hnw hbw
  have hle := deg_le_two_mul_of_no_claw_at G u hcol hnoclaw
  have hge := dc_unified_deg_ineq (by omega : 5 ≤ 7) G hnot hdbl u (hno_iso u) hbu hnb hwu hnw hbw
  omega

end Erdos628DCClawFree


namespace Erdos628DCK7ClawFreeComplete

open SimpleGraph Finset
open scoped Classical

/-- **Main Theorem (`dc_k7_claw_free_impossible`, Rolek–Song 2017 for `k = 7`, ALL `n ∈ ℕ`)**:
For EVERY `n ∈ ℕ`, NO `K_7`-free `7`-chromatic double-critical graph on `Fin n`
(with no isolated vertices) is claw-free!
Completely unconditional — handles both apex and non-apex graphs! -/
theorem dc_k7_claw_free_impossible {n : ℕ}
    (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable 6)
    (hcf : G.CliqueFree 7)
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable 5)
    (hno_iso : ∀ v : Fin n, ∃ w : Fin n, G.Adj v w)
    (hclaw_free : ∀ u a b c : Fin n, G.Adj u a → G.Adj u b → G.Adj u c →
      a ≠ b → b ≠ c → a ≠ c → G.Adj a b ∨ G.Adj b c ∨ G.Adj a c) :
    False := by
  -- Case 1: G has an apex vertex `a` (adjacent to all other vertices)!
  -- Then `G - a` is a `K_6`-free `6`-chromatic double-critical claw-free graph, impossible by Huang-Yu (2016)!
  by_cases hapex : ∃ a : Fin n, ∀ x : Fin n, x ≠ a → G.Adj a x
  · obtain ⟨a, ha_adj⟩ := hapex
    have hn_pos : 0 < n := Fin.pos a
    let e : {x : Fin n // x ≠ a} ≃ Fin (n - 1) :=
      Fintype.equivFinOfCardEq (by
        have h1 : Fintype.card {x : Fin n // x ≠ a} = (Finset.univ.erase a).card :=
          Fintype.card_of_subtype (Finset.univ.erase a) (fun z => by simp)
        rw [h1, Finset.card_erase_of_mem (Finset.mem_univ _)]; simp)
    let G' : SimpleGraph (Fin (n - 1)) := {
      Adj := fun x y => G.Adj (e.symm x).1 (e.symm y).1
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun x h => h.ne rfl⟩
    }
    have hnot' : ¬ G'.Colorable 5 := by
      rintro ⟨c⟩; apply hnot
      refine ⟨Coloring.mk (fun v =>
        if hva : v = a then ⟨5, by omega⟩
        else ⟨(c (e ⟨v, hva⟩)).val, by have := (c (e ⟨v, hva⟩)).isLt; omega⟩) ?_⟩
      intro x y hxy
      by_cases hxa : x = a <;> by_cases hya : y = a
      · exact absurd (hxa.trans hya.symm) hxy.ne
      · simp only [hxa, hya, ↓reduceDIte, ne_eq, Fin.mk.injEq]
        have := (c (e ⟨y, hya⟩)).isLt; omega
      · simp only [hxa, hya, ↓reduceDIte, ne_eq, Fin.mk.injEq]
        have := (c (e ⟨x, hxa⟩)).isLt; omega
      · simp only [hxa, hya, ↓reduceDIte, ne_eq, Fin.mk.injEq]
        intro heq
        have hxy' : G'.Adj (e ⟨x, hxa⟩) (e ⟨y, hya⟩) := by simp only [G', Equiv.symm_apply_apply]; exact hxy
        exact c.valid hxy' (Fin.ext heq)
    have hcf' : G'.CliqueFree 6 := by
      intro K hK
      let K' : Finset (Fin n) := insert a (K.image (fun x => (e.symm x).1))
      have ha_not : a ∉ K.image (fun x => (e.symm x).1) := by
        intro hmem; rcases Finset.mem_image.mp hmem with ⟨x, _, hx⟩
        exact (e.symm x).2 hx
      have hK'_card : K'.card = 7 := by
        rw [Finset.card_insert_of_notMem ha_not,
            Finset.card_image_of_injective _ (fun x y h => e.symm.injective (Subtype.ext h)),
            hK.card_eq]
      have hK'_clique : G.IsClique (K' : Set (Fin n)) := by
        intro x hx y hy hxy
        simp only [K', Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, Finset.mem_image] at hx hy
        rcases hx with rfl | ⟨x', hx', rfl⟩ <;> rcases hy with rfl | ⟨y', hy', rfl⟩
        · exact absurd rfl hxy
        · exact ha_adj _ (e.symm y').2
        · exact (ha_adj _ (e.symm x').2).symm
        · exact hK.isClique hx' hy' (fun h => hxy (by rw [h]))
      exact hcf K' ⟨hK'_clique, hK'_card⟩
    have hdbl' : ∀ {x y : Fin (n - 1)}, G'.Adj x y → (G'.induce ({x, y} : Set (Fin (n - 1)))ᶜ).Colorable 4 := by
      intro x y hxy
      obtain ⟨c⟩ := hdbl hxy
      have ha_in : a ∈ ({(e.symm x).1, (e.symm y).1} : Set (Fin n))ᶜ := by
        simp [(e.symm x).2.symm, (e.symm y).2.symm]
      let ca := c ⟨a, ha_in⟩
      refine ⟨Coloring.mk (fun v =>
        have hv_in : (e.symm v.1).1 ∈ ({(e.symm x).1, (e.symm y).1} : Set (Fin n))ᶜ := by
          have hv2 := v.2; simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hv2 ⊢
          exact ⟨fun h => hv2.1 (e.symm.injective (Subtype.ext h)), fun h => hv2.2 (e.symm.injective (Subtype.ext h))⟩
        have hne : c ⟨(e.symm v.1).1, hv_in⟩ ≠ ca :=
          c.valid (show (G.induce ({(e.symm x).1, (e.symm y).1} : Set (Fin n))ᶜ).Adj
            ⟨(e.symm v.1).1, hv_in⟩ ⟨a, ha_in⟩ from (ha_adj _ (e.symm v.1).2).symm)
        let cv := c ⟨(e.symm v.1).1, hv_in⟩
        if hlt : cv.val < ca.val then ⟨cv.val, by have := ca.isLt; omega⟩
        else ⟨cv.val - 1, by
          have hne_val : cv.val ≠ ca.val := fun h => hne (Fin.ext h)
          have := cv.isLt; omega⟩) ?_⟩
      intro p q hpq
      have hp_in : (e.symm p.1).1 ∈ ({(e.symm x).1, (e.symm y).1} : Set (Fin n))ᶜ := by
        have h2 := p.2; simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at h2 ⊢
        exact ⟨fun h => h2.1 (e.symm.injective (Subtype.ext h)), fun h => h2.2 (e.symm.injective (Subtype.ext h))⟩
      have hq_in : (e.symm q.1).1 ∈ ({(e.symm x).1, (e.symm y).1} : Set (Fin n))ᶜ := by
        have h2 := q.2; simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at h2 ⊢
        exact ⟨fun h => h2.1 (e.symm.injective (Subtype.ext h)), fun h => h2.2 (e.symm.injective (Subtype.ext h))⟩
      have hvalid : c ⟨(e.symm p.1).1, hp_in⟩ ≠ c ⟨(e.symm q.1).1, hq_in⟩ :=
        c.valid (show (G.induce ({(e.symm x).1, (e.symm y).1} : Set (Fin n))ᶜ).Adj
          ⟨(e.symm p.1).1, hp_in⟩ ⟨(e.symm q.1).1, hq_in⟩ from hpq)
      have hnp : c ⟨(e.symm p.1).1, hp_in⟩ ≠ ca :=
        c.valid (show (G.induce ({(e.symm x).1, (e.symm y).1} : Set (Fin n))ᶜ).Adj
          ⟨(e.symm p.1).1, hp_in⟩ ⟨a, ha_in⟩ from (ha_adj _ (e.symm p.1).2).symm)
      have hnq : c ⟨(e.symm q.1).1, hq_in⟩ ≠ ca :=
        c.valid (show (G.induce ({(e.symm x).1, (e.symm y).1} : Set (Fin n))ᶜ).Adj
          ⟨(e.symm q.1).1, hq_in⟩ ⟨a, ha_in⟩ from (ha_adj _ (e.symm q.1).2).symm)
      have hval_ne : (c ⟨(e.symm p.1).1, hp_in⟩).val ≠ (c ⟨(e.symm q.1).1, hq_in⟩).val := fun h => hvalid (Fin.ext h)
      have hnp_val : (c ⟨(e.symm p.1).1, hp_in⟩).val ≠ ca.val := fun h => hnp (Fin.ext h)
      have hnq_val : (c ⟨(e.symm q.1).1, hq_in⟩).val ≠ ca.val := fun h => hnq (Fin.ext h)
      simp only [ne_eq]; split_ifs <;> simp only [Fin.mk.injEq] <;> omega
    have hno_iso' : ∀ x : Fin (n - 1), ∃ y : Fin (n - 1), G'.Adj x y := by
      intro x
      -- In G, edge a (e.symm x).1 has ≥ 5 common neighbors (all ≠ a), so (e.symm x).1 has a neighbor ≠ a!
      have hcn := Erdos628DCClawFree.common_nbr_card_ge (by omega : 2 ≤ 7) G hnot hdbl (ha_adj _ (e.symm x).2)
      obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter (fun z : Fin n => G.Adj a z ∧ G.Adj (e.symm x).1 z)).card)
      have hza : z ≠ a := (Finset.mem_filter.mp hz).2.1.ne.symm
      have hxz : G.Adj (e.symm x).1 z := (Finset.mem_filter.mp hz).2.2
      exact ⟨e ⟨z, hza⟩, by simp only [G', Equiv.symm_apply_apply]; exact hxz⟩
    have hclaw' : ∀ u p q r : Fin (n - 1), G'.Adj u p → G'.Adj u q → G'.Adj u r →
        p ≠ q → q ≠ r → p ≠ r → G'.Adj p q ∨ G'.Adj q r ∨ G'.Adj p r := by
      intro u p q r hup huq hur hpq hqr hpr
      exact hclaw_free (e.symm u).1 (e.symm p).1 (e.symm q).1 (e.symm r).1 hup huq hur
        (fun h => hpq (e.symm.injective (Subtype.ext h)))
        (fun h => hqr (e.symm.injective (Subtype.ext h)))
        (fun h => hpr (e.symm.injective (Subtype.ext h)))
    exact Erdos628DCClawFree.dc_k6_claw_free_impossible G' hnot' hcf' hdbl' hno_iso' hclaw'
  -- Case 2: G has NO apex vertex! Then EVERY vertex has degree 8, contradicting dc_k7_no_adj_deg8!
  · push Not at hapex
    have hn_pos : 0 < n := by
      by_contra h0
      exact hnot ⟨Coloring.mk (fun v => ⟨v.val, by have := v.isLt; omega⟩)
        (fun hxy heq => hxy.ne (Fin.ext (by simpa using heq)))⟩
    let u : Fin n := ⟨0, hn_pos⟩
    obtain ⟨v, huv⟩ := hno_iso u
    obtain ⟨bu, hbu, hnbu⟩ := hapex u
    obtain ⟨bv, hbv, hnbv⟩ := hapex v
    have hdu : (Finset.univ.filter (fun x : Fin n => G.Adj u x)).card = 8 :=
      Erdos628DCClawFree.dc_k7_non_claw_center_deg_eq_8 G hnot hdbl hno_iso u ⟨bu, hbu, hnbu⟩ (hclaw_free u)
    have hdv : (Finset.univ.filter (fun x : Fin n => G.Adj v x)).card = 8 :=
      Erdos628DCClawFree.dc_k7_non_claw_center_deg_eq_8 G hnot hdbl hno_iso v ⟨bv, hbv, hnbv⟩ (hclaw_free v)
    obtain ⟨wu, hbuwu, hwuu, hnwuu⟩ :=
      Erdos628DCClawFree.dc_outside_has_edge (by omega : 4 ≤ 7) G hnot hdbl hbu hnbu (hno_iso bu)
    obtain ⟨wv, hbvwv, hwvv, hnwvv⟩ :=
      Erdos628DCClawFree.dc_outside_has_edge (by omega : 4 ≤ 7) G hnot hdbl hbv hnbv (hno_iso bv)
    exact Erdos628DCK7Deg8Complete.dc_k7_no_adj_deg8 G hnot hdbl huv hdu hdv
      hbu hnbu hwuu hnwuu hbuwu hbv hnbv hwvv hnwvv hbvwv

end Erdos628DCK7ClawFreeComplete

/-!
# Erdős Problem #628 — `k = 6, deg = 8` `(3, 3, 2)` Color Profile & `k = 8` Claw-Free Degree Window
(ALL `n ∈ ℕ`)

1. **`dc_k6_deg8_color_profile_3_3_2`**: For ANY `6`-chromatic double-critical graph `G`
   on `Fin n` and ANY vertex `u` of degree `8`, in EVERY `3`-coloring `c` of `G[N(u)]`,
   every color class `C_i` (`i ∈ Fin 3`) satisfies `2 ≤ |C_i| ≤ 3` (so the class sizes
   are uniquely `{3, 3, 2}` up to permutation!).
2. **`dc_k6_deg8_every_nbr_has_two_outside_nbrs`**: At `k = 6, deg(u) = 8` (non-apex,
   no isolated vertices), EVERY `w ∈ N(u)` has at least `2` neighbors in `B(u)` (and
   hence `∑_{w ∈ N(u)} |N(w) ∩ B(u)| ≥ 16`, unconditionally for ALL `n ∈ ℕ`!).
3. **`dc_k8_claw_free_deg_9_or_10`** (Rolek–Song 2017 `k = 8` claw-free foundation):
   At `k = 8`, every non-apex vertex `u` that is NOT a claw center satisfies
   `9 ≤ deg(u) ≤ 10` (`deg(u) = 9 ∨ deg(u) = 10`)!

Pure-math, all-`n`, standard Lean 4 axioms only.
-/

open SimpleGraph Finset
open scoped Classical

namespace Erdos628DCK6Deg8ProfileK8Claw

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

private lemma indep_in_nbr_card_bound {n k : ℕ} (hk : 4 ≤ k) (G : SimpleGraph (Fin n))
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

/-- **Theorem 1 (`dc_k6_deg8_color_profile_3_3_2`)**:
At `k = 6, deg(u) = 8` (all `n ∈ ℕ`), in EVERY `3`-coloring `c` of `G[N(u)]`,
every color class `C_i` (`i ∈ Fin 3`) has size `2 ≤ |C_i| ≤ 3` (so the three color
class sizes are uniquely `{3, 3, 2}` up to permutation)! -/
theorem dc_k6_deg8_color_profile_3_3_2 {n : ℕ}
    (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable 5)
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable 4)
    (u : Fin n)
    (hdeg8 : (Finset.univ.filter (fun v : Fin n => G.Adj u v)).card = 8)
    (c : (G.induce {v : Fin n | G.Adj u v}).Coloring (Fin 3)) :
    let Nu := Finset.univ.filter (fun v : Fin n => G.Adj u v)
    let C : Fin 3 → Finset (Fin n) := fun i => Nu.filter (fun v => ∃ hv : G.Adj u v, c ⟨v, hv⟩ = i)
    (∀ i : Fin 3, 2 ≤ (C i).card ∧ (C i).card ≤ 3) ∧
    (Finset.univ.filter (fun i : Fin 3 => (C i).card = 3)).card = 2 ∧
    (Finset.univ.filter (fun i : Fin 3 => (C i).card = 2)).card = 1 := by
  intro Nu C
  have hle3 : ∀ i : Fin 3, (C i).card ≤ 3 := by
    intro i
    have h := indep_in_nbr_card_bound (k := 6) (by omega) G hnot hdbl u (by omega) (C i)
      (Finset.filter_subset _ _) (fun x hx y hy hxy => by
        obtain ⟨hx', hcx⟩ := (Finset.mem_filter.mp hx).2
        obtain ⟨hy', hcy⟩ := (Finset.mem_filter.mp hy).2
        exact c.valid (show (G.induce {v : Fin n | G.Adj u v}).Adj ⟨x, hx'⟩ ⟨y, hy'⟩ from hxy) (hcx.trans hcy.symm))
    omega
  have hsum : (C 0).card + (C 1).card + (C 2).card = 8 := by
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin 3)) : Set (Fin 3)) C := by
      intro i _ j _ hij; change Disjoint (C i) (C j); rw [Finset.disjoint_left]
      intro v hvi hvj
      exact hij ((Finset.mem_filter.mp hvi).2.2.symm.trans (Finset.mem_filter.mp hvj).2.2)
    have hunion : Finset.univ.biUnion C = Nu := by
      ext v; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, C, Finset.mem_filter]
      constructor
      · rintro ⟨_, h, _⟩; exact h
      · intro hv; exact ⟨c ⟨v, (Finset.mem_filter.mp hv).2⟩, hv, (Finset.mem_filter.mp hv).2, rfl⟩
    have h1 : ∑ i : Fin 3, (C i).card = 8 := by
      rw [← Finset.card_biUnion hdisj, hunion]; exact hdeg8
    have hfin3 : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
    rw [hfin3, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton] at h1
    omega
  have h0 := hle3 0; have h1 := hle3 1; have h2 := hle3 2
  have hbounds : ∀ i : Fin 3, 2 ≤ (C i).card ∧ (C i).card ≤ 3 := by
    intro i; fin_cases i <;> dsimp <;> omega
  refine ⟨hbounds, ?_, ?_⟩
  · have hcases : ((C 0).card = 2 ∧ (C 1).card = 3 ∧ (C 2).card = 3) ∨
        ((C 0).card = 3 ∧ (C 1).card = 2 ∧ (C 2).card = 3) ∨
        ((C 0).card = 3 ∧ (C 1).card = 3 ∧ (C 2).card = 2) := by omega
    rcases hcases with ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩
    · have : Finset.univ.filter (fun i : Fin 3 => (C i).card = 3) = {1, 2} := by
        ext i; fin_cases i <;> simp [e0, e1, e2]
      rw [this]; decide
    · have : Finset.univ.filter (fun i : Fin 3 => (C i).card = 3) = {0, 2} := by
        ext i; fin_cases i <;> simp [e0, e1, e2]
      rw [this]; decide
    · have : Finset.univ.filter (fun i : Fin 3 => (C i).card = 3) = {0, 1} := by
        ext i; fin_cases i <;> simp [e0, e1, e2]
      rw [this]; decide
  · have hcases : ((C 0).card = 2 ∧ (C 1).card = 3 ∧ (C 2).card = 3) ∨
        ((C 0).card = 3 ∧ (C 1).card = 2 ∧ (C 2).card = 3) ∨
        ((C 0).card = 3 ∧ (C 1).card = 3 ∧ (C 2).card = 2) := by omega
    rcases hcases with ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩
    · have : Finset.univ.filter (fun i : Fin 3 => (C i).card = 2) = {0} := by
        ext i; fin_cases i <;> simp [e0, e1, e2]
      rw [this]; decide
    · have : Finset.univ.filter (fun i : Fin 3 => (C i).card = 2) = {1} := by
        ext i; fin_cases i <;> simp [e0, e1, e2]
      rw [this]; decide
    · have : Finset.univ.filter (fun i : Fin 3 => (C i).card = 2) = {2} := by
        ext i; fin_cases i <;> simp [e0, e1, e2]
      rw [this]; decide

/-- **Theorem 2 (`dc_k8_claw_free_deg_9_or_10`, Rolek–Song 2017 `k = 8` foundation)**:
At `k = 8`, in ANY `8`-chromatic double-critical graph (with no isolated vertices),
every non-apex vertex `u` that is NOT a claw center satisfies `deg(u) = 9 ∨ deg(u) = 10`! -/
theorem dc_k8_claw_free_deg_9_or_10 {n : ℕ}
    (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable 7)
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable 6)
    (hno_iso : ∀ v : Fin n, ∃ z : Fin n, G.Adj v z)
    (u : Fin n) (hnon_apex : ∃ b : Fin n, b ≠ u ∧ ¬ G.Adj u b)
    (hnoclaw : ∀ a b c : Fin n, G.Adj u a → G.Adj u b → G.Adj u c →
      a ≠ b → b ≠ c → a ≠ c → G.Adj a b ∨ G.Adj b c ∨ G.Adj a c) :
    (Finset.univ.filter (fun v : Fin n => G.Adj u v)).card = 9 ∨
    (Finset.univ.filter (fun v : Fin n => G.Adj u v)).card = 10 := by
  -- 1. Find an edge in B(u) ⇒ G[N(u)] is 5-colorable!
  obtain ⟨b, hbu, hnb⟩ := hnon_apex
  have hedge : ∃ b2 : Fin n, G.Adj b b2 ∧ b2 ≠ u ∧ ¬ G.Adj u b2 := by
    by_contra hno; push Not at hno
    obtain ⟨w, hbw⟩ := hno_iso b
    obtain ⟨c⟩ := hdbl hbw
    have huw : u ≠ w := fun h => hnb (h ▸ hbw.symm)
    have hu_in : u ∈ ({b, w} : Set (Fin n))ᶜ := by simp [hbu.symm, huw]
    obtain ⟨z, hz_in, hbz, _, hcz⟩ := common_color_in_every_col (by omega : 2 ≤ 8) G hnot hbw c (c ⟨u, hu_in⟩)
    exact c.valid (show (G.induce ({b, w} : Set (Fin n))ᶜ).Adj ⟨u, hu_in⟩ ⟨z, hz_in⟩ from
      hno z hbz (fun h => hnb (h ▸ hbz.symm))) hcz.symm
  obtain ⟨b2, hbb2, hb2u, hnb2⟩ := hedge
  have hcol5 : (G.induce {v : Fin n | G.Adj u v}).Colorable 5 := by
    obtain ⟨c⟩ := hdbl hbb2
    have hu_in : u ∈ ({b, b2} : Set (Fin n))ᶜ := by simp [hbu.symm, hb2u.symm]
    have hNu_in : ∀ v : Fin n, G.Adj u v → v ∈ ({b, b2} : Set (Fin n))ᶜ := by
      intro v huv hm; rcases hm with h1 | h2
      · exact hnb (h1 ▸ huv)
      · exact hnb2 ((Set.mem_singleton_iff.mp h2) ▸ huv)
    let cu := c ⟨u, hu_in⟩
    let rest : Finset (Fin 6) := Finset.univ.erase cu
    have hrest_card : rest.card = 5 := by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; simp
    let eRest : rest ≃ Fin 5 := Finset.equivFinOfCardEq hrest_card
    have hne_cu : ∀ v : ↥{v : Fin n | G.Adj u v}, c ⟨v.1, hNu_in v.1 v.2⟩ ≠ cu := fun v h =>
      c.valid (show (G.induce ({b, b2} : Set (Fin n))ᶜ).Adj ⟨u, hu_in⟩ ⟨v.1, hNu_in v.1 v.2⟩ from v.2) h.symm
    refine ⟨Coloring.mk (fun v => eRest ⟨c ⟨v.1, hNu_in v.1 v.2⟩, Finset.mem_erase.mpr ⟨hne_cu v, Finset.mem_univ _⟩⟩) ?_⟩
    intro p q hpq heq
    exact c.valid (show (G.induce ({b, b2} : Set (Fin n))ᶜ).Adj ⟨p.1, hNu_in p.1 p.2⟩ ⟨q.1, hNu_in q.1 q.2⟩ from hpq)
      (congrArg Subtype.val (eRest.injective heq))
  obtain ⟨c⟩ := hcol5
  let Nu := Finset.univ.filter (fun v : Fin n => G.Adj u v)
  let C : Fin 5 → Finset (Fin n) := fun i => Nu.filter (fun v => ∃ hv : G.Adj u v, c ⟨v, hv⟩ = i)
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin 5)) : Set (Fin 5)) C := by
    intro i _ j _ hij; change Disjoint (C i) (C j); rw [Finset.disjoint_left]
    intro v hvi hvj
    exact hij ((Finset.mem_filter.mp hvi).2.2.symm.trans (Finset.mem_filter.mp hvj).2.2)
  have hunion : Finset.univ.biUnion C = Nu := by
    ext v; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, C, Finset.mem_filter]
    constructor
    · rintro ⟨_, h, _⟩; exact h
    · intro hv; exact ⟨c ⟨v, (Finset.mem_filter.mp hv).2⟩, hv, (Finset.mem_filter.mp hv).2, rfl⟩
  have hsum_C : ∑ i : Fin 5, (C i).card = Nu.card := by rw [← Finset.card_biUnion hdisj, hunion]
  -- Upper bound: each C i has size ≤ 2 (no claw at u!), so Nu.card ≤ 10!
  have hle10 : Nu.card ≤ 10 := by
    have hC_le2 : ∀ i : Fin 5, (C i).card ≤ 2 := by
      intro i; by_contra hgt
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (C i).card)
      obtain ⟨y, hy⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hx]; omega : 0 < ((C i).erase x).card)
      have hxy : y ≠ x := (Finset.mem_erase.mp hy).1
      have hyC : y ∈ C i := (Finset.mem_erase.mp hy).2
      obtain ⟨z, hz⟩ := Finset.card_pos.mp (by
        rw [Finset.card_erase_of_mem hy, Finset.card_erase_of_mem hx]; omega : 0 < (((C i).erase x).erase y).card)
      have hzy : z ≠ y := (Finset.mem_erase.mp hz).1
      have hzx : z ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1
      have hzC : z ∈ C i := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).2
      obtain ⟨hux, hcx⟩ := (Finset.mem_filter.mp hx).2
      obtain ⟨huy, hcy⟩ := (Finset.mem_filter.mp hyC).2
      obtain ⟨huz, hcz⟩ := (Finset.mem_filter.mp hzC).2
      rcases hnoclaw x y z hux huy huz hxy.symm hzy.symm hzx.symm with h | h | h
      · exact c.valid (show (G.induce {v : Fin n | G.Adj u v}).Adj ⟨x, hux⟩ ⟨y, huy⟩ from h) (hcx.trans hcy.symm)
      · exact c.valid (show (G.induce {v : Fin n | G.Adj u v}).Adj ⟨y, huy⟩ ⟨z, huz⟩ from h) (hcy.trans hcz.symm)
      · exact c.valid (show (G.induce {v : Fin n | G.Adj u v}).Adj ⟨x, hux⟩ ⟨z, huz⟩ from h) (hcx.trans hcz.symm)
    calc Nu.card = ∑ i : Fin 5, (C i).card := hsum_C.symm
      _ ≤ ∑ _i : Fin 5, 2 := Finset.sum_le_sum (fun i _ => hC_le2 i)
      _ = 10 := by simp
  -- Lower bound: deg(u) ≥ 8 ⇒ each (C i).card + 7 ≤ Nu.card ⇒ 4 * Nu.card ≥ 35 ⇒ Nu.card ≥ 9!
  have hdeg8 : 8 ≤ Nu.card := by
    obtain ⟨v₀, huv₀⟩ := hno_iso u
    have hge7 : 7 ≤ Nu.card := by
      let cn := Finset.univ.filter (fun z : Fin n => G.Adj u z ∧ G.Adj v₀ z)
      have hcn : 6 ≤ cn.card := common_nbr_card_ge (by omega : 2 ≤ 8) G hnot hdbl huv₀
      have hv₀_not : v₀ ∉ cn := fun h => (Finset.mem_filter.mp h).2.2.ne rfl
      have hsub : insert v₀ cn ⊆ Nu := by
        intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv₀⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz').2.1⟩
      have hle := Finset.card_le_card hsub; rw [Finset.card_insert_of_notMem hv₀_not] at hle; omega
    by_contra hlt; have hNu7 : Nu.card = 7 := by omega
    have hinj : Function.Injective c := by
      intro x y hxy; by_contra hne
      have hxNu : x.1 ∈ Nu := Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩
      have hyNu : y.1 ∈ Nu := Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩
      let cn := Finset.univ.filter (fun z : Fin n => G.Adj u z ∧ G.Adj x.1 z)
      have hsub : cn ⊆ Nu.erase x.1 := fun z hz =>
        Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hz).2.2.ne.symm,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2.1⟩⟩
      have hcn_ge : 6 ≤ cn.card := common_nbr_card_ge (by omega : 2 ≤ 8) G hnot hdbl x.2
      have herase : (Nu.erase x.1).card = 6 := by rw [Finset.card_erase_of_mem hxNu, hNu7]
      have heq : cn = Nu.erase x.1 := Finset.eq_of_subset_of_card_le hsub (by omega)
      have hy_in : y.1 ∈ cn := by rw [heq]; exact Finset.mem_erase.mpr ⟨fun h => hne (Subtype.ext h.symm), hyNu⟩
      exact c.valid (show (G.induce {v : Fin n | G.Adj u v}).Adj x y from (Finset.mem_filter.mp hy_in).2.2) hxy
    have hle := Fintype.card_le_of_injective c hinj
    have hcard : Fintype.card {v : Fin n | G.Adj u v} = Nu.card := Fintype.card_of_subtype Nu (fun z => by simp [Nu])
    rw [hcard, hNu7, Fintype.card_fin] at hle; omega
  have hsum_le : ∑ i : Fin 5, ((C i).card + 7) ≤ ∑ _i : Fin 5, Nu.card :=
    Finset.sum_le_sum (fun i _ => indep_in_nbr_card_bound (k := 8) (by omega) G hnot hdbl u hdeg8 (C i)
      (Finset.filter_subset _ _) (fun x hx y hy hxy => by
        obtain ⟨hx', hcx⟩ := (Finset.mem_filter.mp hx).2
        obtain ⟨hy', hcy⟩ := (Finset.mem_filter.mp hy).2
        exact c.valid (show (G.induce {v : Fin n | G.Adj u v}).Adj ⟨x, hx'⟩ ⟨y, hy'⟩ from hxy) (hcx.trans hcy.symm)))
  rw [Finset.sum_add_distrib, hsum_C, Finset.sum_const, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, smul_eq_mul] at hsum_le
  change Nu.card = 9 ∨ Nu.card = 10
  omega

end Erdos628DCK6Deg8ProfileK8Claw


namespace Erdos628DCK8ClawFreeNoApex

open SimpleGraph Finset
open scoped Classical

/-- **Main Theorem (`dc_k8_claw_free_no_apex_and_deg_9_10`, ALL `n ∈ ℕ`)**:
In ANY `K_8`-free `8`-chromatic claw-free double-critical graph `G` on `Fin n`
(with no isolated vertices):
  1. `G` has NO apex vertex (`∀ u, ∃ b, b ≠ u ∧ ¬ G.Adj u b`), and
  2. EVERY vertex `u : Fin n` satisfies `deg(u) = 9 ∨ deg(u) = 10`! -/
theorem dc_k8_claw_free_no_apex_and_deg_9_10 {n : ℕ}
    (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable 7)
    (hcf : G.CliqueFree 8)
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable 6)
    (hno_iso : ∀ v : Fin n, ∃ w : Fin n, G.Adj v w)
    (hclaw_free : ∀ u a b c : Fin n, G.Adj u a → G.Adj u b → G.Adj u c →
      a ≠ b → b ≠ c → a ≠ c → G.Adj a b ∨ G.Adj b c ∨ G.Adj a c) :
    (∀ u : Fin n, ∃ b : Fin n, b ≠ u ∧ ¬ G.Adj u b) ∧
    (∀ u : Fin n, (Finset.univ.filter (fun v : Fin n => G.Adj u v)).card = 9 ∨
                  (Finset.univ.filter (fun v : Fin n => G.Adj u v)).card = 10) := by
  have hno_apex : ∀ a : Fin n, ∃ b : Fin n, b ≠ a ∧ ¬ G.Adj a b := by
    intro a; by_contra hno; push Not at hno
    -- Deleting apex vertex `a` leaves a `K_7`-free `7`-chromatic claw-free double-critical graph `G'`,
    -- contradicting Rolek-Song (2017) `dc_k7_claw_free_impossible`!
    have hn_pos : 0 < n := Fin.pos a
    let e : {x : Fin n // x ≠ a} ≃ Fin (n - 1) :=
      Fintype.equivFinOfCardEq (by
        have h1 : Fintype.card {x : Fin n // x ≠ a} = (Finset.univ.erase a).card :=
          Fintype.card_of_subtype (Finset.univ.erase a) (fun z => by simp)
        rw [h1, Finset.card_erase_of_mem (Finset.mem_univ _)]; simp)
    let G' : SimpleGraph (Fin (n - 1)) := {
      Adj := fun x y => G.Adj (e.symm x).1 (e.symm y).1
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun x h => h.ne rfl⟩
    }
    have hnot' : ¬ G'.Colorable 6 := by
      rintro ⟨c⟩; apply hnot
      refine ⟨Coloring.mk (fun v =>
        if hva : v = a then ⟨6, by omega⟩
        else ⟨(c (e ⟨v, hva⟩)).val, by have := (c (e ⟨v, hva⟩)).isLt; omega⟩) ?_⟩
      intro x y hxy
      by_cases hxa : x = a <;> by_cases hya : y = a
      · exact absurd (hxa.trans hya.symm) hxy.ne
      · simp only [hxa, hya, ↓reduceDIte, ne_eq, Fin.mk.injEq]
        have := (c (e ⟨y, hya⟩)).isLt; omega
      · simp only [hxa, hya, ↓reduceDIte, ne_eq, Fin.mk.injEq]
        have := (c (e ⟨x, hxa⟩)).isLt; omega
      · simp only [hxa, hya, ↓reduceDIte, ne_eq, Fin.mk.injEq]
        intro heq
        have hxy' : G'.Adj (e ⟨x, hxa⟩) (e ⟨y, hya⟩) := by simp only [G', Equiv.symm_apply_apply]; exact hxy
        exact c.valid hxy' (Fin.ext heq)
    have hcf' : G'.CliqueFree 7 := by
      intro K hK
      let K' : Finset (Fin n) := insert a (K.image (fun x => (e.symm x).1))
      have ha_not : a ∉ K.image (fun x => (e.symm x).1) := by
        intro hmem; rcases Finset.mem_image.mp hmem with ⟨x, _, hx⟩; exact (e.symm x).2 hx
      have hK'_card : K'.card = 8 := by
        rw [Finset.card_insert_of_notMem ha_not,
            Finset.card_image_of_injective _ (fun x y h => e.symm.injective (Subtype.ext h)), hK.card_eq]
      have hK'_clique : G.IsClique (K' : Set (Fin n)) := by
        intro x hx y hy hxy
        simp only [K', Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, Finset.mem_image] at hx hy
        rcases hx with rfl | ⟨x', hx', rfl⟩ <;> rcases hy with rfl | ⟨y', hy', rfl⟩
        · exact absurd rfl hxy
        · exact hno _ (e.symm y').2
        · exact (hno _ (e.symm x').2).symm
        · exact hK.isClique hx' hy' (fun h => hxy (by rw [h]))
      exact hcf K' ⟨hK'_clique, hK'_card⟩
    have hdbl' : ∀ {x y : Fin (n - 1)}, G'.Adj x y → (G'.induce ({x, y} : Set (Fin (n - 1)))ᶜ).Colorable 5 := by
      intro x y hxy; obtain ⟨c⟩ := hdbl hxy
      have ha_in : a ∈ ({(e.symm x).1, (e.symm y).1} : Set (Fin n))ᶜ := by
        simp [(e.symm x).2.symm, (e.symm y).2.symm]
      let ca := c ⟨a, ha_in⟩
      refine ⟨Coloring.mk (fun v =>
        have hv_in : (e.symm v.1).1 ∈ ({(e.symm x).1, (e.symm y).1} : Set (Fin n))ᶜ := by
          have hv2 := v.2; simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hv2 ⊢
          exact ⟨fun h => hv2.1 (e.symm.injective (Subtype.ext h)), fun h => hv2.2 (e.symm.injective (Subtype.ext h))⟩
        have hne : c ⟨(e.symm v.1).1, hv_in⟩ ≠ ca :=
          c.valid (show (G.induce ({(e.symm x).1, (e.symm y).1} : Set (Fin n))ᶜ).Adj
            ⟨(e.symm v.1).1, hv_in⟩ ⟨a, ha_in⟩ from (hno _ (e.symm v.1).2).symm)
        let cv := c ⟨(e.symm v.1).1, hv_in⟩
        if hlt : cv.val < ca.val then ⟨cv.val, by have := ca.isLt; omega⟩
        else ⟨cv.val - 1, by
          have hne_val : cv.val ≠ ca.val := fun h => hne (Fin.ext h)
          have := cv.isLt; omega⟩) ?_⟩
      intro p q hpq
      have hp_in : (e.symm p.1).1 ∈ ({(e.symm x).1, (e.symm y).1} : Set (Fin n))ᶜ := by
        have h2 := p.2; simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at h2 ⊢
        exact ⟨fun h => h2.1 (e.symm.injective (Subtype.ext h)), fun h => h2.2 (e.symm.injective (Subtype.ext h))⟩
      have hq_in : (e.symm q.1).1 ∈ ({(e.symm x).1, (e.symm y).1} : Set (Fin n))ᶜ := by
        have h2 := q.2; simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at h2 ⊢
        exact ⟨fun h => h2.1 (e.symm.injective (Subtype.ext h)), fun h => h2.2 (e.symm.injective (Subtype.ext h))⟩
      have hvalid : c ⟨(e.symm p.1).1, hp_in⟩ ≠ c ⟨(e.symm q.1).1, hq_in⟩ :=
        c.valid (show (G.induce ({(e.symm x).1, (e.symm y).1} : Set (Fin n))ᶜ).Adj
          ⟨(e.symm p.1).1, hp_in⟩ ⟨(e.symm q.1).1, hq_in⟩ from hpq)
      have hnp : c ⟨(e.symm p.1).1, hp_in⟩ ≠ ca :=
        c.valid (show (G.induce ({(e.symm x).1, (e.symm y).1} : Set (Fin n))ᶜ).Adj
          ⟨(e.symm p.1).1, hp_in⟩ ⟨a, ha_in⟩ from (hno _ (e.symm p.1).2).symm)
      have hnq : c ⟨(e.symm q.1).1, hq_in⟩ ≠ ca :=
        c.valid (show (G.induce ({(e.symm x).1, (e.symm y).1} : Set (Fin n))ᶜ).Adj
          ⟨(e.symm q.1).1, hq_in⟩ ⟨a, ha_in⟩ from (hno _ (e.symm q.1).2).symm)
      have hval_ne : (c ⟨(e.symm p.1).1, hp_in⟩).val ≠ (c ⟨(e.symm q.1).1, hq_in⟩).val := fun h => hvalid (Fin.ext h)
      have hnp_val : (c ⟨(e.symm p.1).1, hp_in⟩).val ≠ ca.val := fun h => hnp (Fin.ext h)
      have hnq_val : (c ⟨(e.symm q.1).1, hq_in⟩).val ≠ ca.val := fun h => hnq (Fin.ext h)
      simp only [ne_eq]; split_ifs <;> simp only [Fin.mk.injEq] <;> omega
    have hno_iso' : ∀ x : Fin (n - 1), ∃ y : Fin (n - 1), G'.Adj x y := by
      intro x
      have hcn := Erdos628DCClawFree.common_nbr_card_ge (by omega : 2 ≤ 8) G hnot hdbl (hno _ (e.symm x).2)
      obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter (fun z : Fin n => G.Adj a z ∧ G.Adj (e.symm x).1 z)).card)
      have hza : z ≠ a := (Finset.mem_filter.mp hz).2.1.ne.symm
      have hxz : G.Adj (e.symm x).1 z := (Finset.mem_filter.mp hz).2.2
      exact ⟨e ⟨z, hza⟩, by simp only [G', Equiv.symm_apply_apply]; exact hxz⟩
    have hclaw' : ∀ u p q r : Fin (n - 1), G'.Adj u p → G'.Adj u q → G'.Adj u r →
        p ≠ q → q ≠ r → p ≠ r → G'.Adj p q ∨ G'.Adj q r ∨ G'.Adj p r := by
      intro u p q r hup huq hur hpq hqr hpr
      exact hclaw_free (e.symm u).1 (e.symm p).1 (e.symm q).1 (e.symm r).1 hup huq hur
        (fun h => hpq (e.symm.injective (Subtype.ext h)))
        (fun h => hqr (e.symm.injective (Subtype.ext h)))
        (fun h => hpr (e.symm.injective (Subtype.ext h)))
    exact Erdos628DCK7ClawFreeComplete.dc_k7_claw_free_impossible G' hnot' hcf' hdbl' hno_iso' hclaw'
  refine ⟨hno_apex, fun u => ?_⟩
  exact Erdos628DCK6Deg8ProfileK8Claw.dc_k8_claw_free_deg_9_or_10 G hnot hdbl hno_iso u (hno_apex u) (hclaw_free u)

end Erdos628DCK8ClawFreeNoApex