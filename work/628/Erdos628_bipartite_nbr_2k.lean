import Mathlib

-- General-k degree bound for vertices with bipartite neighborhoods (Erdős Problem #628):
-- For ALL k ≥ 4 and ALL n ∈ ℕ, in ANY k-chromatic double-critical graph G,
-- if a vertex `o` has a nonempty bipartite neighborhood `G[N(o)]` (e.g. EVERY vertex at `k = 5`,
-- or EVERY vertex `o ∈ O` in the `|S| = 2` branch of `Erdos628_max_unique_col.lean` at `k = 6`!),
-- then:
--   `2 * k ≤ deg(o)`!
--
-- Proof outline (100% pure math, zero case analysis):
--   Let N(o) = A ⊔ B be a bipartition of G[N(o)].
--   1. Every a ∈ A has ≥ k - 2 neighbors in B, and every b ∈ B has ≥ k - 2 neighbors in A.
--   2. Strict non-domination (`no_nbr_dominates_common_nbrs`) forces |A| ≥ k - 1 and |B| ≥ k - 1.
--   3. If |A| = k - 1, every b ∈ B misses a unique f(b) ∈ A, and f : B → A is injective (hence
--      bijective, G[N(o)] ≅ K_{k-1,k-1} - M_{k-1}). In a (k - 2)-coloring of G - {o, f(b₀)},
--      col(b₀) = col(b₁) for some b₁ ∈ B \ {b₀}, and col(f(b₁)) = col(b₁) = col(b₀),
--      contradicting G.Adj (f b₁) b₀!
--   4. Symmetrically |B| ≥ k, hence deg(o) = |A| + |B| ≥ 2k.

namespace Erdos628BipartiteNbr2k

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
    have : c ⟨f a, ha⟩ = c ⟨f b, hb⟩ := by congr 1; exact Subtype.ext hab
    exact hca.symm.trans (this.trans hcb)
  have hsub : Finset.univ.image f ⊆ cn := by
    intro z hz
    obtain ⟨col, _, rfl⟩ := Finset.mem_image.mp hz
    exact hf_mem col
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin] at hcard
  exact hcard

/-- Strict non-domination: no vertex `y ∉ {u, x}` can be adjacent to every common neighbor of `u` and `x`. -/
theorem no_nbr_dominates_common_nbrs {n k : ℕ} (hk : 2 ≤ k) (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (k - 1))
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable (k - 2))
    {u x y : Fin n} (hux : G.Adj u x) (hyu : y ≠ u) (hyx : y ≠ x)
    (hdom : ∀ z : Fin n, G.Adj u z → G.Adj x z → G.Adj y z) : False := by
  obtain ⟨c⟩ := hdbl hux
  have hy_in : y ∈ ({u, x} : Set (Fin n))ᶜ := by simp [hyu, hyx]
  obtain ⟨z, hz_in, huz, hxz, hcz⟩ := common_color_in_every_col hk G hnot hux c (c ⟨y, hy_in⟩)
  exact c.valid (show (G.induce ({u, x} : Set (Fin n))ᶜ).Adj ⟨y, hy_in⟩ ⟨z, hz_in⟩ from hdom z huz hxz) hcz.symm

/-- Core lemma: if `N(o) = A ⊔ B` is a bipartition of `G[N(o)]` and `N(o)` is nonempty,
then `k ≤ A.card`. -/
theorem part_card_ge_k {n k : ℕ} (hk : 4 ≤ k) (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (k - 1))
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable (k - 2))
    {o : Fin n} (A B : Finset (Fin n))
    (hA_nbr : ∀ a ∈ A, G.Adj o a)
    (hB_nbr : ∀ b ∈ B, G.Adj o b)
    (hcover : ∀ z : Fin n, G.Adj o z → z ∈ A ∨ z ∈ B)
    (hA_ind : ∀ a₁ ∈ A, ∀ a₂ ∈ A, ¬ G.Adj a₁ a₂)
    (hB_ind : ∀ b₁ ∈ B, ∀ b₂ ∈ B, ¬ G.Adj b₁ b₂)
    (hne : A.Nonempty ∨ B.Nonempty) :
    k ≤ A.card := by
  -- Helper: every `a ∈ A` has at least `k - 2` neighbors in `B`, and vice versa.
  have hdegB : ∀ a ∈ A, k - 2 ≤ (B.filter (fun b => G.Adj a b)).card := by
    intro a ha
    have hcn := common_nbrs_ge (by omega) G hnot hdbl (hA_nbr a ha)
    have hsub : Finset.univ.filter (fun z => G.Adj o z ∧ G.Adj a z) ⊆ B.filter (fun b => G.Adj a b) := by
      intro z hz
      obtain ⟨_, hoz, haz⟩ := Finset.mem_filter.mp hz
      rcases hcover z hoz with hzA | hzB
      · exact absurd haz (hA_ind a ha z hzA)
      · exact Finset.mem_filter.mpr ⟨hzB, haz⟩
    exact hcn.trans (Finset.card_le_card hsub)
  have hdegA : ∀ b ∈ B, k - 2 ≤ (A.filter (fun a => G.Adj b a)).card := by
    intro b hb
    have hcn := common_nbrs_ge (by omega) G hnot hdbl (hB_nbr b hb)
    have hsub : Finset.univ.filter (fun z => G.Adj o z ∧ G.Adj b z) ⊆ A.filter (fun a => G.Adj b a) := by
      intro z hz
      obtain ⟨_, hoz, hbz⟩ := Finset.mem_filter.mp hz
      rcases hcover z hoz with hzA | hzB
      · exact Finset.mem_filter.mpr ⟨hzA, hbz⟩
      · exact absurd hbz (hB_ind b hb z hzB)
    exact hcn.trans (Finset.card_le_card hsub)
  -- Both `A` and `B` have cardinality ≥ `k - 2 ≥ 2`.
  have hA_non : A.Nonempty := by
    rcases hne with hA | ⟨b, hb⟩
    · exact hA
    · have h1 := hdegA b hb
      have hpos : 0 < (A.filter (fun a => G.Adj b a)).card := by omega
      obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos
      exact ⟨a, (Finset.mem_filter.mp ha).1⟩
  have hB_ge : k - 2 ≤ B.card := by
    obtain ⟨a, ha⟩ := hA_non
    exact (hdegB a ha).trans (Finset.card_le_card (Finset.filter_subset _ _))
  have hB_non : B.Nonempty := Finset.card_pos.mp (by omega)
  have hA_ge : k - 2 ≤ A.card := by
    obtain ⟨b, hb⟩ := hB_non
    exact (hdegA b hb).trans (Finset.card_le_card (Finset.filter_subset _ _))
  -- Strict non-domination on `B`: no `b₁ ≠ b₂ ∈ B` has `N_A(b₁) ⊆ N_A(b₂)`.
  have hB_ndom : ∀ b₁ ∈ B, ∀ b₂ ∈ B, b₁ ≠ b₂ →
      ¬ (∀ a ∈ A, G.Adj b₁ a → G.Adj b₂ a) := by
    intro b₁ hb₁ b₂ hb₂ hne12 hdom
    exact no_nbr_dominates_common_nbrs (by omega) G hnot hdbl (hB_nbr b₁ hb₁)
      (hB_nbr b₂ hb₂).ne.symm hne12.symm (fun z hoz hb1z => by
        rcases hcover z hoz with hzA | hzB
        · exact hdom z hzA hb1z
        · exact absurd hb1z (hB_ind b₁ hb₁ z hzB))
  -- Step 1: `k - 1 ≤ A.card`.
  have hA_ge_km1 : k - 1 ≤ A.card := by
    by_contra hlt
    have hA_eq : A.card = k - 2 := by omega
    obtain ⟨b₁, hb₁⟩ := hB_non
    have hB2 : 1 ≤ (B.erase b₁).card := by rw [Finset.card_erase_of_mem hb₁]; omega
    obtain ⟨b₂, hb₂er⟩ := Finset.card_pos.mp (by omega : 0 < (B.erase b₁).card)
    have hb₂_ne : b₂ ≠ b₁ := (Finset.mem_erase.mp hb₂er).1
    have hb₂ : b₂ ∈ B := (Finset.mem_erase.mp hb₂er).2
    have hfull2 : A.filter (fun a => G.Adj b₂ a) = A :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by have := hdegA b₂ hb₂; omega)
    exact hB_ndom b₁ hb₁ b₂ hb₂ hb₂_ne.symm (fun a ha _ => by
      have : a ∈ A.filter (fun a => G.Adj b₂ a) := by rw [hfull2]; exact ha
      exact (Finset.mem_filter.mp this).2)
  -- Symmetrically, `k - 1 ≤ B.card` (we only need `k - 1 ≤ B.card` for Step 2!).
  have hB_ge_km1 : k - 1 ≤ B.card := by
    by_contra hlt
    have hB_eq : B.card = k - 2 := by omega
    obtain ⟨a₁, ha₁⟩ := hA_non
    have hA2 : 1 ≤ (A.erase a₁).card := by rw [Finset.card_erase_of_mem ha₁]; omega
    obtain ⟨a₂, ha₂er⟩ := Finset.card_pos.mp (by omega : 0 < (A.erase a₁).card)
    have ha₂_ne : a₂ ≠ a₁ := (Finset.mem_erase.mp ha₂er).1
    have ha₂ : a₂ ∈ A := (Finset.mem_erase.mp ha₂er).2
    have hfull2 : B.filter (fun b => G.Adj a₂ b) = B :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by have := hdegB a₂ ha₂; omega)
    exact no_nbr_dominates_common_nbrs (by omega) G hnot hdbl (hA_nbr a₁ ha₁)
      (hA_nbr a₂ ha₂).ne.symm ha₂_ne (fun z hoz ha1z => by
        rcases hcover z hoz with hzA | hzB
        · exact absurd ha1z (hA_ind a₁ ha₁ z hzA)
        · have : z ∈ B.filter (fun b => G.Adj a₂ b) := by rw [hfull2]; exact hzB
          exact (Finset.mem_filter.mp this).2)
  -- Step 2: Rule out `A.card = k - 1`!
  by_contra hlt
  have hA_eq : A.card = k - 1 := by omega
  -- Every `b ∈ B` misses a UNIQUE vertex in `A`.
  have hmiss_ex : ∀ b ∈ B, ∃ a ∈ A, ¬ G.Adj b a := by
    intro b hb
    by_contra hall
    push Not at hall
    have hB2 : 1 ≤ (B.erase b).card := by rw [Finset.card_erase_of_mem hb]; omega
    obtain ⟨b', hb'er⟩ := Finset.card_pos.mp (by omega : 0 < (B.erase b).card)
    exact hB_ndom b' (Finset.mem_erase.mp hb'er).2 b hb (Finset.mem_erase.mp hb'er).1
      (fun a ha _ => hall a ha)
  have hmiss_uniq : ∀ b ∈ B, ∀ a₁ ∈ A, ∀ a₂ ∈ A, ¬ G.Adj b a₁ → ¬ G.Adj b a₂ → a₁ = a₂ := by
    intro b hb a₁ ha₁ a₂ ha₂ hn1 hn2
    by_contra hne12
    have hsub : A.filter (fun a => G.Adj b a) ⊆ A \ {a₁, a₂} := by
      intro a ha
      obtain ⟨haA, hba⟩ := Finset.mem_filter.mp ha
      refine Finset.mem_sdiff.mpr ⟨haA, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => hn1 (h ▸ hba), fun h => hn2 (h ▸ hba)⟩
    have hpair_sub : ({a₁, a₂} : Finset (Fin n)) ⊆ A := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hcard_le := Finset.card_le_card hsub
    rw [Finset.card_sdiff_of_subset hpair_sub, Finset.card_pair hne12] at hcard_le
    have := hdegA b hb
    omega
  -- Map `f : B → A` sending each `b ∈ B` to its unique non-neighbor in `A`.
  let f : B → A := fun b =>
    ⟨Classical.choose (hmiss_ex b.1 b.2), (Classical.choose_spec (hmiss_ex b.1 b.2)).1⟩
  have hf_non : ∀ b : B, ¬ G.Adj b.1 (f b).1 :=
    fun b => (Classical.choose_spec (hmiss_ex b.1 b.2)).2
  have hf_adj : ∀ (b : B) (a : A), a ≠ f b → G.Adj b.1 a.1 := by
    intro b a hne_a
    by_contra hna
    exact hne_a (Subtype.ext (hmiss_uniq b.1 b.2 a.1 a.2 (f b).1 (f b).2 hna (hf_non b)))
  have hf_inj : Function.Injective f := by
    intro b₁ b₂ hfeq
    by_contra hne12
    have hval_ne : b₁.1 ≠ b₂.1 := fun h => hne12 (Subtype.ext h)
    exact hB_ndom b₁.1 b₁.2 b₂.1 b₂.2 hval_ne (fun a ha hb1a => by
      have ha_ne : (⟨a, ha⟩ : A) ≠ f b₁ := fun h => by
        have hval : a = (f b₁).1 := congrArg Subtype.val h
        exact hf_non b₁ (hval ▸ hb1a)
      rw [hfeq] at ha_ne
      exact hf_adj b₂ ⟨a, ha⟩ ha_ne)
  -- Now pick `b₀ ∈ B`, let `a₀ = f b₀`, and take a `(k - 2)`-coloring of `G - {o, a₀}`.
  obtain ⟨b₀_val, hb₀_mem⟩ := hB_non
  let b₀ : B := ⟨b₀_val, hb₀_mem⟩
  let a₀ : A := f b₀
  obtain ⟨col⟩ := hdbl (hA_nbr a₀.1 a₀.2)
  have hb₀_ne_a₀ : b₀.1 ≠ a₀.1 := by
    intro heq
    have h1 := hdegB a₀.1 a₀.2
    have : (B.filter (fun b => G.Adj a₀.1 b)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro b hb hab; exact hB_ind b₀.1 b₀.2 b hb (heq ▸ hab)
    omega
  have hb₀_in : b₀.1 ∈ ({o, a₀.1} : Set (Fin n))ᶜ := by
    simp [(hB_nbr b₀.1 b₀.2).ne.symm, hb₀_ne_a₀]
  -- `col b₀` appears on a common neighbor `b₁` of `o` and `a₀` (hence `b₁ ∈ B \ {b₀}`).
  obtain ⟨b₁_val, hb₁_in, hob₁, ha₀b₁, hcb₁⟩ :=
    common_color_in_every_col (by omega) G hnot (hA_nbr a₀.1 a₀.2) col (col ⟨b₀.1, hb₀_in⟩)
  have hb₁_mem : b₁_val ∈ B := by
    rcases hcover b₁_val hob₁ with hA | hB
    · exact absurd ha₀b₁ (hA_ind a₀.1 a₀.2 b₁_val hA)
    · exact hB
  let b₁ : B := ⟨b₁_val, hb₁_mem⟩
  have hb₁_ne_b₀ : b₁ ≠ b₀ := by
    intro h
    have : G.Adj b₀.1 a₀.1 := by rw [← h]; exact ha₀b₁.symm
    exact hf_non b₀ this
  -- Let `a₁ = f b₁ ≠ a₀`. In `G - {o, a₀}`, `col a₁` appears on a common neighbor `b₂ ∈ B` of `o, a₀`.
  let a₁ : A := f b₁
  have ha₁_ne_a₀ : a₁ ≠ a₀ := fun h => hb₁_ne_b₀ (hf_inj h)
  have ha₁_in : a₁.1 ∈ ({o, a₀.1} : Set (Fin n))ᶜ := by
    simp [(hA_nbr a₁.1 a₁.2).ne.symm, show a₁.1 ≠ a₀.1 from fun h => ha₁_ne_a₀ (Subtype.ext h)]
  obtain ⟨b₂_val, hb₂_in, hob₂, ha₀b₂, hcb₂⟩ :=
    common_color_in_every_col (by omega) G hnot (hA_nbr a₀.1 a₀.2) col (col ⟨a₁.1, ha₁_in⟩)
  have hb₂_mem : b₂_val ∈ B := by
    rcases hcover b₂_val hob₂ with hA | hB
    · exact absurd ha₀b₂ (hA_ind a₀.1 a₀.2 b₂_val hA)
    · exact hB
  let b₂ : B := ⟨b₂_val, hb₂_mem⟩
  -- Since `col b₂ = col a₁`, `b₂` cannot be adjacent to `a₁`, so `f b₂ = a₁ = f b₁`, hence `b₂ = b₁`!
  have hnb₂a₁ : ¬ G.Adj b₂.1 a₁.1 := fun hadj =>
    col.valid (show (G.induce ({o, a₀.1} : Set (Fin n))ᶜ).Adj ⟨b₂.1, hb₂_in⟩ ⟨a₁.1, ha₁_in⟩ from hadj) hcb₂
  have hb₂_eq_b₁ : b₂ = b₁ := hf_inj (by
    by_contra hne_f
    exact hnb₂a₁ (hf_adj b₂ a₁ (Ne.symm hne_f)))
  -- Therefore `col a₁ = col b₂ = col b₁ = col b₀`, contradicting `G.Adj b₀ a₁`!
  have hv_b21 : b₂.1 = b₁.1 := congrArg Subtype.val hb₂_eq_b₁
  have hsub : (⟨b₂.1, hb₂_in⟩ : ↥(({o, a₀.1} : Set (Fin n))ᶜ)) = ⟨b₁.1, hb₁_in⟩ :=
    Subtype.ext hv_b21
  have hcol_eq : col ⟨b₀.1, hb₀_in⟩ = col ⟨a₁.1, ha₁_in⟩ :=
    hcb₁.symm.trans ((congrArg col hsub.symm).trans hcb₂)
  exact col.valid (show (G.induce ({o, a₀.1} : Set (Fin n))ᶜ).Adj ⟨b₀.1, hb₀_in⟩ ⟨a₁.1, ha₁_in⟩
    from hf_adj b₀ a₁ ha₁_ne_a₀) hcol_eq

/-- **Main Theorem (`bipartite_nbr_deg_ge_2k`)**:
For ALL `k ≥ 4` and ALL `n ∈ ℕ`, if a vertex `o` in a `k`-chromatic double-critical graph `G`
has a nonempty bipartite neighborhood `G[N(o)]`, then `deg(o) ≥ 2 * k`! -/
theorem bipartite_nbr_deg_ge_2k {n k : ℕ} (hk : 4 ≤ k) (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (k - 1))
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable (k - 2))
    {o : Fin n} (hnon : ∃ w : Fin n, G.Adj o w)
    (hbip : (G.induce {z : Fin n | G.Adj o z}).Colorable 2) :
    2 * k ≤ (Finset.univ.filter (fun z : Fin n => G.Adj o z)).card := by
  obtain ⟨c⟩ := hbip
  let Nu := Finset.univ.filter (fun z : Fin n => G.Adj o z)
  let A := Nu.filter (fun z => ∃ hz : G.Adj o z, c ⟨z, hz⟩ = 0)
  let B := Nu.filter (fun z => ∃ hz : G.Adj o z, c ⟨z, hz⟩ = 1)
  have hA_nbr : ∀ a ∈ A, G.Adj o a := fun a ha => (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
  have hB_nbr : ∀ b ∈ B, G.Adj o b := fun b hb => (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2
  have hcover : ∀ z : Fin n, G.Adj o z → z ∈ A ∨ z ∈ B := by
    intro z hoz
    have hzNu : z ∈ Nu := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hoz⟩
    match h : c ⟨z, hoz⟩ with
    | ⟨0, _⟩ => exact Or.inl (Finset.mem_filter.mpr ⟨hzNu, hoz, h⟩)
    | ⟨1, _⟩ => exact Or.inr (Finset.mem_filter.mpr ⟨hzNu, hoz, h⟩)
  have hA_ind : ∀ a₁ ∈ A, ∀ a₂ ∈ A, ¬ G.Adj a₁ a₂ := by
    intro a₁ ha₁ a₂ ha₂ hadj
    obtain ⟨_, h1, hc1⟩ := Finset.mem_filter.mp ha₁
    obtain ⟨_, h2, hc2⟩ := Finset.mem_filter.mp ha₂
    exact c.valid (show (G.induce {z : Fin n | G.Adj o z}).Adj ⟨a₁, h1⟩ ⟨a₂, h2⟩ from hadj) (hc1.trans hc2.symm)
  have hB_ind : ∀ b₁ ∈ B, ∀ b₂ ∈ B, ¬ G.Adj b₁ b₂ := by
    intro b₁ hb₁ b₂ hb₂ hadj
    obtain ⟨_, h1, hc1⟩ := Finset.mem_filter.mp hb₁
    obtain ⟨_, h2, hc2⟩ := Finset.mem_filter.mp hb₂
    exact c.valid (show (G.induce {z : Fin n | G.Adj o z}).Adj ⟨b₁, h1⟩ ⟨b₂, h2⟩ from hadj) (hc1.trans hc2.symm)
  have hne : A.Nonempty ∨ B.Nonempty := by
    obtain ⟨w, how⟩ := hnon
    rcases hcover w how with hA | hB
    · exact Or.inl ⟨w, hA⟩
    · exact Or.inr ⟨w, hB⟩
  have hA_k : k ≤ A.card := part_card_ge_k hk G hnot hdbl A B hA_nbr hB_nbr hcover hA_ind hB_ind hne
  have hB_k : k ≤ B.card := part_card_ge_k hk G hnot hdbl B A hB_nbr hA_nbr
    (fun z hoz => (hcover z hoz).symm) hB_ind hA_ind hne.symm
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro z hA hB
    obtain ⟨_, _, hc1⟩ := Finset.mem_filter.mp hA
    obtain ⟨_, _, hc2⟩ := Finset.mem_filter.mp hB
    have : (0 : Fin 2) = 1 := hc1.symm.trans hc2
    exact absurd this (by decide)
  have hsub : A ∪ B ⊆ Nu := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj] at hcard
  show 2 * k ≤ Nu.card
  omega

end Erdos628BipartiteNbr2k
