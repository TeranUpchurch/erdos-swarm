import Mathlib

-- General-k r-Colorable Neighborhood Degree Lower Bound for ALL k ≥ 4, r ≥ 2, n ∈ ℕ (Erdős Problem #628):
--
-- For EVERY k-chromatic double-critical graph G (`¬ G.Colorable (k - 1)`,
-- `∀ ab, (G - {a, b}).Colorable (k - 2)`):
--   1. (common_nbr_card_ge): Every edge `uv` has `|N(u) ∩ N(v)| ≥ k - 2`.
--   2. (nbr_not_independent): No non-isolated vertex `o` has an independent neighborhood (`1`-colorable).
--   3. (indep_subset_nbr_compl_ge_k_sub_1): For EVERY vertex `o` with `deg(o) ≥ k` and EVERY nonempty
--      independent subset `I ⊆ N(o)`, **`|N(o) \ I| ≥ k - 1`**!
--   4. (rcol_nbr_deg_bound): For EVERY vertex `o` with `deg(o) ≥ k` whose neighborhood `G[N(o)]` is
--      `r`-colorable (`r ≥ 2`), **`(r - 1) * deg(o) ≥ r * (k - 1)`**!
--      In particular, for `r = k - 4` (every `o ∈ O` in the `|S| = 2` branch of `Erdos628_max_unique_col.lean`):
--        • `k = 5`: impossible (`O = ∅`)
--        • `k = 6`: `deg(o) ≥ 10` (and `≥ 12` by `Erdos628_bipartite_nbr_2k.lean`)
--        • `k = 7`: `deg(o) ≥ 9` (`> k + 1`)
--        • `k = 8`: `deg(o) ≥ 10` (`> k + 1`)

namespace Erdos628RColNbrDegBound

open Finset SimpleGraph
open scoped Classical

/-- General-`k` common-color lemma. -/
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

/-- **Theorem 1 (`common_nbr_card_ge`)**:
Every edge `u v` in a `k`-chromatic double-critical graph has at least `k - 2` common neighbors. -/
theorem common_nbr_card_ge {n k : ℕ} (hk : 2 ≤ k) (G : SimpleGraph (Fin n))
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
    obtain ⟨z, hz_in, huz, hvz, hcz⟩ := common_color_in_every_col hk G hnot huv c col
    have hz_cn : z ∈ cn := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huz, hvz⟩
    exact Finset.mem_image.mpr ⟨⟨z, hz_cn⟩, Finset.mem_attach _ _, hcz⟩
  have hle1 := Finset.card_le_card hsub
  have hle2 : img.card ≤ cn.attach.card := Finset.card_image_le
  rw [Finset.card_univ, Fintype.card_fin] at hle1
  rw [Finset.card_attach] at hle2
  exact hle1.trans hle2

/-- **Theorem 2 (`nbr_not_independent`)**:
For ALL `k ≥ 3`, NO non-isolated vertex `o` can have an independent neighborhood. -/
theorem nbr_not_independent {n k : ℕ} (hk : 3 ≤ k) (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (k - 1))
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable (k - 2))
    (o : Fin n) (hdeg : ∃ v : Fin n, G.Adj o v)
    (hind : ∀ x y : Fin n, G.Adj o x → G.Adj o y → ¬ G.Adj x y) : False := by
  obtain ⟨v, hov⟩ := hdeg
  have hge := common_nbr_card_ge (by omega) G hnot hdbl hov
  have hpos : 0 < (Finset.univ.filter (fun z : Fin n => G.Adj o z ∧ G.Adj v z)).card := by omega
  obtain ⟨z, hz⟩ := Finset.card_pos.mp hpos
  obtain ⟨hoz, hvz⟩ := (Finset.mem_filter.mp hz).2
  exact hind v z hov hoz hvz

/-- **Theorem 3 (`indep_subset_nbr_compl_ge_k_sub_1`)**:
For EVERY `k ≥ 4`, EVERY vertex `o` with `deg(o) ≥ k`, and EVERY nonempty independent subset
`I ⊆ N(o)`, **`|N(o) \ I| ≥ k - 1`**! -/
theorem indep_subset_nbr_compl_ge_k_sub_1 {n k : ℕ} (hk : 4 ≤ k) (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (k - 1))
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable (k - 2))
    (o : Fin n) (hdeg : k ≤ (Finset.univ.filter (fun w : Fin n => G.Adj o w)).card)
    (I : Finset (Fin n)) (hIne : I.Nonempty)
    (hIsub : I ⊆ Finset.univ.filter (fun w : Fin n => G.Adj o w))
    (hIind : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) :
    k - 1 ≤ (Finset.univ.filter (fun w : Fin n => G.Adj o w) \ I).card := by
  let No := Finset.univ.filter (fun w : Fin n => G.Adj o w)
  let J := No \ I
  change k - 1 ≤ J.card
  by_contra hlt
  push Not at hlt
  obtain ⟨v, hvI⟩ := hIne
  have hov : G.Adj o v := (Finset.mem_filter.mp (hIsub hvI)).2
  have hcn_sub_J : Finset.univ.filter (fun z : Fin n => G.Adj o z ∧ G.Adj v z) ⊆ J := by
    intro z hz
    obtain ⟨hoz, hvz⟩ := (Finset.mem_filter.mp hz).2
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hoz⟩, ?_⟩
    intro hzI
    exact hIind v hvI z hzI hvz
  have hJge : k - 2 ≤ J.card :=
    (common_nbr_card_ge (by omega) G hnot hdbl hov).trans (Finset.card_le_card hcn_sub_J)
  have hJeq : J.card = k - 2 := by omega
  -- Since `|No| ≥ k` and `|J| = k - 2`, `|I| = |No| - |J| ≥ 2`, so there exists `v' ∈ I \ {v}`!
  have hIcard : 2 ≤ I.card := by
    have hNo_ge : k ≤ No.card := hdeg
    have h1 : J.card = No.card - I.card := Finset.card_sdiff_of_subset hIsub
    have h2 : I.card ≤ No.card := Finset.card_le_card hIsub
    omega
  obtain ⟨v', hv'I, hvv'⟩ : ∃ v' ∈ I, v' ≠ v := by
    have hpos : 0 < (I.erase v).card := by rw [Finset.card_erase_of_mem hvI]; omega
    obtain ⟨v', hv'⟩ := Finset.card_pos.mp hpos
    exact ⟨v', (Finset.mem_erase.mp hv').2, (Finset.mem_erase.mp hv').1⟩
  have hov' : G.Adj o v' := (Finset.mem_filter.mp (hIsub hv'I)).2
  -- Every vertex in `J` is adjacent to `v'` (because `N(o) ∩ N(v') ⊆ J` has size `≥ k - 2 = |J|`).
  have hcn'_sub_J : Finset.univ.filter (fun z : Fin n => G.Adj o z ∧ G.Adj v' z) ⊆ J := by
    intro z hz
    obtain ⟨hoz, hv'z⟩ := (Finset.mem_filter.mp hz).2
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hoz⟩, ?_⟩
    intro hzI
    exact hIind v' hv'I z hzI hv'z
  have hcn'_ge : k - 2 ≤ (Finset.univ.filter (fun z : Fin n => G.Adj o z ∧ G.Adj v' z)).card :=
    common_nbr_card_ge (by omega) G hnot hdbl hov'
  have hcn'_eq_J : Finset.univ.filter (fun z : Fin n => G.Adj o z ∧ G.Adj v' z) = J :=
    Finset.eq_of_subset_of_card_le hcn'_sub_J (by omega)
  -- Take a `(k - 2)`-coloring `c` of `G - {o, v}`. Every color appears on `N(o) ∩ N(v) ⊆ J`!
  obtain ⟨c⟩ := hdbl hov
  have hv'_in : v' ∈ ({o, v} : Set (Fin n))ᶜ := by simp [hov'.ne.symm, hvv']
  obtain ⟨z, hz_in, hoz, hvz, hcz⟩ :=
    common_color_in_every_col (by omega) G hnot hov c (c ⟨v', hv'_in⟩)
  have hzJ : z ∈ J := hcn_sub_J (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hoz, hvz⟩)
  have hz_cn' : z ∈ Finset.univ.filter (fun z : Fin n => G.Adj o z ∧ G.Adj v' z) := by
    rw [hcn'_eq_J]; exact hzJ
  have hv'z : G.Adj v' z := (Finset.mem_filter.mp hz_cn').2.2
  exact c.valid (show (G.induce ({o, v} : Set (Fin n))ᶜ).Adj ⟨v', hv'_in⟩ ⟨z, hz_in⟩ from hv'z) hcz.symm

/-- **Theorem 4 (`rcol_nbr_deg_bound`)**:
For ALL `k ≥ 4`, ALL `r ≥ 2`, and EVERY vertex `o` with `deg(o) ≥ k` whose neighborhood `G[N(o)]`
is `r`-colorable, **`(r - 1) * deg(o) ≥ r * (k - 1)`**! -/
theorem rcol_nbr_deg_bound {n k r : ℕ} (hk : 4 ≤ k) (hr : 2 ≤ r) (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (k - 1))
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable (k - 2))
    (o : Fin n) (hdeg : k ≤ (Finset.univ.filter (fun w : Fin n => G.Adj o w)).card)
    (c : (G.induce {w : Fin n | G.Adj o w}).Coloring (Fin r)) :
    r * (k - 1) ≤ (r - 1) * (Finset.univ.filter (fun w : Fin n => G.Adj o w)).card := by
  let No := Finset.univ.filter (fun w : Fin n => G.Adj o w)
  change r * (k - 1) ≤ (r - 1) * No.card
  let C : Fin r → Finset (Fin n) := fun i =>
    No.filter (fun w => ∃ hw : G.Adj o w, c ⟨w, hw⟩ = i)
  have hC_bound : ∀ i : Fin r, (C i).card + (k - 1) ≤ No.card := by
    intro i
    by_cases hne : (C i).Nonempty
    · have hsub : C i ⊆ No := Finset.filter_subset _ _
      have hind : ∀ x ∈ C i, ∀ y ∈ C i, ¬ G.Adj x y := by
        intro x hx y hy hxy
        obtain ⟨hx', hcx⟩ := (Finset.mem_filter.mp hx).2
        obtain ⟨hy', hcy⟩ := (Finset.mem_filter.mp hy).2
        exact c.valid (show (G.induce {w : Fin n | G.Adj o w}).Adj ⟨x, hx'⟩ ⟨y, hy'⟩ from hxy)
          (hcx.trans hcy.symm)
      have hge := indep_subset_nbr_compl_ge_k_sub_1 hk G hnot hdbl o hdeg (C i) hne hsub hind
      change k - 1 ≤ (No \ C i).card at hge
      have hsdiff : (No \ C i).card = No.card - (C i).card := Finset.card_sdiff_of_subset hsub
      have hle : (C i).card ≤ No.card := Finset.card_le_card hsub
      omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [hne, Finset.card_empty]
      have hNo_ge : k ≤ No.card := hdeg
      omega
  have hsum_le : ∑ i : Fin r, ((C i).card + (k - 1)) ≤ ∑ _i : Fin r, No.card :=
    Finset.sum_le_sum (fun i _ => hC_bound i)
  have hsum_C : ∑ i : Fin r, (C i).card = No.card := by
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin r)) C := by
      intro i _ j _ hij
      change Disjoint (C i) (C j)
      rw [Finset.disjoint_left]
      intro w hwi hwj
      obtain ⟨hwo, hci⟩ := (Finset.mem_filter.mp hwi).2
      obtain ⟨_, hcj⟩ := (Finset.mem_filter.mp hwj).2
      exact hij (hci.symm.trans hcj)
    have hbi : (Finset.univ : Finset (Fin r)).biUnion C = No := by
      ext w
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, C, Finset.mem_filter]
      constructor
      · rintro ⟨_, hwNo, _⟩; exact hwNo
      · intro hwNo
        have hwo : G.Adj o w := (Finset.mem_filter.mp hwNo).2
        exact ⟨c ⟨w, hwo⟩, hwNo, hwo, rfl⟩
    rw [← Finset.card_biUnion hdisj, hbi]
  rw [Finset.sum_add_distrib, hsum_C, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum_le
  -- `No.card + r * (k - 1) ≤ r * No.card`, and `r * No.card = (r - 1) * No.card + No.card`.
  have hmul : r * No.card = (r - 1) * No.card + No.card := by
    cases r with
    | zero => omega
    | succ m => simp [Nat.succ_mul]
  omega

end Erdos628RColNbrDegBound
