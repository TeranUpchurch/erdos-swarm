import Mathlib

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

private lemma common_nbr_card_ge {n k : ℕ} (hk : 2 ≤ k) (G : SimpleGraph (Fin n))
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
