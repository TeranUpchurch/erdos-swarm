import Mathlib

-- Standalone general degree-window theorem for non-apex k = 6 double-critical graphs:
-- For any minimum-degree vertex u (deg(u) = δ) in a non-apex 6-chromatic, 6-vertex-critical,
-- double-critical graph on Fin n:
--   1. δ ≤ n - 3  (from antiRank: V \ N[u] contains an edge)
--   2. δ + (δ + 2) / 3 < n  (from 3-colorability of G[N(u)] + pigeonhole + no_nbr_subset)
-- Immediate corollaries:
--   • n = 13 ⇒ δ ∈ {8, 9}
--   • n = 14 ⇒ δ ∈ {8, 9}

namespace Erdos628K6MinDegWindow

open SimpleGraph
open scoped Classical

/-- Drop one forbidden color from `Fin (m + 1)` to obtain `Fin m`. -/
private def dropColor {m : ℕ} (a x : Fin (m + 1)) (h : x ≠ a) : Fin m :=
  if hlt : x.val < a.val then ⟨x.val, by omega⟩
  else ⟨x.val - 1, by
    have hne : x.val ≠ a.val := fun he => h (Fin.ext he)
    omega⟩

private lemma dropColor_ne {m : ℕ} {a x y : Fin (m + 1)} (hx : x ≠ a) (hy : y ≠ a)
    (hxy : x ≠ y) : dropColor a x hx ≠ dropColor a y hy := by
  have hvxy : x.val ≠ y.val := fun h => hxy (Fin.ext h)
  have hvxa : x.val ≠ a.val := fun h => hx (Fin.ext h)
  have hvya : y.val ≠ a.val := fun h => hy (Fin.ext h)
  intro he
  have hval := congrArg Fin.val he
  by_cases hxlt : x.val < a.val <;> by_cases hylt : y.val < a.val <;>
    simp [dropColor, hxlt, hylt] at hval <;> omega

/-- General `antiRank`: if `u` is not universal in a `6`-chromatic, `6`-vertex-critical graph,
then `V \ N[u]` contains an edge. -/
private lemma exists_edge_outside_closed_nbr {n : ℕ} (G : SimpleGraph (Fin n))
    (hnot5 : ¬ G.Colorable 5)
    (hcrit : ∀ v : Fin n, (G.induce ({v}ᶜ : Set (Fin n))).Colorable 5)
    {u : Fin n} (hnu : ∃ w : Fin n, w ≠ u ∧ ¬ G.Adj u w) :
    ∃ a b : Fin n, a ≠ u ∧ ¬ G.Adj u a ∧ b ≠ u ∧ ¬ G.Adj u b ∧ G.Adj a b := by
  by_contra hno
  push Not at hno
  obtain ⟨w, hwu, hnuw⟩ := hnu
  obtain ⟨c⟩ := hcrit w
  have huw : u ∈ ({w}ᶜ : Set (Fin n)) := hwu.symm
  let cu : Fin 5 := c ⟨u, huw⟩
  let d : Fin n → Fin 5 := fun x =>
    if hx : x = u ∨ G.Adj u x then
      c ⟨x, fun hxw => by
        subst hxw
        rcases hx with rfl | hux
        · exact hwu rfl
        · exact hnuw hux⟩
    else cu
  apply hnot5
  refine ⟨Coloring.mk d ?_⟩
  intro p q hpq
  by_cases hp : p = u ∨ G.Adj u p
  · by_cases hq : q = u ∨ G.Adj u q
    · simp only [d, dif_pos hp, dif_pos hq]
      exact c.valid (show (G.induce ({w}ᶜ : Set (Fin n))).Adj _ _ from hpq)
    · push Not at hq
      rcases hp with rfl | hup
      · exact absurd hpq hq.2
      · simp only [d, dif_pos (Or.inr hup), dif_neg (not_or.mpr ⟨hq.1, hq.2⟩)]
        exact c.valid (show (G.induce ({w}ᶜ : Set (Fin n))).Adj _ _ from hup.symm)
  · push Not at hp
    by_cases hq : q = u ∨ G.Adj u q
    · rcases hq with rfl | huq
      · exact absurd hpq.symm hp.2
      · simp only [d, dif_neg (not_or.mpr ⟨hp.1, hp.2⟩), dif_pos (Or.inr huq)]
        exact c.valid (show (G.induce ({w}ᶜ : Set (Fin n))).Adj _ _ from huq)
    · push Not at hq
      exact absurd hpq (hno p q hp.1 hp.2 hq.1 hq.2)

/-- Common color property for `k = 6` (`4`-colorings of `G - u - v`). -/
private lemma common_color_in_every_4col {n : ℕ} (G : SimpleGraph (Fin n))
    (hnot5 : ¬ G.Colorable 5)
    {u v : Fin n} (huv : G.Adj u v)
    (c : (G.induce ({u, v} : Set (Fin n))ᶜ).Coloring (Fin 4))
    (col : Fin 4) :
    ∃ z : Fin n, ∃ (hz : z ∈ ({u, v} : Set (Fin n))ᶜ),
      G.Adj u z ∧ G.Adj v z ∧ c ⟨z, hz⟩ = col := by
  by_contra hno
  push Not at hno
  apply hnot5
  let dFun : Fin n → Fin 5 := fun x =>
    if hx : x ∈ ({u, v} : Set (Fin n))ᶜ then
      if c ⟨x, hx⟩ = col ∧ G.Adj u x then ⟨4, by omega⟩ else ⟨(c ⟨x, hx⟩).val, by omega⟩
    else if x = u then ⟨col.val, by omega⟩ else ⟨4, by omega⟩
  have hd_u : dFun u = ⟨col.val, by omega⟩ := by simp [dFun]
  have hd_v : dFun v = ⟨4, by omega⟩ := by
    have hvnot : v ∉ ({u, v} : Set (Fin n))ᶜ := by simp
    dsimp only [dFun]; rw [dif_neg hvnot, if_neg huv.ne.symm]
  have hd_mem : ∀ (x : Fin n) (hx : x ∈ ({u, v} : Set (Fin n))ᶜ),
      dFun x = if c ⟨x, hx⟩ = col ∧ G.Adj u x then ⟨4, by omega⟩ else ⟨(c ⟨x, hx⟩).val, by omega⟩ := by
    intro x hx; dsimp only [dFun]; rw [dif_pos hx]
  have hu_prop : ∀ x : Fin n, G.Adj u x → dFun u ≠ dFun x := by
    intro x hux
    rw [hd_u]
    by_cases hxv : x = v
    · subst hxv; rw [hd_v]; intro he; have := congrArg Fin.val he; dsimp at this; omega
    · have hx : x ∈ ({u, v} : Set (Fin n))ᶜ := by simp [hux.ne.symm, hxv]
      rw [hd_mem x hx]
      split_ifs with hcond
      · intro he; have := congrArg Fin.val he; dsimp at this; omega
      · intro he; have := congrArg Fin.val he; dsimp at this
        exact hcond ⟨Fin.ext this.symm, hux⟩
  have hv_prop : ∀ x : Fin n, G.Adj v x → dFun v ≠ dFun x := by
    intro x hvx
    rw [hd_v]
    by_cases hxu : x = u
    · subst hxu; rw [hd_u]; intro he; have := congrArg Fin.val he; dsimp at this; omega
    · have hx : x ∈ ({u, v} : Set (Fin n))ᶜ := by simp [hxu, hvx.ne.symm]
      rw [hd_mem x hx]
      have hnot : ¬ (c ⟨x, hx⟩ = col ∧ G.Adj u x) := fun ⟨hca, hux⟩ => hno x hx hux hvx hca
      rw [if_neg hnot]
      intro he; have := congrArg Fin.val he; dsimp at this; omega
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
  · exact absurd (hpR.1.trans hqR.1.symm) (c.valid (show (G.induce ({u, v} : Set (Fin n))ᶜ).Adj ⟨p, hp⟩ ⟨q, hq⟩ from hpq))
  · intro he; have := congrArg Fin.val he; dsimp at this; omega
  · intro he; have := congrArg Fin.val he; dsimp at this; omega
  · intro he; have := congrArg Fin.val he; dsimp at this
    exact c.valid (show (G.induce ({u, v} : Set (Fin n))ᶜ).Adj ⟨p, hp⟩ ⟨q, hq⟩ from hpq) (Fin.ext this)

/-- `no_nbr_subset` for `k = 6`: no vertex `y ∉ {u, x}` is adjacent to all of `N(u) ∩ N(x)`. -/
private lemma k6_no_common_nbr_subset {n : ℕ} (G : SimpleGraph (Fin n))
    (hnot5 : ¬ G.Colorable 5)
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable 4)
    {u x y : Fin n} (hux : G.Adj u x) (hyu : y ≠ u) (hyx : y ≠ x)
    (hsub : ∀ z : Fin n, G.Adj u z → G.Adj x z → G.Adj y z) :
    False := by
  obtain ⟨c⟩ := hdbl hux
  have hyT : y ∈ ({u, x} : Set (Fin n))ᶜ := by simp [hyu, hyx]
  obtain ⟨z, hzT, huz, hxz, hcz⟩ := common_color_in_every_4col G hnot5 hux c (c ⟨y, hyT⟩)
  exact c.valid (show (G.induce ({u, x} : Set (Fin n))ᶜ).Adj ⟨y, hyT⟩ ⟨z, hzT⟩ from hsub z huz hxz) hcz.symm

/-- **General degree upper bound for non-apex `k = 6` double-critical graphs**:
If `u` has degree `δ` and every vertex has degree `≥ δ`, then:
1. `δ + 3 ≤ n`, and
2. `δ + (δ + 2) / 3 < n`. -/
theorem k6_min_deg_upper {n δ : ℕ} (G : SimpleGraph (Fin n))
    (hnot5 : ¬ G.Colorable 5)
    (hcrit : ∀ v : Fin n, (G.induce ({v}ᶜ : Set (Fin n))).Colorable 5)
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable 4)
    (hδ_ge : ∀ v : Fin n, δ ≤ (Finset.univ.filter (G.Adj v)).card)
    {u : Fin n} (hdu : (Finset.univ.filter (G.Adj u)).card = δ)
    (hδ_pos : 4 ≤ δ)
    (hnu : ∃ w : Fin n, w ≠ u ∧ ¬ G.Adj u w) :
    δ + 3 ≤ n ∧ δ + (δ + 2) / 3 < n := by
  let N : Finset (Fin n) := Finset.univ.filter (G.Adj u)
  -- (1) `δ + 3 ≤ n`: `V \ N[u]` contains an edge `a b`.
  obtain ⟨a, b, hau, hnua, hbu, hnub, hab⟩ :=
    exists_edge_outside_closed_nbr G hnot5 hcrit hnu
  have hle_n3 : δ + 3 ≤ n := by
    have hsub : insert u (insert a (insert b N)) ⊆ Finset.univ := Finset.subset_univ _
    have hu_not : u ∉ insert a (insert b N) := by
      simp [hau.symm, hbu.symm, N]
    have ha_not : a ∉ insert b N := by
      simp [hab.ne, N, hnua]
    have hb_not : b ∉ N := by
      simp [N, hnub]
    have hle := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hu_not, Finset.card_insert_of_notMem ha_not,
        Finset.card_insert_of_notMem hb_not, Finset.card_univ, Fintype.card_fin] at hle
    have hN : N.card = δ := hdu
    omega
  -- (2) `G[N(u)]` is `3`-colorable by deleting edge `a b`.
  obtain ⟨c4⟩ := hdbl hab
  have hu_ab : u ∈ ({a, b} : Set (Fin n))ᶜ := by simp [hau.symm, hbu.symm]
  have hz_ab : ∀ z : Fin n, G.Adj u z → z ∈ ({a, b} : Set (Fin n))ᶜ := by
    intro z huz hzab
    rcases hzab with rfl | rfl
    · exact hnua huz
    · exact hnub huz
  let c3 : (G.induce {z : Fin n | G.Adj u z}).Coloring (Fin 3) :=
    Coloring.mk (fun z =>
      dropColor (c4 ⟨u, hu_ab⟩) (c4 ⟨z.1, hz_ab z.1 z.2⟩)
        (fun he => c4.valid (show (G.induce ({a, b} : Set (Fin n))ᶜ).Adj ⟨u, hu_ab⟩ ⟨z.1, hz_ab z.1 z.2⟩
          from z.2) he.symm))
      (fun hxy => dropColor_ne _ _ (c4.valid hxy))
  let P0 : Finset (Fin n) := N.filter (fun z => ∃ hz : G.Adj u z, c3 ⟨z, hz⟩ = 0)
  let P1 : Finset (Fin n) := N.filter (fun z => ∃ hz : G.Adj u z, c3 ⟨z, hz⟩ = 1)
  let P2 : Finset (Fin n) := N.filter (fun z => ∃ hz : G.Adj u z, c3 ⟨z, hz⟩ = 2)
  have hP0_ind : ∀ x ∈ P0, ∀ y ∈ P0, ¬ G.Adj x y := fun x hx y hy hxy => by
    obtain ⟨hx', hcx⟩ := (Finset.mem_filter.mp hx).2
    obtain ⟨hy', hcy⟩ := (Finset.mem_filter.mp hy).2
    exact c3.valid (show (G.induce {z : Fin n | G.Adj u z}).Adj ⟨x, hx'⟩ ⟨y, hy'⟩ from hxy) (hcx.trans hcy.symm)
  have hP1_ind : ∀ x ∈ P1, ∀ y ∈ P1, ¬ G.Adj x y := fun x hx y hy hxy => by
    obtain ⟨hx', hcx⟩ := (Finset.mem_filter.mp hx).2
    obtain ⟨hy', hcy⟩ := (Finset.mem_filter.mp hy).2
    exact c3.valid (show (G.induce {z : Fin n | G.Adj u z}).Adj ⟨x, hx'⟩ ⟨y, hy'⟩ from hxy) (hcx.trans hcy.symm)
  have hP2_ind : ∀ x ∈ P2, ∀ y ∈ P2, ¬ G.Adj x y := fun x hx y hy hxy => by
    obtain ⟨hx', hcx⟩ := (Finset.mem_filter.mp hx).2
    obtain ⟨hy', hcy⟩ := (Finset.mem_filter.mp hy).2
    exact c3.valid (show (G.induce {z : Fin n | G.Adj u z}).Adj ⟨x, hx'⟩ ⟨y, hy'⟩ from hxy) (hcx.trans hcy.symm)
  have hdisj01 : Disjoint P0 P1 := Finset.disjoint_left.mpr fun z h0 h1 => by
    obtain ⟨_, hc0⟩ := (Finset.mem_filter.mp h0).2
    obtain ⟨_, hc1⟩ := (Finset.mem_filter.mp h1).2
    have : (0 : Fin 3) = 1 := hc0.symm.trans hc1; omega
  have hdisj02 : Disjoint P0 P2 := Finset.disjoint_left.mpr fun z h0 h2 => by
    obtain ⟨_, hc0⟩ := (Finset.mem_filter.mp h0).2
    obtain ⟨_, hc2⟩ := (Finset.mem_filter.mp h2).2
    have : (0 : Fin 3) = 2 := hc0.symm.trans hc2; omega
  have hdisj12 : Disjoint P1 P2 := Finset.disjoint_left.mpr fun z h1 h2 => by
    obtain ⟨_, hc1⟩ := (Finset.mem_filter.mp h1).2
    obtain ⟨_, hc2⟩ := (Finset.mem_filter.mp h2).2
    have : (1 : Fin 3) = 2 := hc1.symm.trans hc2; omega
  have hunion : P0 ∪ P1 ∪ P2 = N := by
    ext z
    simp only [Finset.mem_union, P0, P1, P2, Finset.mem_filter]
    constructor
    · rintro ((⟨hz, _⟩ | ⟨hz, _⟩) | ⟨hz, _⟩) <;> exact hz
    · intro hz
      have hz' : G.Adj u z := (Finset.mem_filter.mp hz).2
      match h : c3 ⟨z, hz'⟩ with
      | ⟨0, _⟩ => exact Or.inl (Or.inl ⟨hz, hz', h⟩)
      | ⟨1, _⟩ => exact Or.inl (Or.inr ⟨hz, hz', h⟩)
      | ⟨2, _⟩ => exact Or.inr ⟨hz, hz', h⟩
  have hsum : P0.card + P1.card + P2.card = δ := by
    have hN : N.card = δ := hdu
    rw [← hN, ← hunion, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj02, hdisj12⟩),
        Finset.card_union_of_disjoint hdisj01]
  -- By pigeonhole, some color class `I` has `|I| ≥ (δ + 2) / 3` (hence `|I| ≥ 2`).
  obtain ⟨I, hI_sub, hI_ind, hI_ge⟩ :
      ∃ I : Finset (Fin n), I ⊆ N ∧ (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) ∧ (δ + 2) / 3 ≤ I.card := by
    by_cases h0 : (δ + 2) / 3 ≤ P0.card
    · exact ⟨P0, Finset.filter_subset _ _, hP0_ind, h0⟩
    by_cases h1 : (δ + 2) / 3 ≤ P1.card
    · exact ⟨P1, Finset.filter_subset _ _, hP1_ind, h1⟩
    · exact ⟨P2, Finset.filter_subset _ _, hP2_ind, by omega⟩
  have hI_ge2 : 2 ≤ I.card := by omega
  -- Every `x ∈ N` satisfies `|N ∩ N(x)| ≥ 2 * δ - n` (inclusion-exclusion on `Fin n \ {u, x}`).
  have hcommon_ge : ∀ x ∈ N, 2 * δ - n ≤ (N.filter (G.Adj x)).card := by
    intro x hx
    have hux : G.Adj u x := (Finset.mem_filter.mp hx).2
    let Nx : Finset (Fin n) := Finset.univ.filter (G.Adj x)
    let A : Finset (Fin n) := N.erase x
    let B : Finset (Fin n) := Nx.erase u
    have hu_Nx : u ∈ Nx := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hux.symm⟩
    have hA_card : A.card = δ - 1 := by
      rw [Finset.card_erase_of_mem hx, hdu]
    have hB_card : δ - 1 ≤ B.card := by
      rw [Finset.card_erase_of_mem hu_Nx]
      have hNx : δ ≤ Nx.card := hδ_ge x
      omega
    have hAB_sub : A ∪ B ⊆ (Finset.univ.erase u).erase x := by
      intro z hz
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      rcases Finset.mem_union.mp hz with hzA | hzB
      · exact ⟨(Finset.mem_erase.mp hzA).1, (Finset.mem_filter.mp (Finset.mem_erase.mp hzA).2).2.ne.symm⟩
      · exact ⟨(Finset.mem_filter.mp (Finset.mem_erase.mp hzB).2).2.ne.symm, (Finset.mem_erase.mp hzB).1⟩
    have hunion_le : (A ∪ B).card ≤ n - 2 := by
      have hle := Finset.card_le_card hAB_sub
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hux.ne.symm, Finset.mem_univ _⟩),
          Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin] at hle
      omega
    have hinter_eq : A ∩ B = N.filter (G.Adj x) := by
      ext z
      simp only [A, B, Nx, Finset.mem_inter, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro ⟨⟨_, hzN⟩, ⟨_, hxz⟩⟩
        exact ⟨hzN, hxz⟩
      · intro ⟨hzN, hxz⟩
        exact ⟨⟨hxz.ne.symm, hzN⟩, ⟨(Finset.mem_filter.mp hzN).2.ne.symm, hxz⟩⟩
    have hpie := Finset.card_union_add_card_inter A B
    rw [hinter_eq] at hpie
    omega
  -- If `δ ≤ n - ((δ + 2) / 3)` fails, then `|N \ I| ≤ 2 * δ - n`, forcing `N_H(x1) = N \ I = N_H(x2)`!
  refine ⟨hle_n3, ?_⟩
  by_contra hge
  have hR_le : (N \ I).card ≤ 2 * δ - n := by
    rw [Finset.card_sdiff_of_subset hI_sub, hdu]
    omega
  obtain ⟨x1, hx1, x2, hx2, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < I.card)
  have hx1N : x1 ∈ N := hI_sub hx1
  have hx2N : x2 ∈ N := hI_sub hx2
  have hsub1 : N.filter (G.Adj x1) ⊆ N \ I := fun z hz =>
    Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hz).1,
      fun hzI => hI_ind x1 hx1 z hzI (Finset.mem_filter.mp hz).2⟩
  have hsub2 : N.filter (G.Adj x2) ⊆ N \ I := fun z hz =>
    Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hz).1,
      fun hzI => hI_ind x2 hx2 z hzI (Finset.mem_filter.mp hz).2⟩
  have heq2 : N.filter (G.Adj x2) = N \ I :=
    Finset.eq_of_subset_of_card_le hsub2 (hR_le.trans (hcommon_ge x2 hx2N))
  apply k6_no_common_nbr_subset G hnot5 hdbl
    (Finset.mem_filter.mp hx1N).2 (Finset.mem_filter.mp hx2N).2.ne.symm hne.symm
  intro z huz hx1z
  have hzR : z ∈ N \ I := hsub1 (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, huz⟩, hx1z⟩)
  rw [← heq2] at hzR
  exact (Finset.mem_filter.mp hzR).2

/-- **Corollary**: For `n = 13` or `n = 14`, every non-apex `k = 6` double-critical graph has
minimum degree `δ ∈ {8, 9}` (given `δ ≥ 8`). -/
theorem k6_min_deg_le_nine_of_n_le_14 {n δ : ℕ} (hn : n ≤ 14) (G : SimpleGraph (Fin n))
    (hnot5 : ¬ G.Colorable 5)
    (hcrit : ∀ v : Fin n, (G.induce ({v}ᶜ : Set (Fin n))).Colorable 5)
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable 4)
    (hδ_ge : ∀ v : Fin n, δ ≤ (Finset.univ.filter (G.Adj v)).card)
    {u : Fin n} (hdu : (Finset.univ.filter (G.Adj u)).card = δ)
    (hδ_pos : 4 ≤ δ)
    (hnu : ∃ w : Fin n, w ≠ u ∧ ¬ G.Adj u w) :
    δ ≤ 9 := by
  have ⟨_, hlt⟩ := k6_min_deg_upper G hnot5 hcrit hdbl hδ_ge hdu hδ_pos hnu
  omega

end Erdos628K6MinDegWindow
