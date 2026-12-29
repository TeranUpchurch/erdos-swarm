import Mathlib

-- Standalone structural lemma for the Erdős 628 double-critical k = 5 branch:
-- If a vertex u has degree 6, then G[N(u)] is 3-regular, non-bipartite, and contains a triangle
-- (hence uniquely isomorphic to the triangular prism K_3 □ K_2).

namespace Erdos628Deg6Prism

open SimpleGraph
open scoped Classical

/-- Key 3-line obstruction: inside `N(u)`, no vertex `x` can have its neighborhood contained in
the neighborhood of a distinct non-adjacent vertex `y`. -/
theorem no_nbr_subset {n : ℕ} (G : SimpleGraph (Fin n))
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable 3)
    (hcommon : ∀ {a b : Fin n}, G.Adj a b →
      ∀ c : (G.induce ({a, b} : Set (Fin n))ᶜ).Coloring (Fin 3),
        ∀ col : Fin 3, ∃ z : Fin n, ∃ (hz : z ∈ ({a, b} : Set (Fin n))ᶜ),
          G.Adj a z ∧ G.Adj b z ∧ c ⟨z, hz⟩ = col)
    {u x y : Fin n} (hux : G.Adj u x) (huy : G.Adj u y) (hxy : x ≠ y)
    (hsub : ∀ z : Fin n, G.Adj u z → G.Adj x z → G.Adj y z) :
    False := by
  obtain ⟨c⟩ := hdbl hux
  have hyT : y ∈ ({u, x} : Set (Fin n))ᶜ := by simp [huy.ne.symm, hxy.symm]
  obtain ⟨z, hzT, huz, hxz, hcz⟩ := hcommon hux c (c ⟨y, hyT⟩)
  exact c.valid (show G.Adj y z from hsub z huz hxz) hcz.symm

/-- Every vertex in `N(u)` has at least `3` neighbors in `N(u)`. -/
private lemma nbr_deg_ge_three {n : ℕ} (G : SimpleGraph (Fin n))
    (hcard3 : ∀ {a b : Fin n}, G.Adj a b →
      3 ≤ (Finset.univ.filter (fun z : Fin n => G.Adj a z ∧ G.Adj b z)).card)
    {u v : Fin n} (huv : G.Adj u v) :
    3 ≤ ((Finset.univ.filter (G.Adj u)).filter (G.Adj v)).card := by
  have heq : (Finset.univ.filter (G.Adj u)).filter (G.Adj v) =
      Finset.univ.filter (fun z : Fin n => G.Adj u z ∧ G.Adj v z) := by
    ext z; simp
  rw [heq]
  exact hcard3 huv

/-- A degree-`6` vertex `u` cannot have a neighbor `v` of degree `4` in `G[N(u)]`. -/
lemma deg_nbr_ne_four {n : ℕ} (G : SimpleGraph (Fin n))
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable 3)
    (hcommon : ∀ {a b : Fin n}, G.Adj a b →
      ∀ c : (G.induce ({a, b} : Set (Fin n))ᶜ).Coloring (Fin 3),
        ∀ col : Fin 3, ∃ z : Fin n, ∃ (hz : z ∈ ({a, b} : Set (Fin n))ᶜ),
          G.Adj a z ∧ G.Adj b z ∧ c ⟨z, hz⟩ = col)
    {u v : Fin n} (hdu : (Finset.univ.filter (G.Adj u)).card = 6)
    (huv : G.Adj u v)
    (hdv : ((Finset.univ.filter (G.Adj u)).filter (G.Adj v)).card = 4) :
    False := by
  let N : Finset (Fin n) := Finset.univ.filter (G.Adj u)
  let Nv : Finset (Fin n) := N.filter (G.Adj v)
  have hvN : v ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩
  have hvNv : v ∉ Nv := by simp [Nv]
  have hsub : insert v Nv ⊆ N := Finset.insert_subset hvN (Finset.filter_subset _ _)
  have hcard_sdiff : (N \ insert v Nv).card = 1 := by
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_insert_of_notMem hvNv]
    change N.card - (Nv.card + 1) = 1
    omega
  obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < (N \ insert v Nv).card)
  have hwN : w ∈ N := (Finset.mem_sdiff.mp hw).1
  have hwnot : w ∉ insert v Nv := (Finset.mem_sdiff.mp hw).2
  have hwu : G.Adj u w := (Finset.mem_filter.mp hwN).2
  have hwv : w ≠ v := fun h => hwnot (by simp [h])
  have hwnadj : ¬ G.Adj v w := fun h => hwnot (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hwN, h⟩))
  have hN_eq : N = insert w (insert v Nv) := by
    have hsub' : insert w (insert v Nv) ⊆ N := Finset.insert_subset hwN hsub
    apply Finset.eq_of_subset_of_card_le hsub'
    rw [Finset.card_insert_of_notMem hwnot, Finset.card_insert_of_notMem hvNv]
    change N.card ≤ Nv.card + 1 + 1
    omega
  apply no_nbr_subset G hdbl hcommon hwu huv hwv
  intro z huz hwz
  have hzN : z ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huz⟩
  rw [hN_eq] at hzN
  simp only [Finset.mem_insert] at hzN
  rcases hzN with rfl | rfl | hzNv
  · exact absurd rfl hwz.ne
  · exact absurd hwz.symm hwnadj
  · exact (Finset.mem_filter.mp hzNv).2

/-- A degree-`6` vertex `u` cannot have a neighbor `v` of degree `5` in `G[N(u)]`. -/
lemma deg_nbr_ne_five {n : ℕ} (G : SimpleGraph (Fin n))
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable 3)
    (hcommon : ∀ {a b : Fin n}, G.Adj a b →
      ∀ c : (G.induce ({a, b} : Set (Fin n))ᶜ).Coloring (Fin 3),
        ∀ col : Fin 3, ∃ z : Fin n, ∃ (hz : z ∈ ({a, b} : Set (Fin n))ᶜ),
          G.Adj a z ∧ G.Adj b z ∧ c ⟨z, hz⟩ = col)
    (hcard3 : ∀ {a b : Fin n}, G.Adj a b →
      3 ≤ (Finset.univ.filter (fun z : Fin n => G.Adj a z ∧ G.Adj b z)).card)
    (hbip : ∀ {a b : Fin n}, G.Adj a b →
      (G.induce {z : Fin n | G.Adj a z ∧ G.Adj b z}).Colorable 2)
    {u v : Fin n} (hdu : (Finset.univ.filter (G.Adj u)).card = 6)
    (huv : G.Adj u v)
    (hdv : ((Finset.univ.filter (G.Adj u)).filter (G.Adj v)).card = 5) :
    False := by
  let N : Finset (Fin n) := Finset.univ.filter (G.Adj u)
  let Nv : Finset (Fin n) := N.filter (G.Adj v)
  have hvN : v ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩
  have hvNv : v ∉ Nv := by simp [Nv]
  have hN_eq : N = insert v Nv := by
    have hsub : insert v Nv ⊆ N := Finset.insert_subset hvN (Finset.filter_subset _ _)
    apply Finset.eq_of_subset_of_card_le hsub
    rw [Finset.card_insert_of_notMem hvNv]
    change N.card ≤ Nv.card + 1
    omega
  obtain ⟨c⟩ := hbip huv
  let P0 : Finset (Fin n) := Nv.filter (fun z =>
    ∃ hz : G.Adj u z ∧ G.Adj v z, c ⟨z, hz⟩ = 0)
  let P1 : Finset (Fin n) := Nv.filter (fun z =>
    ∃ hz : G.Adj u z ∧ G.Adj v z, c ⟨z, hz⟩ = 1)
  have hdisj : Disjoint P0 P1 := by
    apply Finset.disjoint_left.mpr
    intro z h0 h1
    obtain ⟨hz0, hc0⟩ := (Finset.mem_filter.mp h0).2
    obtain ⟨hz1, hc1⟩ := (Finset.mem_filter.mp h1).2
    have he : (0 : Fin 2) = 1 := hc0.symm.trans hc1
    omega
  have hunion : P0 ∪ P1 = Nv := by
    ext z
    simp only [Finset.mem_union, P0, P1, Finset.mem_filter]
    constructor
    · rintro (⟨hz, _⟩ | ⟨hz, _⟩) <;> exact hz
    · intro hz
      have hz' : G.Adj u z ∧ G.Adj v z :=
        ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).2, (Finset.mem_filter.mp hz).2⟩
      fin_cases h : c ⟨z, hz'⟩
      · exact Or.inl ⟨hz, hz', h⟩
      · exact Or.inr ⟨hz, hz', h⟩
  have hsum : P0.card + P1.card = 5 := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
    exact hdv
  have hP0_ind : ∀ x ∈ P0, ∀ y ∈ P0, ¬ G.Adj x y := by
    intro x hx y hy hxy
    obtain ⟨hx', hcx⟩ := (Finset.mem_filter.mp hx).2
    obtain ⟨hy', hcy⟩ := (Finset.mem_filter.mp hy).2
    exact c.valid hxy (hcx.trans hcy.symm)
  have hP1_ind : ∀ x ∈ P1, ∀ y ∈ P1, ¬ G.Adj x y := by
    intro x hx y hy hxy
    obtain ⟨hx', hcx⟩ := (Finset.mem_filter.mp hx).2
    obtain ⟨hy', hcy⟩ := (Finset.mem_filter.mp hy).2
    exact c.valid hxy (hcx.trans hcy.symm)
  -- Swap labels so `A` is the part of size ≤ 2 and `B` is the part of size ≥ 3.
  obtain ⟨A, B, hAB_disj, hAB_union, hA_le, hB_ge, hA_ind, hB_ind⟩ :
      ∃ A B : Finset (Fin n), Disjoint A B ∧ A ∪ B = Nv ∧ A.card ≤ 2 ∧ 3 ≤ B.card ∧
        (∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y) ∧ (∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y) := by
    by_cases h0 : P0.card ≤ 2
    · exact ⟨P0, P1, hdisj, hunion, h0, by omega, hP0_ind, hP1_ind⟩
    · exact ⟨P1, P0, hdisj.symm, by rwa [Finset.union_comm], by omega, by omega, hP1_ind, hP0_ind⟩
  have hB_nbr_A : ∀ b ∈ B, N.filter (G.Adj b) ⊆ insert v A := by
    intro b hb z hz
    have hzN : z ∈ N := (Finset.mem_filter.mp hz).1
    have hbz : G.Adj b z := (Finset.mem_filter.mp hz).2
    rw [hN_eq, ← hAB_union] at hzN
    simp only [Finset.mem_insert, Finset.mem_union] at hzN
    rcases hzN with rfl | hzA | hzB
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem hzA
    · exact absurd hbz (hB_ind b hb z hzB)
  have hB_nbr_eq : ∀ b ∈ B, N.filter (G.Adj b) = insert v A := by
    intro b hb
    have hbN : b ∈ N := (Finset.mem_filter.mp (hAB_union ▸ Finset.mem_union_right A hb)).1
    have hge3 : 3 ≤ (N.filter (G.Adj b)).card :=
      nbr_deg_ge_three G hcard3 (Finset.mem_filter.mp hbN).2
    have hle : (insert v A).card ≤ 3 := by
      calc (insert v A).card ≤ A.card + 1 := Finset.card_insert_le v A
        _ ≤ 3 := by omega
    apply Finset.eq_of_subset_of_card_le (hB_nbr_A b hb)
    omega
  obtain ⟨b1, hb1, b2, hb2, hbne⟩ := Finset.one_lt_card.mp (by omega : 1 < B.card)
  have hb1N : b1 ∈ N := (Finset.mem_filter.mp (hAB_union ▸ Finset.mem_union_right A hb1)).1
  have hb2N : b2 ∈ N := (Finset.mem_filter.mp (hAB_union ▸ Finset.mem_union_right A hb2)).1
  apply no_nbr_subset G hdbl hcommon (Finset.mem_filter.mp hb1N).2 (Finset.mem_filter.mp hb2N).2 hbne
  intro z huz hb1z
  have hz1 : z ∈ N.filter (G.Adj b1) := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, huz⟩, hb1z⟩
  rw [hB_nbr_eq b1 hb1, ← hB_nbr_eq b2 hb2] at hz1
  exact (Finset.mem_filter.mp hz1).2

/-- **Main Theorem 1**: For any vertex `u` with `deg(u) = 6`, `G[N(u)]` is `3`-regular. -/
theorem deg_six_nbr_regular_three {n : ℕ} (G : SimpleGraph (Fin n))
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable 3)
    (hcommon : ∀ {a b : Fin n}, G.Adj a b →
      ∀ c : (G.induce ({a, b} : Set (Fin n))ᶜ).Coloring (Fin 3),
        ∀ col : Fin 3, ∃ z : Fin n, ∃ (hz : z ∈ ({a, b} : Set (Fin n))ᶜ),
          G.Adj a z ∧ G.Adj b z ∧ c ⟨z, hz⟩ = col)
    (hcard3 : ∀ {a b : Fin n}, G.Adj a b →
      3 ≤ (Finset.univ.filter (fun z : Fin n => G.Adj a z ∧ G.Adj b z)).card)
    (hbip : ∀ {a b : Fin n}, G.Adj a b →
      (G.induce {z : Fin n | G.Adj a z ∧ G.Adj b z}).Colorable 2)
    {u : Fin n} (hdu : (Finset.univ.filter (G.Adj u)).card = 6)
    {v : Fin n} (huv : G.Adj u v) :
    ((Finset.univ.filter (G.Adj u)).filter (G.Adj v)).card = 3 := by
  let N : Finset (Fin n) := Finset.univ.filter (G.Adj u)
  let Nv : Finset (Fin n) := N.filter (G.Adj v)
  have hge3 : 3 ≤ Nv.card := nbr_deg_ge_three G hcard3 huv
  have hvN : v ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩
  have hvNv : v ∉ Nv := by simp [Nv]
  have hle5 : Nv.card ≤ 5 := by
    have hsub : insert v Nv ⊆ N := Finset.insert_subset hvN (Finset.filter_subset _ _)
    have hle := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hvNv] at hle
    change Nv.card + 1 ≤ N.card at hle
    omega
  by_contra hne3
  rcases (show Nv.card = 4 ∨ Nv.card = 5 by omega) with h4 | h5
  · exact deg_nbr_ne_four G hdbl hcommon hdu huv h4
  · exact deg_nbr_ne_five G hdbl hcommon hcard3 hbip hdu huv h5

/-- **Main Theorem 2**: For any vertex `u` with `deg(u) = 6`, `G[N(u)]` is not bipartite. -/
theorem deg_six_nbr_not_bipartite {n : ℕ} (G : SimpleGraph (Fin n))
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable 3)
    (hcommon : ∀ {a b : Fin n}, G.Adj a b →
      ∀ c : (G.induce ({a, b} : Set (Fin n))ᶜ).Coloring (Fin 3),
        ∀ col : Fin 3, ∃ z : Fin n, ∃ (hz : z ∈ ({a, b} : Set (Fin n))ᶜ),
          G.Adj a z ∧ G.Adj b z ∧ c ⟨z, hz⟩ = col)
    (hcard3 : ∀ {a b : Fin n}, G.Adj a b →
      3 ≤ (Finset.univ.filter (fun z : Fin n => G.Adj a z ∧ G.Adj b z)).card)
    (hbip : ∀ {a b : Fin n}, G.Adj a b →
      (G.induce {z : Fin n | G.Adj a z ∧ G.Adj b z}).Colorable 2)
    {u : Fin n} (hdu : (Finset.univ.filter (G.Adj u)).card = 6) :
    ¬ (G.induce {z : Fin n | G.Adj u z}).Colorable 2 := by
  intro ⟨c⟩
  let N : Finset (Fin n) := Finset.univ.filter (G.Adj u)
  let P0 : Finset (Fin n) := N.filter (fun z => ∃ hz : G.Adj u z, c ⟨z, hz⟩ = 0)
  let P1 : Finset (Fin n) := N.filter (fun z => ∃ hz : G.Adj u z, c ⟨z, hz⟩ = 1)
  have hdisj : Disjoint P0 P1 := by
    apply Finset.disjoint_left.mpr
    intro z h0 h1
    obtain ⟨_, hc0⟩ := (Finset.mem_filter.mp h0).2
    obtain ⟨_, hc1⟩ := (Finset.mem_filter.mp h1).2
    have he : (0 : Fin 2) = 1 := hc0.symm.trans hc1
    omega
  have hunion : P0 ∪ P1 = N := by
    ext z
    simp only [Finset.mem_union, P0, P1, Finset.mem_filter]
    constructor
    · rintro (⟨hz, _⟩ | ⟨hz, _⟩) <;> exact hz
    · intro hz
      have hz' : G.Adj u z := (Finset.mem_filter.mp hz).2
      fin_cases h : c ⟨z, hz'⟩
      · exact Or.inl ⟨hz, hz', h⟩
      · exact Or.inr ⟨hz, hz', h⟩
  have hsum : P0.card + P1.card = 6 := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
    exact hdu
  have hP0_sub : ∀ x ∈ P0, N.filter (G.Adj x) ⊆ P1 := by
    intro x hx z hz
    have hzN : z ∈ N := (Finset.mem_filter.mp hz).1
    have hxz : G.Adj x z := (Finset.mem_filter.mp hz).2
    rw [← hunion] at hzN
    rcases Finset.mem_union.mp hzN with h0 | h1
    · obtain ⟨_, hcx⟩ := (Finset.mem_filter.mp hx).2
      obtain ⟨_, hcz⟩ := (Finset.mem_filter.mp h0).2
      exact absurd (hcx.trans hcz.symm) (c.valid hxz)
    · exact h1
  have hP1_sub : ∀ x ∈ P1, N.filter (G.Adj x) ⊆ P0 := by
    intro x hx z hz
    have hzN : z ∈ N := (Finset.mem_filter.mp hz).1
    have hxz : G.Adj x z := (Finset.mem_filter.mp hz).2
    rw [← hunion] at hzN
    rcases Finset.mem_union.mp hzN with h0 | h1
    · exact h0
    · obtain ⟨_, hcx⟩ := (Finset.mem_filter.mp hx).2
      obtain ⟨_, hcz⟩ := (Finset.mem_filter.mp h1).2
      exact absurd (hcx.trans hcz.symm) (c.valid hxz)
  have hP0_card3 : P0.card = 3 := by
    have hle : 3 ≤ P0.card → 3 ≤ P1.card → P0.card = 3 := by omega
    by_cases h0 : P0.Nonempty
    · obtain ⟨x, hx⟩ := h0
      have hxN : x ∈ N := (Finset.mem_filter.mp hx).1
      have h1_ge : 3 ≤ P1.card :=
        (nbr_deg_ge_three G hcard3 (Finset.mem_filter.mp hxN).2).trans
          (Finset.card_le_card (hP0_sub x hx))
      have h1_ne : P1.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨y, hy⟩ := h1_ne
      have hyN : y ∈ N := (Finset.mem_filter.mp hy).1
      have h0_ge : 3 ≤ P0.card :=
        (nbr_deg_ge_three G hcard3 (Finset.mem_filter.mp hyN).2).trans
          (Finset.card_le_card (hP1_sub y hy))
      omega
    · have h1_ne : P1.Nonempty := by
        apply Finset.card_pos.mp
        have : P0.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp h0)
        omega
      obtain ⟨y, hy⟩ := h1_ne
      have hyN : y ∈ N := (Finset.mem_filter.mp hy).1
      have h0_ge : 3 ≤ P0.card :=
        (nbr_deg_ge_three G hcard3 (Finset.mem_filter.mp hyN).2).trans
          (Finset.card_le_card (hP1_sub y hy))
      have : P0.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp h0)
      omega
  have hP1_card3 : P1.card = 3 := by omega
  obtain ⟨a1, ha1, a2, ha2, hane⟩ := Finset.one_lt_card.mp (by omega : 1 < P0.card)
  have ha1N : a1 ∈ N := (Finset.mem_filter.mp ha1).1
  have ha2N : a2 ∈ N := (Finset.mem_filter.mp ha2).1
  have ha1_eq : N.filter (G.Adj a1) = P1 := by
    apply Finset.eq_of_subset_of_card_le (hP0_sub a1 ha1)
    have hreg := deg_six_nbr_regular_three G hdbl hcommon hcard3 hbip hdu (Finset.mem_filter.mp ha1N).2
    omega
  have ha2_eq : N.filter (G.Adj a2) = P1 := by
    apply Finset.eq_of_subset_of_card_le (hP0_sub a2 ha2)
    have hreg := deg_six_nbr_regular_three G hdbl hcommon hcard3 hbip hdu (Finset.mem_filter.mp ha2N).2
    omega
  apply no_nbr_subset G hdbl hcommon (Finset.mem_filter.mp ha1N).2 (Finset.mem_filter.mp ha2N).2 hane
  intro z huz ha1z
  have hz1 : z ∈ N.filter (G.Adj a1) :=
    Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, huz⟩, ha1z⟩
  rw [ha1_eq, ← ha2_eq] at hz1
  exact (Finset.mem_filter.mp hz1).2

/-- **Main Theorem 3**: For any vertex `u` with `deg(u) = 6`, `G[N(u)]` contains a triangle. -/
theorem deg_six_nbr_contains_triangle {n : ℕ} (G : SimpleGraph (Fin n))
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable 3)
    (hcommon : ∀ {a b : Fin n}, G.Adj a b →
      ∀ c : (G.induce ({a, b} : Set (Fin n))ᶜ).Coloring (Fin 3),
        ∀ col : Fin 3, ∃ z : Fin n, ∃ (hz : z ∈ ({a, b} : Set (Fin n))ᶜ),
          G.Adj a z ∧ G.Adj b z ∧ c ⟨z, hz⟩ = col)
    (hcard3 : ∀ {a b : Fin n}, G.Adj a b →
      3 ≤ (Finset.univ.filter (fun z : Fin n => G.Adj a z ∧ G.Adj b z)).card)
    (hbip : ∀ {a b : Fin n}, G.Adj a b →
      (G.induce {z : Fin n | G.Adj a z ∧ G.Adj b z}).Colorable 2)
    {u : Fin n} (hdu : (Finset.univ.filter (G.Adj u)).card = 6) :
    ∃ a b c : Fin n, G.Adj u a ∧ G.Adj u b ∧ G.Adj u c ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj a c := by
  by_contra hnot_tri
  push Not at hnot_tri
  let N : Finset (Fin n) := Finset.univ.filter (G.Adj u)
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < N.card)
  have hua : G.Adj u a := (Finset.mem_filter.mp ha).2
  let B : Finset (Fin n) := N.filter (G.Adj a)
  let A : Finset (Fin n) := N \ B
  have hB_card : B.card = 3 := deg_six_nbr_regular_three G hdbl hcommon hcard3 hbip hdu hua
  have hB_sub : B ⊆ N := Finset.filter_subset _ _
  have hA_card : A.card = 3 := by
    rw [Finset.card_sdiff_of_subset hB_sub]
    change N.card - B.card = 3
    omega
  have hB_ind : ∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y := by
    intro x hx y hy hxy
    exact hnot_tri a x y hua (Finset.mem_filter.mp (hB_sub hx)).2
      (Finset.mem_filter.mp (hB_sub hy)).2 (Finset.mem_filter.mp hx).2
      hxy (Finset.mem_filter.mp hy).2
  have hB_nbr_eq : ∀ b ∈ B, N.filter (G.Adj b) = A := by
    intro b hb
    have hsub : N.filter (G.Adj b) ⊆ A := by
      intro z hz
      have hzN : z ∈ N := (Finset.mem_filter.mp hz).1
      have hbz : G.Adj b z := (Finset.mem_filter.mp hz).2
      refine Finset.mem_sdiff.mpr ⟨hzN, fun hzB => hB_ind b hb z hzB hbz⟩
    have hbN : b ∈ N := hB_sub hb
    have hreg := deg_six_nbr_regular_three G hdbl hcommon hcard3 hbip hdu (Finset.mem_filter.mp hbN).2
    apply Finset.eq_of_subset_of_card_le hsub
    omega
  have hA_ind : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y := by
    intro x hx y hy hxy
    obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
    have hbx : G.Adj b x := (Finset.mem_filter.mp (hB_nbr_eq b hb ▸ hx)).2
    have hby : G.Adj b y := (Finset.mem_filter.mp (hB_nbr_eq b hb ▸ hy)).2
    exact hnot_tri b x y (Finset.mem_filter.mp (hB_sub hb)).2
      (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).2
      (Finset.mem_filter.mp (Finset.mem_sdiff.mp hy).1).2
      hbx hxy hby
  apply deg_six_nbr_not_bipartite G hdbl hcommon hcard3 hbip hdu
  refine ⟨Coloring.mk (fun z => if z.1 ∈ A then (0 : Fin 2) else 1) ?_⟩
  intro x y hxy
  have hxN : x.1 ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩
  have hyN : y.1 ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩
  by_cases hxA : x.1 ∈ A
  · by_cases hyA : y.1 ∈ A
    · exact absurd hxy (hA_ind x.1 hxA y.1 hyA)
    · simp [hxA, hyA]
  · by_cases hyA : y.1 ∈ A
    · simp [hxA, hyA]
    · have hxB : x.1 ∈ B := by
        by_contra hxB; exact hxA (Finset.mem_sdiff.mpr ⟨hxN, hxB⟩)
      have hyB : y.1 ∈ B := by
        by_contra hyB; exact hyA (Finset.mem_sdiff.mpr ⟨hyN, hyB⟩)
      exact absurd hxy (hB_ind x.1 hxB y.1 hyB)

/-- **Combined theorem**: For any vertex `u` with `deg(u) = 6`, `G[N(u)]` is `3`-regular,
non-bipartite, and contains a triangle (hence uniquely isomorphic to `K_3 □ K_2`). -/
theorem deg_six_nbr_is_prism {n : ℕ} (G : SimpleGraph (Fin n))
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable 3)
    (hcommon : ∀ {a b : Fin n}, G.Adj a b →
      ∀ c : (G.induce ({a, b} : Set (Fin n))ᶜ).Coloring (Fin 3),
        ∀ col : Fin 3, ∃ z : Fin n, ∃ (hz : z ∈ ({a, b} : Set (Fin n))ᶜ),
          G.Adj a z ∧ G.Adj b z ∧ c ⟨z, hz⟩ = col)
    (hcard3 : ∀ {a b : Fin n}, G.Adj a b →
      3 ≤ (Finset.univ.filter (fun z : Fin n => G.Adj a z ∧ G.Adj b z)).card)
    (hbip : ∀ {a b : Fin n}, G.Adj a b →
      (G.induce {z : Fin n | G.Adj a z ∧ G.Adj b z}).Colorable 2)
    {u : Fin n} (hdu : (Finset.univ.filter (G.Adj u)).card = 6) :
    (∀ v : Fin n, G.Adj u v → ((Finset.univ.filter (G.Adj u)).filter (G.Adj v)).card = 3) ∧
    (¬ (G.induce {z : Fin n | G.Adj u z}).Colorable 2) ∧
    (∃ a b c : Fin n, G.Adj u a ∧ G.Adj u b ∧ G.Adj u c ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj a c) :=
  ⟨fun _ huv => deg_six_nbr_regular_three G hdbl hcommon hcard3 hbip hdu huv,
   deg_six_nbr_not_bipartite G hdbl hcommon hcard3 hbip hdu,
   deg_six_nbr_contains_triangle G hdbl hcommon hcard3 hbip hdu⟩

/-- **Main Theorem 4**: In a double-critical `k = 5` graph, no vertex has degree `6`!
Because `G[N(u)]` is `3`-regular on `6` vertices and contains a triangle `T = {a, b, c}`,
the complement `T' = N(u) \ T` is also a triangle, so `insert u T'` is a `K_4` in `G - a - b`,
contradicting `(G - a - b).Colorable 3`. -/
theorem deg_ne_six {n : ℕ} (G : SimpleGraph (Fin n))
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable 3)
    (hcommon : ∀ {a b : Fin n}, G.Adj a b →
      ∀ c : (G.induce ({a, b} : Set (Fin n))ᶜ).Coloring (Fin 3),
        ∀ col : Fin 3, ∃ z : Fin n, ∃ (hz : z ∈ ({a, b} : Set (Fin n))ᶜ),
          G.Adj a z ∧ G.Adj b z ∧ c ⟨z, hz⟩ = col)
    (hcard3 : ∀ {a b : Fin n}, G.Adj a b →
      3 ≤ (Finset.univ.filter (fun z : Fin n => G.Adj a z ∧ G.Adj b z)).card)
    (hbip : ∀ {a b : Fin n}, G.Adj a b →
      (G.induce {z : Fin n | G.Adj a z ∧ G.Adj b z}).Colorable 2)
    (u : Fin n) :
    (Finset.univ.filter (G.Adj u)).card ≠ 6 := by
  intro hdu
  obtain ⟨hreg, _, a1, a2, a3, hua1, hua2, hua3, ha12, ha23, ha13⟩ :=
    deg_six_nbr_is_prism G hdbl hcommon hcard3 hbip hdu
  let N : Finset (Fin n) := Finset.univ.filter (G.Adj u)
  let T : Finset (Fin n) := {a1, a2, a3}
  have hT_sub : T ⊆ N := by
    intro x hx
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hua1⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hua2⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hua3⟩
  have hT_card : T.card = 3 := by
    simp [T, ha12.ne, ha13.ne, ha23.ne]
  let T' : Finset (Fin n) := N \ T
  have hT'_card : T'.card = 3 := by
    rw [Finset.card_sdiff_of_subset hT_sub, hT_card]
    change N.card - 3 = 3
    omega
  -- Every vertex in T has exactly 1 neighbor in T' (since it has degree 3 in N and 2 in T).
  have hdeg_T_to_T' : ∀ a ∈ T, (T'.filter (G.Adj a)).card = 1 := by
    intro a ha
    have haN : a ∈ N := hT_sub ha
    have hdeg3 : (N.filter (G.Adj a)).card = 3 := hreg a (Finset.mem_filter.mp haN).2
    have hT_nbr : (T.filter (G.Adj a)).card = 2 := by
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl
      · have : T.filter (G.Adj a1) = {a2, a3} := by
          ext x; simp [T]; constructor
          · rintro ⟨rfl | rfl | rfl, h⟩
            · exact absurd rfl h.ne
            · exact Or.inl rfl
            · exact Or.inr rfl
          · rintro (rfl | rfl)
            · exact ⟨Or.inr (Or.inl rfl), ha12⟩
            · exact ⟨Or.inr (Or.inr rfl), ha13⟩
        rw [this]; simp [ha23.ne]
      · have : T.filter (G.Adj a2) = {a1, a3} := by
          ext x; simp [T]; constructor
          · rintro ⟨rfl | rfl | rfl, h⟩
            · exact Or.inl rfl
            · exact absurd rfl h.ne
            · exact Or.inr rfl
          · rintro (rfl | rfl)
            · exact ⟨Or.inl rfl, ha12.symm⟩
            · exact ⟨Or.inr (Or.inr rfl), ha23⟩
        rw [this]; simp [ha13.ne]
      · have : T.filter (G.Adj a3) = {a1, a2} := by
          ext x; simp [T]; constructor
          · rintro ⟨rfl | rfl | rfl, h⟩
            · exact Or.inl rfl
            · exact Or.inr rfl
            · exact absurd rfl h.ne
          · rintro (rfl | rfl)
            · exact ⟨Or.inl rfl, ha13.symm⟩
            · exact ⟨Or.inr (Or.inl rfl), ha23.symm⟩
        rw [this]; simp [ha12.ne]
    have hdisj : Disjoint (T.filter (G.Adj a)) (T'.filter (G.Adj a)) :=
      Finset.disjoint_left.mpr fun x hx1 hx2 =>
        (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx2).1).2 (Finset.mem_filter.mp hx1).1
    have hunion : T.filter (G.Adj a) ∪ T'.filter (G.Adj a) = N.filter (G.Adj a) := by
      ext x
      simp only [Finset.mem_union, Finset.mem_filter, T', Finset.mem_sdiff]
      constructor
      · rintro (⟨hxT, hax⟩ | ⟨⟨hxN, _⟩, hax⟩)
        · exact ⟨hT_sub hxT, hax⟩
        · exact ⟨hxN, hax⟩
      · rintro ⟨hxN, hax⟩
        by_cases hxT : x ∈ T
        · exact Or.inl ⟨hxT, hax⟩
        · exact Or.inr ⟨⟨hxN, hxT⟩, hax⟩
    have hsum : (T.filter (G.Adj a)).card + (T'.filter (G.Adj a)).card = (N.filter (G.Adj a)).card := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    omega
  -- Every vertex in T' has at least 1 neighbor in T (since it has degree 3 in N and ≤ 2 in T').
  have hdeg_T'_to_T_ge1 : ∀ b ∈ T', 1 ≤ (T.filter (G.Adj b)).card := by
    intro b hb
    have hbN : b ∈ N := (Finset.mem_sdiff.mp hb).1
    have hdeg3 : (N.filter (G.Adj b)).card = 3 := hreg b (Finset.mem_filter.mp hbN).2
    have hT'_le2 : (T'.filter (G.Adj b)).card ≤ 2 := by
      have hsub : T'.filter (G.Adj b) ⊆ T'.erase b := by
        intro x hx
        exact Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hx).2.ne.symm, (Finset.mem_filter.mp hx).1⟩
      calc (T'.filter (G.Adj b)).card ≤ (T'.erase b).card := Finset.card_le_card hsub
        _ = T'.card - 1 := Finset.card_erase_of_mem hb
        _ = 2 := by omega
    have hdisj : Disjoint (T.filter (G.Adj b)) (T'.filter (G.Adj b)) :=
      Finset.disjoint_left.mpr fun x hx1 hx2 =>
        (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx2).1).2 (Finset.mem_filter.mp hx1).1
    have hunion : T.filter (G.Adj b) ∪ T'.filter (G.Adj b) = N.filter (G.Adj b) := by
      ext x
      simp only [Finset.mem_union, Finset.mem_filter, T', Finset.mem_sdiff]
      constructor
      · rintro (⟨hxT, hbx⟩ | ⟨⟨hxN, _⟩, hbx⟩)
        · exact ⟨hT_sub hxT, hbx⟩
        · exact ⟨hxN, hbx⟩
      · rintro ⟨hxN, hbx⟩
        by_cases hxT : x ∈ T
        · exact Or.inl ⟨hxT, hbx⟩
        · exact Or.inr ⟨⟨hxN, hxT⟩, hbx⟩
    have hsum : (T.filter (G.Adj b)).card + (T'.filter (G.Adj b)).card = (N.filter (G.Adj b)).card := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    omega
  -- Double-counting edges between T and T' gives ∑_{b ∈ T'} |N(b) ∩ T| = 3.
  have hsum_eq3 : ∑ b ∈ T', (T.filter (G.Adj b)).card = 3 := by
    have hdc : ∑ b ∈ T', (T.filter (G.Adj b)).card = ∑ a ∈ T, (T'.filter (G.Adj a)).card := by
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro a _
      apply Finset.sum_congr rfl; intro b _
      simp [G.adj_comm]
    rw [hdc]
    calc ∑ a ∈ T, (T'.filter (G.Adj a)).card = ∑ _a ∈ T, 1 := Finset.sum_congr rfl hdeg_T_to_T'
      _ = T.card := by simp
      _ = 3 := hT_card
  -- Hence every b ∈ T' has exactly 1 neighbor in T, and thus exactly 2 neighbors in T' (a triangle!).
  have hdeg_T'_in_T'_eq2 : ∀ b ∈ T', (T'.filter (G.Adj b)).card = 2 := by
    intro b hb
    have hle1 : (T.filter (G.Adj b)).card = 1 := by
      by_contra hne
      have hge2 : 2 ≤ (T.filter (G.Adj b)).card := by have := hdeg_T'_to_T_ge1 b hb; omega
      have hrest : T'.card - 1 ≤ ∑ x ∈ T'.erase b, (T.filter (G.Adj x)).card := by
        calc T'.card - 1 = (T'.erase b).card := (Finset.card_erase_of_mem hb).symm
          _ = ∑ _x ∈ T'.erase b, 1 := by simp
          _ ≤ ∑ x ∈ T'.erase b, (T.filter (G.Adj x)).card :=
            Finset.sum_le_sum fun x hx => hdeg_T'_to_T_ge1 x (Finset.mem_erase.mp hx).2
      have hsplit := Finset.add_sum_erase T' (fun x => (T.filter (G.Adj x)).card) hb
      omega
    have hbN : b ∈ N := (Finset.mem_sdiff.mp hb).1
    have hdeg3 : (N.filter (G.Adj b)).card = 3 := hreg b (Finset.mem_filter.mp hbN).2
    have hdisj : Disjoint (T.filter (G.Adj b)) (T'.filter (G.Adj b)) :=
      Finset.disjoint_left.mpr fun x hx1 hx2 =>
        (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx2).1).2 (Finset.mem_filter.mp hx1).1
    have hunion : T.filter (G.Adj b) ∪ T'.filter (G.Adj b) = N.filter (G.Adj b) := by
      ext x
      simp only [Finset.mem_union, Finset.mem_filter, T', Finset.mem_sdiff]
      constructor
      · rintro (⟨hxT, hbx⟩ | ⟨⟨hxN, _⟩, hbx⟩)
        · exact ⟨hT_sub hxT, hbx⟩
        · exact ⟨hxN, hbx⟩
      · rintro ⟨hxN, hbx⟩
        by_cases hxT : x ∈ T
        · exact Or.inl ⟨hxT, hbx⟩
        · exact Or.inr ⟨⟨hxN, hxT⟩, hbx⟩
    have hsum : (T.filter (G.Adj b)).card + (T'.filter (G.Adj b)).card = (N.filter (G.Adj b)).card := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    omega
  -- Therefore T' is a clique of size 3 (every distinct pair in T' is adjacent).
  have hT'_clique : ∀ x ∈ T', ∀ y ∈ T', x ≠ y → G.Adj x y := by
    intro x hx y hy hxy
    have heq : T'.filter (G.Adj x) = T'.erase x := by
      apply Finset.eq_of_subset_of_card_le
      · intro z hz
        exact Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hz).2.ne.symm, (Finset.mem_filter.mp hz).1⟩
      · rw [Finset.card_erase_of_mem hx, hdeg_T'_in_T'_eq2 x hx]
        omega
    have hy' : y ∈ T'.filter (G.Adj x) := by
      rw [heq]; exact Finset.mem_erase.mpr ⟨hxy.symm, hy⟩
    exact (Finset.mem_filter.mp hy').2
  -- Extract the 3 distinct vertices of T' and show {u, b1, b2, b3} is a K_4 in G - a1 - a2.
  obtain ⟨b1, b2, b3, hb12, hb13, hb23, hT'_eq⟩ := Finset.card_eq_three.mp hT'_card
  have hb1 : b1 ∈ T' := by simp [hT'_eq]
  have hb2 : b2 ∈ T' := by simp [hT'_eq]
  have hb3 : b3 ∈ T' := by simp [hT'_eq]
  have hmem_compl : ∀ x ∈ T', x ∈ ({a1, a2} : Set (Fin n))ᶜ := by
    intro x hx hxa
    have hxnot := (Finset.mem_sdiff.mp hx).2
    rcases hxa with rfl | rfl
    · exact hxnot (by simp [T])
    · exact hxnot (by simp [T])
  have hu_compl : u ∈ ({a1, a2} : Set (Fin n))ᶜ := by simp [hua1.ne, hua2.ne]
  have hub1 : G.Adj u b1 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hb1).1).2
  have hub2 : G.Adj u b2 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hb2).1).2
  have hub3 : G.Adj u b3 := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hb3).1).2
  have hadj12 : G.Adj b1 b2 := hT'_clique b1 hb1 b2 hb2 hb12
  have hadj13 : G.Adj b1 b3 := hT'_clique b1 hb1 b3 hb3 hb13
  have hadj23 : G.Adj b2 b3 := hT'_clique b2 hb2 b3 hb3 hb23
  obtain ⟨c⟩ := hdbl ha12
  have h01 : (c ⟨u, hu_compl⟩).val ≠ (c ⟨b1, hmem_compl b1 hb1⟩).val := fun h => c.valid hub1 (Fin.ext h)
  have h02 : (c ⟨u, hu_compl⟩).val ≠ (c ⟨b2, hmem_compl b2 hb2⟩).val := fun h => c.valid hub2 (Fin.ext h)
  have h03 : (c ⟨u, hu_compl⟩).val ≠ (c ⟨b3, hmem_compl b3 hb3⟩).val := fun h => c.valid hub3 (Fin.ext h)
  have h12 : (c ⟨b1, hmem_compl b1 hb1⟩).val ≠ (c ⟨b2, hmem_compl b2 hb2⟩).val := fun h => c.valid hadj12 (Fin.ext h)
  have h13 : (c ⟨b1, hmem_compl b1 hb1⟩).val ≠ (c ⟨b3, hmem_compl b3 hb3⟩).val := fun h => c.valid hadj13 (Fin.ext h)
  have h23 : (c ⟨b2, hmem_compl b2 hb2⟩).val ≠ (c ⟨b3, hmem_compl b3 hb3⟩).val := fun h => c.valid hadj23 (Fin.ext h)
  omega

/-- **Corollary**: Every vertex in a `k = 5` double-critical graph has degree at least `7`. -/
theorem min_deg_ge_seven {n : ℕ} (G : SimpleGraph (Fin n))
    (hdeg6 : ∀ u : Fin n, 6 ≤ (Finset.univ.filter (G.Adj u)).card)
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable 3)
    (hcommon : ∀ {a b : Fin n}, G.Adj a b →
      ∀ c : (G.induce ({a, b} : Set (Fin n))ᶜ).Coloring (Fin 3),
        ∀ col : Fin 3, ∃ z : Fin n, ∃ (hz : z ∈ ({a, b} : Set (Fin n))ᶜ),
          G.Adj a z ∧ G.Adj b z ∧ c ⟨z, hz⟩ = col)
    (hcard3 : ∀ {a b : Fin n}, G.Adj a b →
      3 ≤ (Finset.univ.filter (fun z : Fin n => G.Adj a z ∧ G.Adj b z)).card)
    (hbip : ∀ {a b : Fin n}, G.Adj a b →
      (G.induce {z : Fin n | G.Adj a z ∧ G.Adj b z}).Colorable 2)
    (u : Fin n) :
    7 ≤ (Finset.univ.filter (G.Adj u)).card := by
  have h6 := hdeg6 u
  have hne := deg_ne_six G hdbl hcommon hcard3 hbip u
  omega

end Erdos628Deg6Prism
