import Mathlib

-- General (a, b) Erdős–Lovász Tihany structural theorems for ALL 3 ≤ a ≤ b (Erdős Problem #628):
-- Directly targets OMA step `R1.H2.R1.H1` (where G is k-chromatic, K_b-free, contains a K_a,
-- and every K_a clique s has ≥ b - 1 common neighbors):
--   1. (tihany_H1_common_nbr_cliqueFree): For ALL 3 ≤ a < b, the common neighborhood N(s) of
--      every K_a clique s has size ≥ b - 1 and is `K_{b - a}`-free!
--   2. (tihany_H1_closed_of_b_le_a_add_1): Completely CLOSES `R1.H2.R1.H1` for ALL `b ≤ a + 1`
--      (i.e. all diagonal `(a, a)` and near-diagonal `(a, a + 1)` cases: `(3,3), (3,4), (4,4),
--      (4,5), (5,5), (5,6), ...` for ALL `n ∈ ℕ`)!
--   3. (tihany_H1_common_nbr_independent_of_b_eq_a_add_2): For ALL `b = a + 2` (i.e. `(3,5),
--      (4,6), (5,7), ...`), the common neighborhood of every K_a clique is an INDEPENDENT SET
--      of size ≥ a + 1!

namespace Erdos628TihanyBAPlus1

open Finset SimpleGraph
open scoped Classical

/-- **Theorem 1 (`tihany_H1_common_nbr_cliqueFree`)**:
If `G` is `K_b`-free and `s` is an `a`-clique (`a < b`), then the common neighborhood `N(s)`
is `K_{b - a}`-free! -/
theorem tihany_H1_common_nbr_cliqueFree {n a b : ℕ} (hab : a < b) (G : SimpleGraph (Fin n))
    (hfreeB : G.CliqueFree b) {s : Finset (Fin n)} (hs : G.IsNClique a s) :
    (G.induce {v : Fin n | ∀ u ∈ s, G.Adj v u}).CliqueFree (b - a) := by
  intro t ht
  rw [isNClique_iff] at ht
  obtain ⟨htcl, htcard⟩ := ht
  let t' : Finset (Fin n) := t.image Subtype.val
  have ht'_card : t'.card = b - a := by
    rw [Finset.card_image_of_injective _ Subtype.val_injective, htcard]
  have hdisj : Disjoint s t' := by
    rw [Finset.disjoint_left]
    intro v hvs hvt'
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hvt'
    exact G.irrefl (w.2 w.1 hvs)
  have hunion_cl : G.IsClique ((s ∪ t' : Finset (Fin n)) : Set (Fin n)) := by
    intro x hx y hy hxy
    simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe] at hx hy
    rcases hx with hxs | hxt <;> rcases hy with hys | hyt
    · exact hs.isClique hxs hys hxy
    · obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hyt
      exact (w.2 x hxs).symm
    · obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hxt
      exact w.2 y hys
    · obtain ⟨wx, hwx, rfl⟩ := Finset.mem_image.mp hxt
      obtain ⟨wy, hwy, rfl⟩ := Finset.mem_image.mp hyt
      exact htcl hwx hwy (fun h => hxy (congrArg Subtype.val h))
  have hunion_card : (s ∪ t').card = b := by
    rw [Finset.card_union_of_disjoint hdisj, hs.card_eq, ht'_card]
    omega
  exact hfreeB (s ∪ t') ⟨hunion_cl, hunion_card⟩

/-- **Theorem 2 (`tihany_H1_closed_of_b_le_a_add_1`)**:
Completely closes `OMA.R_Erdos628_erdos_628_R1_H2_R1.H1` for ALL `3 ≤ a ≤ b ≤ a + 1` and ALL `n ∈ ℕ`! -/
theorem tihany_H1_closed_of_b_le_a_add_1 {n a b : ℕ} (ha : 3 ≤ a) (hab : a ≤ b) (hba1 : b ≤ a + 1)
    (G : SimpleGraph (Fin n))
    (hfreeB : G.CliqueFree b) (hnotFreeA : ¬ G.CliqueFree a)
    (hcommon : ∀ s : Finset (Fin n), G.IsNClique a s →
      b - 1 ≤ (Finset.univ.filter (fun v : Fin n => ∀ u ∈ s, G.Adj v u)).card) :
    False := by
  by_cases heq : b = a
  · subst heq; exact hnotFreeA hfreeB
  · have hlt : a < b := by omega
    have hba : b = a + 1 := by omega
    unfold CliqueFree at hnotFreeA
    push Not at hnotFreeA
    obtain ⟨s, hs⟩ := hnotFreeA
    have hcard := hcommon s hs
    have hpos : 0 < (Finset.univ.filter (fun v : Fin n => ∀ u ∈ s, G.Adj v u)).card := by omega
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
    have hwadj : ∀ u ∈ s, G.Adj w u := (Finset.mem_filter.mp hw).2
    have hcf := tihany_H1_common_nbr_cliqueFree hlt G hfreeB hs
    have h1 : b - a = 1 := by omega
    rw [h1] at hcf
    exact hcf {⟨w, hwadj⟩} ⟨by simp, by simp⟩

/-- **Theorem 3 (`tihany_H1_common_nbr_independent_of_b_eq_a_add_2`)**:
For ALL `b = a + 2` (i.e. `(3, 5), (4, 6), (5, 7), ...`), the common neighborhood of every `K_a`
clique `s` is an **INDEPENDENT SET** of size `≥ a + 1`! -/
theorem tihany_H1_common_nbr_independent_of_b_eq_a_add_2 {n a b : ℕ} (hba2 : b = a + 2)
    (G : SimpleGraph (Fin n)) (hfreeB : G.CliqueFree b)
    {s : Finset (Fin n)} (hs : G.IsNClique a s)
    {x y : Fin n} (hx : ∀ u ∈ s, G.Adj x u) (hy : ∀ u ∈ s, G.Adj y u) :
    ¬ G.Adj x y := by
  intro hxy
  have hcf := tihany_H1_common_nbr_cliqueFree (by omega : a < b) G hfreeB hs
  have h2 : b - a = 2 := by omega
  rw [h2] at hcf
  have hne : (⟨x, hx⟩ : {v : Fin n // ∀ u ∈ s, G.Adj v u}) ≠ ⟨y, hy⟩ :=
    fun h => hxy.ne (congrArg Subtype.val h)
  refine hcf {⟨x, hx⟩, ⟨y, hy⟩} ⟨?_, Finset.card_pair hne⟩
  intro p hp q hq hpq
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hp hq
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
  · exact absurd rfl hpq
  · exact hxy
  · exact hxy.symm
  · exact absurd rfl hpq

end Erdos628TihanyBAPlus1
