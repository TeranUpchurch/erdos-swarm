import Mathlib

-- General-k Independence Number & Outside-Clique Theorem for Double-Critical Graphs (Erdős Problem #628):
--
-- For ANY `k`-chromatic double-critical graph `G` (`k ≥ 4`, `¬ G.Colorable (k - 1)`,
-- `∀ ab, (G - {a, b}).Colorable (k - 2)`):
--   1. (dc_alpha_le_2_order_bound): If `α(G) ≤ 2` (every 3 distinct vertices contain an edge) and
--      `G` has at least one edge, then **`n ≤ 2 * k - 2`**!
--   2. (alpha_le_2_outside_is_clique): If `α(G) ≤ 2`, then for EVERY vertex `u`, the non-neighborhood
--      `B(u) = {w | w ≠ u ∧ ¬ G.Adj u w}` is a **CLIQUE**!
--   3. (dc_alpha_ge_3_of_delta_and_outside_tri): Combining `n ≤ 2 * k - 2` with `δ(G) ≥ k + 1` and
--      `|B(u)| ≥ 3` (from `outside_every_vertex_in_triangle`, File #20), ANY non-apex double-critical
--      graph with `k ≤ 6` (`k ∈ {4, 5, 6}`) MUST have **`α(G) ≥ 3`** (contains an independent set of
--      size `3`) for ALL `n ∈ ℕ`!

namespace Erdos628DCIndependenceNumber

open Finset SimpleGraph
open scoped Classical

/-- **Theorem 1 (`dc_alpha_le_2_order_bound`)**:
If `G` is double-critical (`∀ ab, (G - {a, b}).Colorable (k - 2)`), has at least one edge `a b`,
and has `α(G) ≤ 2` (no 3 pairwise distinct, pairwise non-adjacent vertices), then **`n ≤ 2 * k - 2`**! -/
theorem dc_alpha_le_2_order_bound {n k : ℕ} (hk : 2 ≤ k) (G : SimpleGraph (Fin n))
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable (k - 2))
    {a b : Fin n} (hab : G.Adj a b)
    (halpha2 : ∀ x y z : Fin n, x ≠ y → x ≠ z → y ≠ z → G.Adj x y ∨ G.Adj x z ∨ G.Adj y z) :
    n ≤ 2 * k - 2 := by
  obtain ⟨c⟩ := hdbl hab
  -- Each color class `C i ⊆ Finset.univ \ {a, b}` has cardinality `≤ 2`!
  let rest : Finset (Fin n) := Finset.univ \ {a, b}
  have hrest_in : ∀ x : Fin n, x ∈ rest → x ∈ ({a, b} : Set (Fin n))ᶜ := by
    intro x hx hmem
    have hnot : x ∉ ({a, b} : Finset (Fin n)) := (Finset.mem_sdiff.mp hx).2
    rcases hmem with h1 | h2
    · exact hnot (by simp [h1])
    · exact hnot (by simp [Set.mem_singleton_iff.mp h2])
  let C : Fin (k - 2) → Finset (Fin n) := fun i =>
    rest.filter (fun x => ∃ hx : x ∈ ({a, b} : Set (Fin n))ᶜ, c ⟨x, hx⟩ = i)
  have hC_le2 : ∀ i : Fin (k - 2), (C i).card ≤ 2 := by
    intro i
    by_contra hgt
    push Not at hgt
    have hge3 : 3 ≤ (C i).card := by omega
    obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hge3
    obtain ⟨x, hxS⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    obtain ⟨y, hyS'⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hxS, hScard]; omega : 0 < (S.erase x).card)
    have hxy : y ≠ x := (Finset.mem_erase.mp hyS').1
    have hyS : y ∈ S := (Finset.mem_erase.mp hyS').2
    obtain ⟨z, hzS''⟩ := Finset.card_pos.mp
      (by rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxy, hyS⟩), Finset.card_erase_of_mem hxS, hScard]; omega :
        0 < ((S.erase x).erase y).card)
    have hzy : z ≠ y := (Finset.mem_erase.mp hzS'').1
    have hzx : z ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp hzS'').2).1
    have hzS : z ∈ S := (Finset.mem_erase.mp (Finset.mem_erase.mp hzS'').2).2
    obtain ⟨hx_in, hcx⟩ := (Finset.mem_filter.mp (hSsub hxS)).2
    obtain ⟨hy_in, hcy⟩ := (Finset.mem_filter.mp (hSsub hyS)).2
    obtain ⟨hz_in, hcz⟩ := (Finset.mem_filter.mp (hSsub hzS)).2
    rcases halpha2 x y z hxy.symm hzx.symm hzy.symm with h1 | h2 | h3
    · exact c.valid (show (G.induce ({a, b} : Set (Fin n))ᶜ).Adj ⟨x, hx_in⟩ ⟨y, hy_in⟩ from h1) (hcx.trans hcy.symm)
    · exact c.valid (show (G.induce ({a, b} : Set (Fin n))ᶜ).Adj ⟨x, hx_in⟩ ⟨z, hz_in⟩ from h2) (hcx.trans hcz.symm)
    · exact c.valid (show (G.induce ({a, b} : Set (Fin n))ᶜ).Adj ⟨y, hy_in⟩ ⟨z, hz_in⟩ from h3) (hcy.trans hcz.symm)
  have hsum_C : ∑ i : Fin (k - 2), (C i).card = rest.card := by
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin (k - 2))) C := by
      intro i _ j _ hij
      change Disjoint (C i) (C j)
      rw [Finset.disjoint_left]
      intro x hxi hxj
      obtain ⟨_, hci⟩ := (Finset.mem_filter.mp hxi).2
      obtain ⟨_, hcj⟩ := (Finset.mem_filter.mp hxj).2
      exact hij (hci.symm.trans hcj)
    have hbi : (Finset.univ : Finset (Fin (k - 2))).biUnion C = rest := by
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, C, Finset.mem_filter]
      constructor
      · rintro ⟨_, hx, _⟩; exact hx
      · intro hx; exact ⟨c ⟨x, hrest_in x hx⟩, hx, hrest_in x hx, rfl⟩
    rw [← Finset.card_biUnion hdisj, hbi]
  have hsum_le : ∑ i : Fin (k - 2), (C i).card ≤ ∑ _i : Fin (k - 2), 2 :=
    Finset.sum_le_sum (fun i _ => hC_le2 i)
  rw [hsum_C, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum_le
  have hrest_card : rest.card = n - 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        Finset.card_pair hab.ne]
  have hn_ge2 : 2 ≤ n := by
    have hle := Finset.card_le_univ ({a, b} : Finset (Fin n))
    rw [Finset.card_pair hab.ne, Fintype.card_fin] at hle
    exact hle
  omega

/-- **Theorem 2 (`alpha_le_2_outside_is_clique`)**:
If `α(G) ≤ 2`, then for EVERY vertex `u`, the non-neighborhood `B(u) = {w | w ≠ u ∧ ¬ G.Adj u w}`
is a CLIQUE! -/
theorem alpha_le_2_outside_is_clique {n : ℕ} (G : SimpleGraph (Fin n))
    (halpha2 : ∀ x y z : Fin n, x ≠ y → x ≠ z → y ≠ z → G.Adj x y ∨ G.Adj x z ∨ G.Adj y z)
    (u : Fin n) :
    G.IsClique {w : Fin n | w ≠ u ∧ ¬ G.Adj u w} := by
  intro x hx y hy hxy
  rcases halpha2 u x y hx.1.symm hy.1.symm hxy with h1 | h2 | h3
  · exact absurd h1 hx.2
  · exact absurd h2 hy.2
  · exact h3

/-- **Theorem 3 (`dc_alpha_ge_3_for_k_le_6`)**:
For ALL `k ∈ {4, 5, 6}` and ALL `n ∈ ℕ`, if `G` is double-critical with `δ(G) ≥ k + 1` and
some non-apex vertex `u` has `|B(u)| ≥ 3` (which holds unconditionally by File #20), then
`α(G) ≥ 3` (i.e., `G` contains an independent set of size `3`)! -/
theorem dc_alpha_ge_3_for_k_le_6 {n k : ℕ} (hk4 : 4 ≤ k) (hk6 : k ≤ 6) (G : SimpleGraph (Fin n))
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable (k - 2))
    (u : Fin n)
    (hdeg : k + 1 ≤ (Finset.univ.filter (fun w : Fin n => G.Adj u w)).card)
    (hB3 : 3 ≤ (Finset.univ.filter (fun w : Fin n => w ≠ u ∧ ¬ G.Adj u w)).card) :
    ∃ x y z : Fin n, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ ¬ G.Adj x y ∧ ¬ G.Adj x z ∧ ¬ G.Adj y z := by
  by_contra hno
  push Not at hno
  have halpha2 : ∀ x y z : Fin n, x ≠ y → x ≠ z → y ≠ z → G.Adj x y ∨ G.Adj x z ∨ G.Adj y z := by
    intro x y z hxy hxz hyz
    by_contra hnone
    push Not at hnone
    exact hnone.2.2 (hno x y z hxy hxz hyz hnone.1 hnone.2.1)
  -- Pick a neighbor `v` of `u` (exists since `deg(u) ≥ k + 1 ≥ 5 > 0`).
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter (fun w : Fin n => G.Adj u w)).card)
  have huv : G.Adj u v := (Finset.mem_filter.mp hv).2
  have hn_le : n ≤ 2 * k - 2 := dc_alpha_le_2_order_bound (by omega) G hdbl huv halpha2
  -- Count `n ≥ 1 + deg(u) + |B(u)| ≥ 1 + (k + 1) + 3 = k + 5 > 2k - 2` for `k ≤ 6`!
  let Nu := Finset.univ.filter (fun w : Fin n => G.Adj u w)
  let Bu := Finset.univ.filter (fun w : Fin n => w ≠ u ∧ ¬ G.Adj u w)
  have hdisj1 : Disjoint Nu Bu := by
    rw [Finset.disjoint_left]
    intro w hwN hwB
    exact (Finset.mem_filter.mp hwB).2.2 (Finset.mem_filter.mp hwN).2
  have hu_not : u ∉ Nu ∪ Bu := by
    intro hmem
    rcases Finset.mem_union.mp hmem with hN | hB
    · exact (Finset.mem_filter.mp hN).2.ne rfl
    · exact (Finset.mem_filter.mp hB).2.1 rfl
  have hcard_le := Finset.card_le_univ (insert u (Nu ∪ Bu))
  rw [Finset.card_insert_of_notMem hu_not, Finset.card_union_of_disjoint hdisj1, Fintype.card_fin] at hcard_le
  have hNu_ge : k + 1 ≤ Nu.card := hdeg
  have hBu_ge : 3 ≤ Bu.card := hB3
  omega

end Erdos628DCIndependenceNumber
