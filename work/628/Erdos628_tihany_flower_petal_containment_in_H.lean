import Mathlib

/-!
# Erdős Problem #628 — General `(a, b)` Clique & Flower-Petal Containment in `b`-Chromatic Subgraphs
(ALL `a ≥ 2`, `b ≥ 2`, ALL `n ∈ ℕ`; targeting `(3, 5)` at `ω = 4`)

Let `G` be an `(a + b - 1)`-chromatic graph on `Fin n` with NO `(a, b)`-split, and
let `H : Finset (Fin n)` be ANY `b`-chromatic subset (`¬ G[H].Colorable (b - 1)`).

1. **`tihany_a_b_subgraphs_intersect`**: Every `a`-chromatic subset `A` and every
   `b`-chromatic subset `B` MUST intersect (`(A ∩ B).Nonempty`).
2. **`tihany_general_clique_hits_b_subgraph`**: Every `K_r` clique `Q` in `G` satisfies
   `r - (a - 1) ≤ (Q ∩ H).card` (since `G - H` is `(a - 1)`-colorable!).
3. **`tihany_omega_ap1_tight_clique_petals_in_H`**: If `Q` is a `K_{a+1}` clique meeting
   `G - H` in the maximum possible `a - 1` vertices (`(Q \ H).card = a - 1`), then for
   EVERY `v ∈ Q ∩ H`, the ENTIRE petal `S_v = {w | ∀ u ∈ Q, u ≠ v → G.Adj w u}` is
   contained in `H` (`S_v ⊆ H`)!
   *Proof (5 lines):* Any `w ∈ S_v` is adjacent to all `a - 1` vertices of `Q \ H` (a `K_{a-1}`
   in `G - H`), so `w ∉ H` would form a `K_a` inside the `(a - 1)`-colorable graph `G - H`!
   In particular, for `(3, 5)` at `ω = 4`, if `|Q ∩ H| = 2`, BOTH petals `S_v` (`v ∈ Q ∩ H`)
   lie completely inside `H`, giving `|H ∩ F(Q)| ≥ 8`!

Pure-math, general `(a, b)`, all-`n`, standard Lean 4 axioms only.
-/

open SimpleGraph Finset
open scoped Classical

namespace Erdos628TihanyFlowerInH

/-- **Theorem 1 (`tihany_a_b_subgraphs_intersect`)**:
In any graph with no `(a, b)`-split, every `a`-chromatic subset `A` and every
`b`-chromatic subset `B` must intersect! -/
theorem tihany_a_b_subgraphs_intersect {n a b : ℕ}
    (G : SimpleGraph (Fin n))
    (hno_split : ∀ S : Finset (Fin n),
      (G.induce {v : Fin n | v ∈ S}).Colorable (a - 1) ∨
      (G.induce {v : Fin n | v ∉ S}).Colorable (b - 1))
    (A B : Finset (Fin n))
    (hA : ¬ (G.induce {v : Fin n | v ∈ A}).Colorable (a - 1))
    (hB : ¬ (G.induce {v : Fin n | v ∈ B}).Colorable (b - 1)) :
    (A ∩ B).Nonempty := by
  by_contra hempty
  rw [Finset.not_nonempty_iff_eq_empty] at hempty
  rcases hno_split A with h1 | h2
  · exact hA h1
  · obtain ⟨c⟩ := h2
    apply hB
    refine ⟨Coloring.mk (fun x =>
      have hxA : x.1 ∉ A := fun h => Finset.notMem_empty x.1 (hempty ▸ Finset.mem_inter.mpr ⟨h, x.2⟩)
      c ⟨x.1, hxA⟩) ?_⟩
    intro x y hxy
    have hxA : x.1 ∉ A := fun h => Finset.notMem_empty x.1 (hempty ▸ Finset.mem_inter.mpr ⟨h, x.2⟩)
    have hyA : y.1 ∉ A := fun h => Finset.notMem_empty y.1 (hempty ▸ Finset.mem_inter.mpr ⟨h, y.2⟩)
    exact c.valid (show (G.induce {v : Fin n | v ∉ A}).Adj ⟨x.1, hxA⟩ ⟨y.1, hyA⟩ from hxy)

/-- Helper: `G - H` is `(a - 1)`-colorable whenever `¬ G[H].Colorable (b - 1)` and `G` has no `(a, b)`-split. -/
private lemma complement_colorable_am1 {n a b : ℕ}
    (G : SimpleGraph (Fin n))
    (hno_split : ∀ S : Finset (Fin n),
      (G.induce {v : Fin n | v ∈ S}).Colorable (a - 1) ∨
      (G.induce {v : Fin n | v ∉ S}).Colorable (b - 1))
    (H : Finset (Fin n))
    (hH : ¬ (G.induce {v : Fin n | v ∈ H}).Colorable (b - 1)) :
    (G.induce {v : Fin n | v ∉ H}).Colorable (a - 1) := by
  rcases hno_split Hᶜ with h1 | h2
  · obtain ⟨c⟩ := h1
    exact ⟨Coloring.mk (fun v => c ⟨v.1, Finset.mem_compl.mpr v.2⟩)
      (fun hxy => c.valid (show (G.induce {v : Fin n | v ∈ Hᶜ}).Adj _ _ from hxy))⟩
  · exfalso; apply hH; obtain ⟨c⟩ := h2
    exact ⟨Coloring.mk (fun v => c ⟨v.1, by simp⟩)
      (fun hxy => c.valid (show (G.induce {v : Fin n | v ∉ Hᶜ}).Adj _ _ from hxy))⟩

/-- **Theorem 2 (`tihany_general_clique_hits_b_subgraph`)**:
For ALL `a ≥ 2`, `b ≥ 2`, and ALL `r`, every `K_r` clique `Q` in a graph with no
`(a, b)`-split meets every `b`-chromatic subset `H` in at least `r - (a - 1)` vertices! -/
theorem tihany_general_clique_hits_b_subgraph {n a b r : ℕ}
    (G : SimpleGraph (Fin n))
    (hno_split : ∀ S : Finset (Fin n),
      (G.induce {v : Fin n | v ∈ S}).Colorable (a - 1) ∨
      (G.induce {v : Fin n | v ∉ S}).Colorable (b - 1))
    (H : Finset (Fin n))
    (hH : ¬ (G.induce {v : Fin n | v ∈ H}).Colorable (b - 1))
    (Q : Finset (Fin n)) (hQ : G.IsNClique r Q) :
    r - (a - 1) ≤ (Q ∩ H).card := by
  obtain ⟨c⟩ := complement_colorable_am1 G hno_split H hH
  have hQ_sdiff_le : (Q \ H).card ≤ a - 1 := by
    have hinj : Function.Injective (fun x : {v : Fin n // v ∈ Q \ H} =>
        c ⟨x.1, (Finset.mem_sdiff.mp x.2).2⟩) := by
      intro x y hxy; by_contra hne
      exact c.valid (show (G.induce {v : Fin n | v ∉ H}).Adj
        ⟨x.1, (Finset.mem_sdiff.mp x.2).2⟩ ⟨y.1, (Finset.mem_sdiff.mp y.2).2⟩ from
        hQ.isClique (Finset.mem_sdiff.mp x.2).1 (Finset.mem_sdiff.mp y.2).1
          (fun h => hne (Subtype.ext h))) hxy
    have hle := Fintype.card_le_of_injective _ hinj
    rw [Fintype.card_coe, Fintype.card_fin] at hle
    exact hle
  have hsplit := Finset.card_sdiff_add_card_inter Q H
  have hQr : Q.card = r := hQ.card_eq
  omega

/-- **Theorem 3 (`tihany_omega_ap1_tight_clique_petals_in_H`)**:
For ALL `a ≥ 2`, `b ≥ 2`, if `Q` is a `K_{a+1}` clique with `(Q \ H).card = a - 1`
(the maximum possible outside `H`), then for EVERY `v ∈ Q ∩ H`, the ENTIRE petal
`S_v = {w | ∀ u ∈ Q, u ≠ v → G.Adj w u}` is contained in `H` (`S_v ⊆ H`)! -/
theorem tihany_omega_ap1_tight_clique_petals_in_H {n a b : ℕ} (ha : 2 ≤ a)
    (G : SimpleGraph (Fin n))
    (hno_split : ∀ S : Finset (Fin n),
      (G.induce {v : Fin n | v ∈ S}).Colorable (a - 1) ∨
      (G.induce {v : Fin n | v ∉ S}).Colorable (b - 1))
    (H : Finset (Fin n))
    (hH : ¬ (G.induce {v : Fin n | v ∈ H}).Colorable (b - 1))
    (Q : Finset (Fin n)) (hQ : G.IsNClique (a + 1) Q)
    (htight : (Q \ H).card = a - 1)
    {v : Fin n} (hvQ : v ∈ Q) (hvH : v ∈ H)
    {w : Fin n} (hw_petal : ∀ u ∈ Q, u ≠ v → G.Adj w u) :
    w ∈ H := by
  by_contra hw_not_H
  obtain ⟨c⟩ := complement_colorable_am1 G hno_split H hH
  -- `insert w (Q \ H)` is a `K_a` clique completely inside `G - H`, contradicting `(a - 1)`-colorability!
  have hw_not_sdiff : w ∉ Q \ H := by
    intro hmem
    have hwQ : w ∈ Q := (Finset.mem_sdiff.mp hmem).1
    have hwv : w ≠ v := fun h => hw_not_H (h ▸ hvH)
    exact (hw_petal w hwQ hwv).ne rfl
  let K : Finset (Fin n) := insert w (Q \ H)
  have hK_card : K.card = a := by
    rw [Finset.card_insert_of_notMem hw_not_sdiff, htight]; omega
  have hK_out : ∀ x ∈ K, x ∉ H := by
    intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact hw_not_H
    · exact (Finset.mem_sdiff.mp hx').2
  have hK_clique : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → G.Adj x y := by
    intro x hx y hy hxy
    rcases Finset.mem_insert.mp hx with rfl | hx' <;> rcases Finset.mem_insert.mp hy with rfl | hy'
    · exact absurd rfl hxy
    · exact hw_petal y (Finset.mem_sdiff.mp hy').1 (fun h => (Finset.mem_sdiff.mp hy').2 (h ▸ hvH))
    · exact (hw_petal x (Finset.mem_sdiff.mp hx').1 (fun h => (Finset.mem_sdiff.mp hx').2 (h ▸ hvH))).symm
    · exact hQ.isClique (Finset.mem_sdiff.mp hx').1 (Finset.mem_sdiff.mp hy').1 hxy
  have hinj : Function.Injective (fun x : {z : Fin n // z ∈ K} => c ⟨x.1, hK_out x.1 x.2⟩) := by
    intro x y hxy; by_contra hne
    exact c.valid (show (G.induce {z : Fin n | z ∉ H}).Adj ⟨x.1, hK_out x.1 x.2⟩ ⟨y.1, hK_out y.1 y.2⟩ from
      hK_clique x.1 x.2 y.1 y.2 (fun h => hne (Subtype.ext h))) hxy
  have hle := Fintype.card_le_of_injective _ hinj
  rw [Fintype.card_coe, hK_card, Fintype.card_fin] at hle
  omega

end Erdos628TihanyFlowerInH
