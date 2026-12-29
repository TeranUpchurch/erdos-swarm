import Mathlib

/-!
# Erdős Problem #628 — `(b + 1)`-Critical Double-Critical Edges & Split-Extension Obstruction

General all-`n` structural theorems connecting Erdős–Lovász Tihany counterexamples for `(a, b)`
(especially `(3, 5)` at `ω = 4`) directly to double-critical edges in `(b + 1)`-critical subgraphs:

1. **`tihany_3_b_triangle_critical`** (All `b ≥ 2`, all `n`):
   In any `(3, b)`-counterexample `G`, removing ANY triangle `{x, u, v}` leaves a
   `(b - 1)`-colorable graph (`(G - {x, u, v}).Colorable (b - 1)`).
2. **`tihany_bp1_critical_triangle_forces_dc_edge`** (All `b ≥ 2`, all `n`):
   For ANY vertex subset `H` (in particular any `(b + 1)`-critical subgraph `H ⊆ G`),
   every edge `uv ∈ E(H)` that lies in a triangle with ANY vertex `x ∉ H` is a
   **double-critical edge of `H`**: `(G.induce (H \ {u, v})).Colorable (b - 1)`!
   (At `(3, 5)`, `H` is `6`-critical and every `H`-edge forming a triangle with `G - H`
   drops `χ(H)` from `6` to `4`!)
3. **`tihany_general_ab_split_extension_tight`** (All `a, b ≥ 2`, all `n`):
   In any `(a, b)`-counterexample `G`, for ANY `H ⊆ V(G)` and ANY `(a, b - 1)`-split
   `A ⊔ B ⊆ H` (`¬ G[A].Colorable (a - 1)` and `¬ G[B].Colorable (b - 2)`),
   adding the ENTIRE complement `V \ H` to `B` does NOT raise its chromatic number:
   `G[B ∪ (V \ H)]` is STILL `(b - 1)`-colorable (and not `(b - 2)`-colorable, so
   exact `χ(B ∪ (V \ H)) = b - 1`)!
4. **`tihany_3_b_K4_minus_one_colorable`** (All `b ≥ 2`, all `n`):
   For every `4`-clique `Q` in a `(3, b)`-counterexample and every `v ∈ Q`,
   `(G - (Q \ {v})).Colorable (b - 1)`.

Pure-math, standard Lean 4 axioms only.
-/

open SimpleGraph Finset
open scoped Classical

namespace Erdos628TihanyBp1DCEdge

/-- A triangle `{x, u, v}` is not `2`-colorable (`χ(K_3) ≥ 3`). -/
private lemma triangle_not_two_colorable {n : ℕ} (G : SimpleGraph (Fin n))
    {x u v : Fin n} (huv : G.Adj u v) (hxu : G.Adj x u) (hxv : G.Adj x v) :
    ¬ (G.induce ({x, u, v} : Set (Fin n))).Colorable 2 := by
  rintro ⟨c⟩
  have hx : x ∈ ({x, u, v} : Set (Fin n)) := by simp
  have hu : u ∈ ({x, u, v} : Set (Fin n)) := by simp
  have hv : v ∈ ({x, u, v} : Set (Fin n)) := by simp
  have h1 : c ⟨x, hx⟩ ≠ c ⟨u, hu⟩ :=
    c.valid (show (G.induce ({x, u, v} : Set (Fin n))).Adj ⟨x, hx⟩ ⟨u, hu⟩ from hxu)
  have h2 : c ⟨x, hx⟩ ≠ c ⟨v, hv⟩ :=
    c.valid (show (G.induce ({x, u, v} : Set (Fin n))).Adj ⟨x, hx⟩ ⟨v, hv⟩ from hxv)
  have h3 : c ⟨u, hu⟩ ≠ c ⟨v, hv⟩ :=
    c.valid (show (G.induce ({x, u, v} : Set (Fin n))).Adj ⟨u, hu⟩ ⟨v, hv⟩ from huv)
  have hx_lt := (c ⟨x, hx⟩).isLt
  have hu_lt := (c ⟨u, hu⟩).isLt
  have hv_lt := (c ⟨v, hv⟩).isLt
  have h1v : (c ⟨x, hx⟩).val ≠ (c ⟨u, hu⟩).val := fun h => h1 (Fin.ext h)
  have h2v : (c ⟨x, hx⟩).val ≠ (c ⟨v, hv⟩).val := fun h => h2 (Fin.ext h)
  have h3v : (c ⟨u, hu⟩).val ≠ (c ⟨v, hv⟩).val := fun h => h3 (Fin.ext h)
  omega

/-- Monotonicity of `Colorable` under subset inclusion of induced subgraphs. -/
private lemma colorable_induce_mono {n k : ℕ} (G : SimpleGraph (Fin n))
    {S T : Set (Fin n)} (hST : S ⊆ T) (hcol : (G.induce T).Colorable k) :
    (G.induce S).Colorable k := by
  obtain ⟨c⟩ := hcol
  refine ⟨Coloring.mk (fun v => c ⟨v.1, hST v.2⟩) ?_⟩
  intro p q hpq
  exact c.valid (show (G.induce T).Adj ⟨p.1, hST p.2⟩ ⟨q.1, hST q.2⟩ from hpq)

/-- **Theorem 1 (`tihany_3_b_triangle_critical`)**:
In ANY `(3, b)`-counterexample `G` (all `b ≥ 2`, all `n ∈ ℕ`), removing ANY triangle `{x, u, v}`
leaves a `(b - 1)`-colorable graph! -/
theorem tihany_3_b_triangle_critical {n b : ℕ} (G : SimpleGraph (Fin n))
    (hno_split : ∀ S T : Set (Fin n), Disjoint S T →
      ¬ (G.induce S).Colorable 2 → (G.induce T).Colorable (b - 1))
    {x u v : Fin n} (huv : G.Adj u v) (hxu : G.Adj x u) (hxv : G.Adj x v) :
    (G.induce ({x, u, v} : Set (Fin n))ᶜ).Colorable (b - 1) :=
  hno_split {x, u, v} {x, u, v}ᶜ disjoint_compl_right (triangle_not_two_colorable G huv hxu hxv)

/-- **Theorem 2 (`tihany_bp1_critical_triangle_forces_dc_edge`)**:
In ANY `(3, b)`-counterexample `G` (all `b ≥ 2`, all `n ∈ ℕ`), for ANY vertex set `H`
(in particular any `(b + 1)`-critical subgraph `H`), every edge `uv ∈ E(H)` forming a triangle
with ANY vertex `x ∉ H` is a **double-critical edge of `H`**:
  `(G.induce (H \ {u, v})).Colorable (b - 1)`! -/
theorem tihany_bp1_critical_triangle_forces_dc_edge {n b : ℕ} (G : SimpleGraph (Fin n))
    (hno_split : ∀ S T : Set (Fin n), Disjoint S T →
      ¬ (G.induce S).Colorable 2 → (G.induce T).Colorable (b - 1))
    (H : Set (Fin n)) {x u v : Fin n} (hxH : x ∉ H)
    (huv : G.Adj u v) (hxu : G.Adj x u) (hxv : G.Adj x v) :
    (G.induce (H \ {u, v})).Colorable (b - 1) := by
  have hcol := tihany_3_b_triangle_critical G hno_split huv hxu hxv
  refine colorable_induce_mono G ?_ hcol
  intro z ⟨hzH, hzuv⟩
  simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  rintro (rfl | rfl | rfl)
  · exact hxH hzH
  · exact hzuv (by simp)
  · exact hzuv (by simp)

/-- **Theorem 3 (`tihany_general_ab_split_extension_tight`)**:
In ANY `(a, b)`-counterexample `G` (all `a, b ≥ 2`, all `n ∈ ℕ`), for ANY `H ⊆ V(G)` and
ANY disjoint `A, B ⊆ H` with `χ(G[A]) ≥ a` and `χ(G[B]) ≥ b - 1`,
extending `B` by the ENTIRE complement `Hᶜ` preserves exact chromatic number `b - 1`:
  `(G.induce (B ∪ Hᶜ)).Colorable (b - 1) ∧ ¬ (G.induce (B ∪ Hᶜ)).Colorable (b - 2)`! -/
theorem tihany_general_ab_split_extension_tight {n a b : ℕ} (G : SimpleGraph (Fin n))
    (hno_split : ∀ S T : Set (Fin n), Disjoint S T →
      ¬ (G.induce S).Colorable (a - 1) → (G.induce T).Colorable (b - 1))
    (H A B : Set (Fin n)) (hAH : A ⊆ H) (hdisjAB : Disjoint A B)
    (hchiA : ¬ (G.induce A).Colorable (a - 1))
    (hchiB : ¬ (G.induce B).Colorable (b - 2)) :
    (G.induce (B ∪ Hᶜ)).Colorable (b - 1) ∧ ¬ (G.induce (B ∪ Hᶜ)).Colorable (b - 2) := by
  constructor
  · refine hno_split A (B ∪ Hᶜ) ?_ hchiA
    rw [Set.disjoint_left]
    intro z hzA hzBH
    rcases hzBH with hzB | hzHc
    · exact Set.disjoint_left.mp hdisjAB hzA hzB
    · exact hzHc (hAH hzA)
  · intro hcol
    exact hchiB (colorable_induce_mono G Set.subset_union_left hcol)

/-- **Theorem 4 (`tihany_3_b_K4_minus_one_colorable`)**:
In ANY `(3, b)`-counterexample `G` (all `b ≥ 2`, all `n ∈ ℕ`), for EVERY `4`-clique `Q`
and EVERY `v ∈ Q`, removing `Q \ {v}` leaves a `(b - 1)`-colorable graph! -/
theorem tihany_3_b_K4_minus_one_colorable {n b : ℕ} (G : SimpleGraph (Fin n))
    (hno_split : ∀ S T : Set (Fin n), Disjoint S T →
      ¬ (G.induce S).Colorable 2 → (G.induce T).Colorable (b - 1))
    (Q : Finset (Fin n)) (hQ : G.IsClique (Q : Set (Fin n))) (hQcard : Q.card = 4)
    {v : Fin n} (hvQ : v ∈ Q) :
    (G.induce ((Q.erase v : Finset (Fin n)) : Set (Fin n))ᶜ).Colorable (b - 1) := by
  have hcard3 : (Q.erase v).card = 3 := by rw [Finset.card_erase_of_mem hvQ, hQcard]
  obtain ⟨x, y, z, hxy, hxz, hyz, hEq⟩ := Finset.card_eq_three.mp hcard3
  have hxQ : x ∈ Q := Finset.mem_of_mem_erase (by rw [hEq]; simp)
  have hyQ : y ∈ Q := Finset.mem_of_mem_erase (by rw [hEq]; simp)
  have hzQ : z ∈ Q := Finset.mem_of_mem_erase (by rw [hEq]; simp)
  have hcol := tihany_3_b_triangle_critical G hno_split (hQ hyQ hzQ hyz) (hQ hxQ hyQ hxy) (hQ hxQ hzQ hxz)
  refine colorable_induce_mono G ?_ hcol
  intro w hw
  simp only [Set.mem_compl_iff, Finset.mem_coe, hEq, Finset.mem_insert, Finset.mem_singleton] at hw ⊢
  simpa using hw

end Erdos628TihanyBp1DCEdge
