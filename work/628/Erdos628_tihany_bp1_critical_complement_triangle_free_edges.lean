import Mathlib

/-!
# Erdős Problem #628 — General `(a, b)` `(b + 1)`-Critical Subgraph Complement Obstruction
(ALL `a ≥ 3`, `b ≥ 2`, ALL `n ∈ ℕ`; targeting `(3, 5)` at `ω = 4`)

Let `G` be an `(a + b - 1)`-chromatic graph on `Fin n` (`a ≥ 3, b ≥ 2`) with NO
`(a, b)`-split, and let `H : Finset (Fin n)` be ANY `(b + 1)`-chromatic subset
(`¬ G[H].Colorable b`) — for instance, any `(b + 1)`-critical subgraph `H ⊆ G - v`
(which exists for EVERY vertex `v : Fin n`!).

1. **`tihany_bp1_subgraph_union_single_col`**: For EVERY `u ∈ H`, `H \ {u}` is still
   not `(b - 1)`-colorable, so **`G[(G - H) ∪ {u}]` is `(a - 1)`-colorable**!
2. **`tihany_bp1_complement_no_common_nbr_of_Kam1`**: Consequently, **NO `K_{a-1}` clique
   `K ⊆ G - H` can have ANY common neighbor anywhere in the ENTIRE graph `G`**!
3. **`tihany_3_b_bp1_complement_edges_triangle_free`**: Specializing to `(3, b)` (`a = 3`,
   including `(3, 5)`!): **EVERY edge `x y` inside `G - H` lies in ZERO triangles of `G`**
   (`∀ z : Fin n, ¬ (G.Adj x z ∧ G.Adj y z)`)!
4. **`tihany_exists_bp1_critical_avoiding`**: In any non-`(a + b - 2)`-colorable graph
   (`a ≥ 3, b ≥ 2`), for EVERY vertex `v : Fin n`, there exists a `(b + 1)`-critical
   induced subgraph `H` with `v ∉ H`!

Pure-math, general `(a, b)`, all-`n`, standard Lean 4 axioms only.
-/

open SimpleGraph Finset
open scoped Classical

namespace Erdos628TihanyBp1CriticalComplement

/-- **Theorem 1 (`tihany_bp1_subgraph_union_single_col`)**:
If `G` has no `(a, b)`-split (`b ≥ 2`) and `H` is not `b`-colorable, then for EVERY
`u ∈ H`, the subgraph `G[(G - H) ∪ {u}]` is `(a - 1)`-colorable! -/
theorem tihany_bp1_subgraph_union_single_col {n a b : ℕ} (hb : 2 ≤ b)
    (G : SimpleGraph (Fin n))
    (hno_split : ∀ S : Finset (Fin n),
      (G.induce {v : Fin n | v ∈ S}).Colorable (a - 1) ∨
      (G.induce {v : Fin n | v ∉ S}).Colorable (b - 1))
    (H : Finset (Fin n))
    (hH_not_b : ¬ (G.induce {v : Fin n | v ∈ H}).Colorable b)
    (u : Fin n) :
    (G.induce {v : Fin n | v ∉ H ∨ v = u}).Colorable (a - 1) := by
  -- First, H.erase u is NOT (b - 1)-colorable (otherwise adding color b - 1 on u gives a b-coloring of H!)
  have hHerase_not : ¬ (G.induce {v : Fin n | v ∈ H.erase u}).Colorable (b - 1) := by
    rintro ⟨c⟩; apply hH_not_b
    refine ⟨Coloring.mk (fun v =>
      if hvu : v.1 = u then ⟨b - 1, by omega⟩
      else ⟨(c ⟨v.1, Finset.mem_erase.mpr ⟨hvu, v.2⟩⟩).val,
        by have := (c ⟨v.1, Finset.mem_erase.mpr ⟨hvu, v.2⟩⟩).isLt; omega⟩) ?_⟩
    intro x y hxy
    by_cases hxu : x.1 = u <;> by_cases hyu : y.1 = u
    · exact absurd (hxu.trans hyu.symm) (G.ne_of_adj hxy)
    · simp only [hxu, hyu, ↓reduceDIte, ne_eq, Fin.mk.injEq]
      have := (c ⟨y.1, Finset.mem_erase.mpr ⟨hyu, y.2⟩⟩).isLt; omega
    · simp only [hxu, hyu, ↓reduceDIte, ne_eq, Fin.mk.injEq]
      have := (c ⟨x.1, Finset.mem_erase.mpr ⟨hxu, x.2⟩⟩).isLt; omega
    · simp only [hxu, hyu, ↓reduceDIte, ne_eq, Fin.mk.injEq]
      intro heq
      exact c.valid (show (G.induce {v : Fin n | v ∈ H.erase u}).Adj
        ⟨x.1, Finset.mem_erase.mpr ⟨hxu, x.2⟩⟩ ⟨y.1, Finset.mem_erase.mpr ⟨hyu, y.2⟩⟩ from hxy)
        (Fin.ext heq)
  let S : Finset (Fin n) := (H.erase u)ᶜ
  rcases hno_split S with h1 | h2
  · obtain ⟨c⟩ := h1
    refine ⟨Coloring.mk (fun v =>
      have hvS : v.1 ∈ S := by
        simp only [S, Finset.mem_compl, Finset.mem_erase, not_and]
        intro hvu; exact v.2.resolve_right hvu
      c ⟨v.1, hvS⟩) ?_⟩
    intro x y hxy
    exact c.valid (show (G.induce {v : Fin n | v ∈ S}).Adj _ _ from hxy)
  · exfalso; apply hHerase_not; obtain ⟨c⟩ := h2
    refine ⟨Coloring.mk (fun v => c ⟨v.1, by simpa [S] using v.2⟩) ?_⟩
    intro x y hxy
    exact c.valid (show (G.induce {v : Fin n | v ∉ S}).Adj _ _ from hxy)

/-- **Theorem 2 (`tihany_bp1_complement_no_common_nbr_of_Kam1`)**:
For ALL `a ≥ 3`, `b ≥ 2`, if `G` has no `(a, b)`-split and `H` is not `b`-colorable,
then NO `K_{a-1}` clique `K` inside `G - H` can have ANY common neighbor `z` anywhere in `G`! -/
theorem tihany_bp1_complement_no_common_nbr_of_Kam1 {n a b : ℕ} (ha : 3 ≤ a) (hb : 2 ≤ b)
    (G : SimpleGraph (Fin n))
    (hno_split : ∀ S : Finset (Fin n),
      (G.induce {v : Fin n | v ∈ S}).Colorable (a - 1) ∨
      (G.induce {v : Fin n | v ∉ S}).Colorable (b - 1))
    (H : Finset (Fin n))
    (hH_not_b : ¬ (G.induce {v : Fin n | v ∈ H}).Colorable b)
    (K : Finset (Fin n)) (hK : G.IsNClique (a - 1) K)
    (hK_out : ∀ x ∈ K, x ∉ H)
    (z : Fin n) (hz_adj : ∀ x ∈ K, G.Adj z x) :
    False := by
  obtain ⟨c⟩ := tihany_bp1_subgraph_union_single_col hb G hno_split H hH_not_b z
  have hz_not_K : z ∉ K := fun h => (hz_adj z h).ne rfl
  let K' : Finset (Fin n) := insert z K
  have hK'_card : K'.card = a := by rw [Finset.card_insert_of_notMem hz_not_K, hK.card_eq]; omega
  have hK'_in : ∀ x ∈ K', x ∉ H ∨ x = z := by
    intro x hx; rcases Finset.mem_insert.mp hx with rfl | hxK
    · exact Or.inr rfl
    · exact Or.inl (hK_out x hxK)
  have hinj : Function.Injective (fun x : {v : Fin n // v ∈ K'} => c ⟨x.1, hK'_in x.1 x.2⟩) := by
    intro x y hxy; by_contra hne
    have hxy_ne : x.1 ≠ y.1 := fun h => hne (Subtype.ext h)
    have hadj : G.Adj x.1 y.1 := by
      rcases Finset.mem_insert.mp x.2 with hx | hx <;> rcases Finset.mem_insert.mp y.2 with hy | hy
      · exact absurd (hx.trans hy.symm) hxy_ne
      · exact hx ▸ hz_adj y.1 hy
      · exact hy ▸ (hz_adj x.1 hx).symm
      · exact hK.isClique hx hy hxy_ne
    exact c.valid (show (G.induce {v : Fin n | v ∉ H ∨ v = z}).Adj
      ⟨x.1, hK'_in x.1 x.2⟩ ⟨y.1, hK'_in y.1 y.2⟩ from hadj) hxy
  have hle := Fintype.card_le_of_injective _ hinj
  rw [Fintype.card_coe, hK'_card, Fintype.card_fin] at hle
  omega

/-- **Theorem 3 (`tihany_3_b_bp1_complement_edges_triangle_free`)**:
For `(3, b)` (`a = 3, b ≥ 2`, including `(3, 5)`!), if `G` has no `(3, b)`-split and
`H` is not `b`-colorable, then EVERY edge `x y` inside `G - H` lies in ZERO triangles of `G`! -/
theorem tihany_3_b_bp1_complement_edges_triangle_free {n b : ℕ} (hb : 2 ≤ b)
    (G : SimpleGraph (Fin n))
    (hno_split : ∀ S : Finset (Fin n),
      (G.induce {v : Fin n | v ∈ S}).Colorable 2 ∨
      (G.induce {v : Fin n | v ∉ S}).Colorable (b - 1))
    (H : Finset (Fin n))
    (hH_not_b : ¬ (G.induce {v : Fin n | v ∈ H}).Colorable b)
    {x y : Fin n} (hx : x ∉ H) (hy : y ∉ H) (hxy : G.Adj x y)
    (z : Fin n) (hxz : G.Adj x z) (hyz : G.Adj y z) :
    False := by
  let K : Finset (Fin n) := {x, y}
  have hK : G.IsNClique 2 K := ⟨fun p hp q hq hpq => by
    simp only [K, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hp hq
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
    · exact absurd rfl hpq
    · exact hxy
    · exact hxy.symm
    · exact absurd rfl hpq,
    Finset.card_pair hxy.ne⟩
  have hK_out : ∀ w ∈ K, w ∉ H := by
    intro w hw; simp only [K, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl <;> assumption
  have hz_adj : ∀ w ∈ K, G.Adj z w := by
    intro w hw; simp only [K, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact hxz.symm
    · exact hyz.symm
  exact tihany_bp1_complement_no_common_nbr_of_Kam1 (a := 3) le_rfl hb G hno_split H hH_not_b K hK hK_out z hz_adj

/-- **Theorem 4 (`tihany_exists_bp1_critical_avoiding`)**:
In ANY graph `G` with `¬ G.Colorable (a + b - 2)` (`a ≥ 3, b ≥ 2`), for EVERY vertex
`v : Fin n` there exists a `(b + 1)`-critical induced subgraph `H` avoiding `v` (`v ∉ H`)! -/
theorem tihany_exists_bp1_critical_avoiding {n a b : ℕ} (ha : 3 ≤ a) (hb : 2 ≤ b)
    (G : SimpleGraph (Fin n)) (hnot : ¬ G.Colorable (a + b - 2)) (v : Fin n) :
    ∃ H : Finset (Fin n), v ∉ H ∧
      ¬ (G.induce {x : Fin n | x ∈ H}).Colorable b ∧
      ∀ u ∈ H, (G.induce {x : Fin n | x ∈ H.erase u}).Colorable b := by
  have hnot_v : ¬ (G.induce {x : Fin n | x ∈ Finset.univ.erase v}).Colorable b := by
    rintro ⟨c⟩; apply hnot
    refine ⟨Coloring.mk (fun x =>
      if hxv : x = v then ⟨b, by omega⟩
      else ⟨(c ⟨x, Finset.mem_erase.mpr ⟨hxv, Finset.mem_univ _⟩⟩).val,
        by have := (c ⟨x, Finset.mem_erase.mpr ⟨hxv, Finset.mem_univ _⟩⟩).isLt; omega⟩) ?_⟩
    intro x y hxy
    by_cases hxv : x = v <;> by_cases hyv : y = v
    · exact absurd (hxv.trans hyv.symm) hxy.ne
    · simp only [hxv, hyv, ↓reduceDIte, ne_eq, Fin.mk.injEq]
      have := (c ⟨y, Finset.mem_erase.mpr ⟨hyv, Finset.mem_univ _⟩⟩).isLt; omega
    · simp only [hxv, hyv, ↓reduceDIte, ne_eq, Fin.mk.injEq]
      have := (c ⟨x, Finset.mem_erase.mpr ⟨hxv, Finset.mem_univ _⟩⟩).isLt; omega
    · simp only [hxv, hyv, ↓reduceDIte, ne_eq, Fin.mk.injEq]
      intro heq
      exact c.valid (show (G.induce {x : Fin n | x ∈ Finset.univ.erase v}).Adj
        ⟨x, Finset.mem_erase.mpr ⟨hxv, Finset.mem_univ _⟩⟩
        ⟨y, Finset.mem_erase.mpr ⟨hyv, Finset.mem_univ _⟩⟩ from hxy) (Fin.ext heq)
  have hex : ∃ m : ℕ, ∃ H : Finset (Fin n), H.card = m ∧ v ∉ H ∧
      ¬ (G.induce {x : Fin n | x ∈ H}).Colorable b :=
    ⟨(Finset.univ.erase v).card, Finset.univ.erase v, rfl, Finset.notMem_erase v Finset.univ, hnot_v⟩
  let m := @Nat.find _ (Classical.decPred _) hex
  obtain ⟨H, hH_card, hvH, hH_not⟩ := @Nat.find_spec _ (Classical.decPred _) hex
  refine ⟨H, hvH, hH_not, fun u huH => ?_⟩
  by_contra hnot_u
  have hpos : 0 < H.card := Finset.card_pos.mpr ⟨u, huH⟩
  have hlt : (H.erase u).card < m := by rw [Finset.card_erase_of_mem huH]; omega
  exact @Nat.find_min _ (Classical.decPred _) hex (H.erase u).card hlt
    ⟨H.erase u, rfl, fun h => hvH (Finset.mem_of_mem_erase h), hnot_u⟩

end Erdos628TihanyBp1CriticalComplement
