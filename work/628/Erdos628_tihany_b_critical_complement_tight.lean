import Mathlib

/-!
# Erdős Problem #628 — General `(a, b)` `b`-Critical Subgraph Complement Tightness
(ALL `a ≥ 2`, `b ≥ 2`, ALL `n ∈ ℕ`)

Let `G` be an `(a + b - 1)`-chromatic graph on `Fin n` (`¬ G.Colorable (a + b - 2)`)
with NO `(a, b)`-split (`∀ S, G[S].Colorable (a - 1) ∨ G[Sᶜ].Colorable (b - 1)`).
Let `H : Finset (Fin n)` be ANY `b`-chromatic induced subgraph of `G`
(`¬ G[H].Colorable (b - 1)` and `G[H].Colorable b` — for instance, any `b`-critical
induced subgraph of `G`, which always exists!).

1. **`tihany_exists_b_critical_subgraph`**: Every non-`(b - 1)`-colorable graph on `Fin n`
   contains a `b`-critical induced subgraph `H` (`¬ G[H].Colorable (b - 1)` and
   `∀ v ∈ H, G[H \ {v}].Colorable (b - 1)` — hence `G[H].Colorable b`).
2. **`tihany_b_subgraph_complement_exact_chi`**: For ANY `H` with `¬ G[H].Colorable (b - 1)`
   and `G[H].Colorable b`, the complement `G - H` has EXACT chromatic number `a - 1`:
   `(G - H).Colorable (a - 1)` AND `¬ (G - H).Colorable (a - 2)`!
3. **`tihany_b_subgraph_color_class_lift`**: For ANY `(a - 1)`-coloring `c` of `G - H`
   and ANY color class `C_j = {v ∉ H | c v = j}`:
   - `C_j` is nonempty (so `|V \ H| ≥ a - 1`), and
   - `G[H ∪ C_j]` is NOT `b`-colorable (`χ(G[H ∪ C_j]) = b + 1`)!
4. **`tihany_3_b_every_triangle_hits_b_critical`**: For `(3, b)` (`a = 3`, including `(3, 5)`!),
   `G - H` is bipartite (`2`-colorable), so EVERY triangle `T` in `G` MUST intersect `H`
   (`(T ∩ H).Nonempty`), and EVERY `K_4` `Q` in `G` has `2 ≤ (Q ∩ H).card`!

Pure-math, general `(a, b)`, all-`n`, standard Lean 4 axioms only.
-/

open SimpleGraph Finset
open scoped Classical

namespace Erdos628TihanyBCriticalComplement

/-- **Theorem 1 (`tihany_exists_b_critical_subgraph`)**:
Every graph `G` on `Fin n` with `¬ G.Colorable (b - 1)` (`b ≥ 1`) contains a
`b`-critical induced subgraph `H : Finset (Fin n)`:
`¬ G[H].Colorable (b - 1)`, `∀ v ∈ H, G[H.erase v].Colorable (b - 1)`, and `G[H].Colorable b`. -/
theorem tihany_exists_b_critical_subgraph {n b : ℕ} (hb : 1 ≤ b)
    (G : SimpleGraph (Fin n)) (hnot : ¬ G.Colorable (b - 1)) :
    ∃ H : Finset (Fin n),
      ¬ (G.induce {v : Fin n | v ∈ H}).Colorable (b - 1) ∧
      (∀ v ∈ H, (G.induce {x : Fin n | x ∈ H.erase v}).Colorable (b - 1)) ∧
      (G.induce {v : Fin n | v ∈ H}).Colorable b := by
  -- Choose H minimizing H.card among all Finsets with ¬ G[H].Colorable (b - 1)
  have hex : ∃ m : ℕ, ∃ H : Finset (Fin n), H.card = m ∧ ¬ (G.induce {v : Fin n | v ∈ H}).Colorable (b - 1) := by
    refine ⟨n, Finset.univ, by simp, ?_⟩
    rintro ⟨c⟩; apply hnot
    exact ⟨Coloring.mk (fun v => c ⟨v, Finset.mem_univ v⟩)
      (fun hxy => c.valid (show (G.induce {v : Fin n | v ∈ (Finset.univ : Finset (Fin n))}).Adj _ _ from hxy))⟩
  let m := @Nat.find _ (Classical.decPred _) hex
  obtain ⟨H, hH_card, hH_not⟩ := @Nat.find_spec _ (Classical.decPred _) hex
  have hH_min : ∀ v ∈ H, (G.induce {x : Fin n | x ∈ H.erase v}).Colorable (b - 1) := by
    intro v hvH; by_contra hnot_v
    have hpos : 0 < H.card := Finset.card_pos.mpr ⟨v, hvH⟩
    have hlt : (H.erase v).card < m := by rw [Finset.card_erase_of_mem hvH]; omega
    exact @Nat.find_min _ (Classical.decPred _) hex (H.erase v).card hlt ⟨H.erase v, rfl, hnot_v⟩
  have hH_col : (G.induce {v : Fin n | v ∈ H}).Colorable b := by
    by_cases hne : H.Nonempty
    · obtain ⟨v₀, hv₀⟩ := hne
      obtain ⟨c⟩ := hH_min v₀ hv₀
      refine ⟨Coloring.mk (fun x =>
        if hx : x.1 = v₀ then ⟨b - 1, by omega⟩
        else ⟨(c ⟨x.1, Finset.mem_erase.mpr ⟨hx, x.2⟩⟩).val,
          by have := (c ⟨x.1, Finset.mem_erase.mpr ⟨hx, x.2⟩⟩).isLt; omega⟩) ?_⟩
      intro x y hxy
      by_cases hxv : x.1 = v₀ <;> by_cases hyv : y.1 = v₀
      · exact absurd (hxv.trans hyv.symm) (G.ne_of_adj hxy)
      · simp only [hxv, hyv, ↓reduceDIte, ne_eq, Fin.mk.injEq]
        have := (c ⟨y.1, Finset.mem_erase.mpr ⟨hyv, y.2⟩⟩).isLt; omega
      · simp only [hxv, hyv, ↓reduceDIte, ne_eq, Fin.mk.injEq]
        have := (c ⟨x.1, Finset.mem_erase.mpr ⟨hxv, x.2⟩⟩).isLt; omega
      · simp only [hxv, hyv, ↓reduceDIte, ne_eq, Fin.mk.injEq]
        intro heq
        exact c.valid (show (G.induce {z : Fin n | z ∈ H.erase v₀}).Adj
          ⟨x.1, Finset.mem_erase.mpr ⟨hxv, x.2⟩⟩ ⟨y.1, Finset.mem_erase.mpr ⟨hyv, y.2⟩⟩ from hxy)
          (Fin.ext heq)
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      refine ⟨Coloring.mk (fun x => False.elim (Finset.notMem_empty x.1 (hne ▸ x.2)))
        (fun {x} _ _ => False.elim (Finset.notMem_empty x.1 (hne ▸ x.2)))⟩
  exact ⟨H, hH_not, hH_min, hH_col⟩

/-- **Theorem 2 (`tihany_b_subgraph_complement_exact_chi`)**:
For ANY `(a + b - 1)`-chromatic graph `G` with no `(a, b)`-split (`a ≥ 2, b ≥ 2`) and
ANY `b`-chromatic subset `H` (`¬ G[H].Colorable (b - 1)` and `G[H].Colorable b`),
the complement `G - H` has EXACT chromatic number `a - 1`! -/
theorem tihany_b_subgraph_complement_exact_chi {n a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (a + b - 2))
    (hno_split : ∀ S : Finset (Fin n),
      (G.induce {v : Fin n | v ∈ S}).Colorable (a - 1) ∨
      (G.induce {v : Fin n | v ∉ S}).Colorable (b - 1))
    (H : Finset (Fin n))
    (hH_not : ¬ (G.induce {v : Fin n | v ∈ H}).Colorable (b - 1))
    (hH_col : (G.induce {v : Fin n | v ∈ H}).Colorable b) :
    (G.induce {v : Fin n | v ∉ H}).Colorable (a - 1) ∧
    ¬ (G.induce {v : Fin n | v ∉ H}).Colorable (a - 2) := by
  constructor
  · rcases hno_split Hᶜ with h1 | h2
    · obtain ⟨c⟩ := h1
      exact ⟨Coloring.mk (fun v => c ⟨v.1, Finset.mem_compl.mpr v.2⟩)
        (fun hxy => c.valid (show (G.induce {v : Fin n | v ∈ Hᶜ}).Adj _ _ from hxy))⟩
    · exfalso; apply hH_not
      obtain ⟨c⟩ := h2
      exact ⟨Coloring.mk (fun v => c ⟨v.1, by simp [v.2]⟩)
        (fun hxy => c.valid (show (G.induce {v : Fin n | v ∉ Hᶜ}).Adj _ _ from hxy))⟩
  · rintro ⟨cC⟩
    obtain ⟨cH⟩ := hH_col
    apply hnot
    refine ⟨Coloring.mk (fun v =>
      if hvH : v ∈ H then ⟨(cH ⟨v, hvH⟩).val, by have := (cH ⟨v, hvH⟩).isLt; omega⟩
      else ⟨b + (cC ⟨v, hvH⟩).val, by have := (cC ⟨v, hvH⟩).isLt; omega⟩) ?_⟩
    intro x y hxy
    by_cases hxH : x ∈ H <;> by_cases hyH : y ∈ H
    · simp only [hxH, hyH, ↓reduceDIte, ne_eq, Fin.mk.injEq]
      intro heq; exact cH.valid (show (G.induce {v : Fin n | v ∈ H}).Adj ⟨x, hxH⟩ ⟨y, hyH⟩ from hxy) (Fin.ext heq)
    · simp only [hxH, hyH, ↓reduceDIte, ne_eq, Fin.mk.injEq]; have := (cH ⟨x, hxH⟩).isLt; omega
    · simp only [hxH, hyH, ↓reduceDIte, ne_eq, Fin.mk.injEq]; have := (cH ⟨y, hyH⟩).isLt; omega
    · simp only [hxH, hyH, ↓reduceDIte, ne_eq, Fin.mk.injEq]
      intro heq
      exact cC.valid (show (G.induce {v : Fin n | v ∉ H}).Adj ⟨x, hxH⟩ ⟨y, hyH⟩ from hxy) (Fin.ext (by omega))

/-- **Theorem 3 (`tihany_b_subgraph_color_class_lift`)**:
In ANY `(a - 1)`-coloring `c` of `G - H`, for EVERY color `j : Fin (a - 1)`,
the color class `C_j = {v ∉ H | c v = j}` satisfies `¬ G[H ∪ C_j].Colorable b`
(and hence `C_j` is nonempty)! -/
theorem tihany_b_subgraph_color_class_lift {n a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (a + b - 2))
    (H : Finset (Fin n))
    (c : (G.induce {v : Fin n | v ∉ H}).Coloring (Fin (a - 1)))
    (j : Fin (a - 1)) :
    let Cj : Finset (Fin n) := Finset.univ.filter (fun v => ∃ hv : v ∉ H, c ⟨v, hv⟩ = j)
    ¬ (G.induce {v : Fin n | v ∈ H ∪ Cj}).Colorable b := by
  intro Cj
  rintro ⟨cHC⟩
  apply hnot
  -- Color H ∪ Cj with b colors {0, ..., b-1}, and the remaining a - 2 color classes of G - H with {b, ..., a+b-3}!
  refine ⟨Coloring.mk (fun v =>
    if hv : v ∈ H ∪ Cj then
      ⟨(cHC ⟨v, hv⟩).val, by have := (cHC ⟨v, hv⟩).isLt; omega⟩
    else
      have hvH : v ∉ H := fun h => hv (Finset.mem_union_left Cj h)
      have hne : c ⟨v, hvH⟩ ≠ j := fun h => hv (Finset.mem_union_right H
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvH, h⟩))
      let cv := c ⟨v, hvH⟩
      if hlt : cv.val < j.val then ⟨b + cv.val, by have := j.isLt; omega⟩
      else ⟨b + (cv.val - 1), by
        have hne_val : cv.val ≠ j.val := fun h => hne (Fin.ext h)
        have := cv.isLt; omega⟩) ?_⟩
  intro x y hxy
  by_cases hx : x ∈ H ∪ Cj <;> by_cases hy : y ∈ H ∪ Cj
  · simp only [hx, hy, ↓reduceDIte, ne_eq, Fin.mk.injEq]
    intro heq
    exact cHC.valid (show (G.induce {v : Fin n | v ∈ H ∪ Cj}).Adj ⟨x, hx⟩ ⟨y, hy⟩ from hxy) (Fin.ext heq)
  · simp only [hx, hy, ↓reduceDIte, ne_eq]
    have := (cHC ⟨x, hx⟩).isLt
    split_ifs <;> simp only [Fin.mk.injEq] <;> omega
  · simp only [hx, hy, ↓reduceDIte, ne_eq]
    have := (cHC ⟨y, hy⟩).isLt
    split_ifs <;> simp only [Fin.mk.injEq] <;> omega
  · simp only [hx, hy, ↓reduceDIte, ne_eq]
    have hxH : x ∉ H := fun h => hx (Finset.mem_union_left Cj h)
    have hyH : y ∉ H := fun h => hy (Finset.mem_union_left Cj h)
    have hvalid : c ⟨x, hxH⟩ ≠ c ⟨y, hyH⟩ :=
      c.valid (show (G.induce {v : Fin n | v ∉ H}).Adj ⟨x, hxH⟩ ⟨y, hyH⟩ from hxy)
    have hnx : c ⟨x, hxH⟩ ≠ j := fun h => hx (Finset.mem_union_right H
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxH, h⟩))
    have hny : c ⟨y, hyH⟩ ≠ j := fun h => hy (Finset.mem_union_right H
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyH, h⟩))
    have hval_ne : (c ⟨x, hxH⟩).val ≠ (c ⟨y, hyH⟩).val := fun h => hvalid (Fin.ext h)
    have hnx_val : (c ⟨x, hxH⟩).val ≠ j.val := fun h => hnx (Fin.ext h)
    have hny_val : (c ⟨y, hyH⟩).val ≠ j.val := fun h => hny (Fin.ext h)
    split_ifs <;> simp only [Fin.mk.injEq] <;> omega

/-- **Theorem 4 (`tihany_3_b_every_clique_hits_b_subgraph`)**:
For `(3, b)` (`a = 3, b ≥ 2`, including `(3, 5)`!), if `G` has no `(3, b)`-split and
`H` is ANY `b`-chromatic subset (`¬ G[H].Colorable (b - 1)`), then `G - H` is bipartite
(`2`-colorable), so EVERY `K_r` clique `Q` in `G` has `r - 2 ≤ (Q ∩ H).card`!
In particular: EVERY triangle hits `H`, and EVERY `K_4` has `≥ 2` vertices in `H`! -/
theorem tihany_3_b_every_clique_hits_b_subgraph {n b r : ℕ} (hb : 2 ≤ b)
    (G : SimpleGraph (Fin n))
    (hno_split : ∀ S : Finset (Fin n),
      (G.induce {v : Fin n | v ∈ S}).Colorable 2 ∨
      (G.induce {v : Fin n | v ∉ S}).Colorable (b - 1))
    (H : Finset (Fin n))
    (hH_not : ¬ (G.induce {v : Fin n | v ∈ H}).Colorable (b - 1))
    (Q : Finset (Fin n)) (hQ : G.IsNClique r Q) :
    r - 2 ≤ (Q ∩ H).card := by
  -- G - H is 2-colorable
  have hcol2 : (G.induce {v : Fin n | v ∉ H}).Colorable 2 := by
    rcases hno_split Hᶜ with h1 | h2
    · obtain ⟨c⟩ := h1
      exact ⟨Coloring.mk (fun v => c ⟨v.1, Finset.mem_compl.mpr v.2⟩)
        (fun hxy => c.valid (show (G.induce {v : Fin n | v ∈ Hᶜ}).Adj _ _ from hxy))⟩
    · exfalso; apply hH_not; obtain ⟨c⟩ := h2
      exact ⟨Coloring.mk (fun v => c ⟨v.1, by simp [v.2]⟩)
        (fun hxy => c.valid (show (G.induce {v : Fin n | v ∉ Hᶜ}).Adj _ _ from hxy))⟩
  obtain ⟨c⟩ := hcol2
  -- Q \ H is a clique inside G - H, so |Q \ H| ≤ 2!
  have hQ_sdiff_le : (Q \ H).card ≤ 2 := by
    have hinj : Function.Injective (fun x : {v : Fin n // v ∈ Q \ H} => c ⟨x.1, (Finset.mem_sdiff.mp x.2).2⟩) := by
      intro x y hxy; by_contra hne
      exact c.valid (show (G.induce {v : Fin n | v ∉ H}).Adj
        ⟨x.1, (Finset.mem_sdiff.mp x.2).2⟩ ⟨y.1, (Finset.mem_sdiff.mp y.2).2⟩ from
        hQ.isClique (Finset.mem_sdiff.mp x.2).1 (Finset.mem_sdiff.mp y.2).1 (fun h => hne (Subtype.ext h))) hxy
    have hle := Fintype.card_le_of_injective _ hinj
    rw [Fintype.card_coe, Fintype.card_fin] at hle
    exact hle
  have hsplit := Finset.card_sdiff_add_card_inter Q H
  have hQr : Q.card = r := hQ.card_eq
  omega

end Erdos628TihanyBCriticalComplement
