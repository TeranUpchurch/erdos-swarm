import Mathlib

-- General-k Edge-Criticality & Color-Class Lift Theorem for ALL Double-Critical Graphs (Erdős Problem #628):
--
-- For EVERY `k`-chromatic double-critical graph `G` (`k ≥ 3`, `¬ G.Colorable (k - 1)`,
-- `∀ ab, (G - {a, b}).Colorable (k - 2)`):
--   1. (dc_is_vertex_critical): Every non-isolated vertex `v` satisfies `(G - v).Colorable (k - 1)`.
--   2. (dc_is_edge_critical): Deleting ANY edge `uv` makes `G` `(k - 1)`-colorable (every double-critical
--      graph is automatically `k`-edge-critical, with `{u, v}` forming a complete color class!).
--   3. (dc_edge_union_color_classes_not_colorable): For EVERY edge `uv`, EVERY `(k - 2)`-coloring `c`
--      of `G - {u, v}`, and EVERY color subset `I : Finset (Fin (k - 2))`, the induced subgraph on
--      `{u, v} ∪ {x ∉ {u, v} | c x ∈ I}` is **NOT `(I.card + 1)`-colorable** (`χ ≥ |I| + 2`)!
--      In particular:
--        • `|I| = 1`: `G[{u, v} ∪ C_i]` is not `2`-colorable (`χ ≥ 3`)
--        • `|I| = 2`: `G[{u, v} ∪ C_i ∪ C_j]` is not `3`-colorable (`χ ≥ 4`)

namespace Erdos628DCEdgeCriticalAndLift

open Finset SimpleGraph
open scoped Classical

/-- **Theorem 1 (`dc_is_vertex_critical`)**:
Every non-isolated vertex `v` of a double-critical graph `G` satisfies `(G - v).Colorable (k - 1)`. -/
theorem dc_is_vertex_critical {n k : ℕ} (hk : 2 ≤ k) (G : SimpleGraph (Fin n))
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable (k - 2))
    (v : Fin n) (hdeg : ∃ w : Fin n, G.Adj v w) :
    (G.induce ({v} : Set (Fin n))ᶜ).Colorable (k - 1) := by
  obtain ⟨w, hvw⟩ := hdeg
  obtain ⟨c⟩ := hdbl hvw
  let d : ↥({v} : Set (Fin n))ᶜ → Fin (k - 1) := fun x =>
    if hx : x.1 = w then ⟨k - 2, by omega⟩
    else
      have hx_in : x.1 ∈ ({v, w} : Set (Fin n))ᶜ := by
        intro hmem; rcases hmem with h1 | h2
        · exact x.2 h1
        · exact hx (Set.mem_singleton_iff.mp h2)
      ⟨(c ⟨x.1, hx_in⟩).val, by have := (c ⟨x.1, hx_in⟩).isLt; omega⟩
  refine ⟨Coloring.mk d ?_⟩
  intro p q hpq
  by_cases hpw : p.1 = w
  · by_cases hqw : q.1 = w
    · exact absurd (Subtype.ext (hpw.trans hqw.symm)) hpq.ne
    · dsimp only [d]; rw [dif_pos hpw, dif_neg hqw]
      intro he; have hv := congrArg Fin.val he; dsimp at hv
      have hq_in : q.1 ∈ ({v, w} : Set (Fin n))ᶜ := by
        intro hmem; rcases hmem with h1 | h2; exact q.2 h1; exact hqw (Set.mem_singleton_iff.mp h2)
      have := (c ⟨q.1, hq_in⟩).isLt; omega
  · by_cases hqw : q.1 = w
    · dsimp only [d]; rw [dif_neg hpw, dif_pos hqw]
      intro he; have hv := congrArg Fin.val he; dsimp at hv
      have hp_in : p.1 ∈ ({v, w} : Set (Fin n))ᶜ := by
        intro hmem; rcases hmem with h1 | h2; exact p.2 h1; exact hpw (Set.mem_singleton_iff.mp h2)
      have := (c ⟨p.1, hp_in⟩).isLt; omega
    · dsimp only [d]; rw [dif_neg hpw, dif_neg hqw]
      intro he; have hv := congrArg Fin.val he; dsimp at hv
      have hp_in : p.1 ∈ ({v, w} : Set (Fin n))ᶜ := by
        intro hmem; rcases hmem with h1 | h2; exact p.2 h1; exact hpw (Set.mem_singleton_iff.mp h2)
      have hq_in : q.1 ∈ ({v, w} : Set (Fin n))ᶜ := by
        intro hmem; rcases hmem with h1 | h2; exact q.2 h1; exact hqw (Set.mem_singleton_iff.mp h2)
      exact c.valid (show (G.induce ({v, w} : Set (Fin n))ᶜ).Adj ⟨p.1, hp_in⟩ ⟨q.1, hq_in⟩ from hpq)
        (Fin.ext hv)

/-- **Theorem 2 (`dc_is_edge_critical`)**:
Deleting ANY edge `uv` from a `k`-chromatic double-critical graph yields a `(k - 1)`-colorable graph
(in which `{u, v}` forms a complete color class of color `k - 2`)! -/
theorem dc_is_edge_critical {n k : ℕ} (hk : 2 ≤ k) (G : SimpleGraph (Fin n))
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable (k - 2))
    {u v : Fin n} (huv : G.Adj u v) :
    (G.deleteEdges {s(u, v)}).Colorable (k - 1) := by
  obtain ⟨c⟩ := hdbl huv
  let d : Fin n → Fin (k - 1) := fun x =>
    if hx : x ∈ ({u, v} : Set (Fin n))ᶜ then ⟨(c ⟨x, hx⟩).val, by have := (c ⟨x, hx⟩).isLt; omega⟩
    else ⟨k - 2, by omega⟩
  refine ⟨Coloring.mk d ?_⟩
  intro p q hpq
  have hpqG : G.Adj p q := hpq.1
  have hpq_ne : s(p, q) ≠ s(u, v) := fun heq => hpq.2 ⟨by simp [heq], hpqG.ne⟩
  by_cases hp : p ∈ ({u, v} : Set (Fin n))ᶜ
  · by_cases hq : q ∈ ({u, v} : Set (Fin n))ᶜ
    · dsimp only [d]; rw [dif_pos hp, dif_pos hq]
      intro he; have hv := congrArg Fin.val he; dsimp at hv
      exact c.valid (show (G.induce ({u, v} : Set (Fin n))ᶜ).Adj ⟨p, hp⟩ ⟨q, hq⟩ from hpqG) (Fin.ext hv)
    · dsimp only [d]; rw [dif_pos hp, dif_neg hq]
      intro he; have hv := congrArg Fin.val he; dsimp at hv; have := (c ⟨p, hp⟩).isLt; omega
  · by_cases hq : q ∈ ({u, v} : Set (Fin n))ᶜ
    · dsimp only [d]; rw [dif_neg hp, dif_pos hq]
      intro he; have hv := congrArg Fin.val he; dsimp at hv; have := (c ⟨q, hq⟩).isLt; omega
    · have hp' : p = u ∨ p = v := by
        by_contra h; push Not at h; exact hp (by simp [h.1, h.2])
      have hq' : q = u ∨ q = v := by
        by_contra h; push Not at h; exact hq (by simp [h.1, h.2])
      rcases hp' with rfl | rfl <;> rcases hq' with rfl | rfl
      · exact absurd rfl hpqG.ne
      · exact absurd rfl hpq_ne
      · exact absurd (Sym2.eq_swap) hpq_ne
      · exact absurd rfl hpqG.ne

/-- **Theorem 3 (`dc_edge_union_color_classes_not_colorable`)**:
For EVERY `k ≥ 2`, EVERY edge `uv`, EVERY `(k - 2)`-coloring `c` of `G - {u, v}`, and EVERY
color subset `I : Finset (Fin (k - 2))`, the induced subgraph on
`{u, v} ∪ {x ∉ {u, v} | c x ∈ I}` is **NOT `(I.card + 1)`-colorable** (`χ ≥ |I| + 2`)! -/
theorem dc_edge_union_color_classes_not_colorable {n k : ℕ} (hk : 2 ≤ k) (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (k - 1))
    {u v : Fin n} (huv : G.Adj u v)
    (c : (G.induce ({u, v} : Set (Fin n))ᶜ).Coloring (Fin (k - 2)))
    (I : Finset (Fin (k - 2))) :
    ¬ (G.induce ({u, v} ∪ {x : Fin n | ∃ hx : x ∈ ({u, v} : Set (Fin n))ᶜ, c ⟨x, hx⟩ ∈ I})).Colorable
        (I.card + 1) := by
  rintro ⟨cA⟩
  let A : Set (Fin n) := {u, v} ∪ {x : Fin n | ∃ hx : x ∈ ({u, v} : Set (Fin n))ᶜ, c ⟨x, hx⟩ ∈ I}
  have hI_le : I.card ≤ k - 2 := by
    have := Finset.card_le_univ I; rwa [Fintype.card_fin] at this
  let J : Finset (Fin (k - 2)) := Finset.univ \ I
  have hJcard : J.card = (k - 2) - I.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
  let eJ : J ≃ Fin ((k - 2) - I.card) := Finset.equivFinOfCardEq hJcard
  -- Combine `cA` (`0 .. I.card`) on `A` with `eJ` (`I.card + 1 .. k - 2`) on `Aᶜ`!
  apply hnot
  let d : Fin n → Fin (k - 1) := fun x =>
    if hxA : x ∈ A then
      ⟨(cA ⟨x, hxA⟩).val, by have := (cA ⟨x, hxA⟩).isLt; omega⟩
    else
      have hx_in : x ∈ ({u, v} : Set (Fin n))ᶜ := by
        intro hmem; exact hxA (Or.inl hmem)
      have hxJ : c ⟨x, hx_in⟩ ∈ J := by
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
        intro hI; exact hxA (Or.inr ⟨hx_in, hI⟩)
      ⟨(I.card + 1) + (eJ ⟨c ⟨x, hx_in⟩, hxJ⟩).val,
        by have := (eJ ⟨c ⟨x, hx_in⟩, hxJ⟩).isLt; omega⟩
  refine ⟨Coloring.mk d ?_⟩
  intro p q hpq
  by_cases hpA : p ∈ A
  · by_cases hqA : q ∈ A
    · dsimp only [d]; rw [dif_pos hpA, dif_pos hqA]
      intro he; have hv := congrArg Fin.val he; dsimp at hv
      exact cA.valid (show (G.induce A).Adj ⟨p, hpA⟩ ⟨q, hqA⟩ from hpq) (Fin.ext hv)
    · dsimp only [d]; rw [dif_pos hpA, dif_neg hqA]
      intro he; have hv := congrArg Fin.val he; dsimp at hv
      have := (cA ⟨p, hpA⟩).isLt; omega
  · by_cases hqA : q ∈ A
    · dsimp only [d]; rw [dif_neg hpA, dif_pos hqA]
      intro he; have hv := congrArg Fin.val he; dsimp at hv
      have := (cA ⟨q, hqA⟩).isLt; omega
    · dsimp only [d]; rw [dif_neg hpA, dif_neg hqA]
      intro he; have hv := congrArg Fin.val he; dsimp at hv
      have hp_in : p ∈ ({u, v} : Set (Fin n))ᶜ := fun h => hpA (Or.inl h)
      have hq_in : q ∈ ({u, v} : Set (Fin n))ᶜ := fun h => hqA (Or.inl h)
      have hpJ : c ⟨p, hp_in⟩ ∈ J := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hI => hpA (Or.inr ⟨hp_in, hI⟩)⟩
      have hqJ : c ⟨q, hq_in⟩ ∈ J := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hI => hqA (Or.inr ⟨hq_in, hI⟩)⟩
      have hval : (eJ ⟨c ⟨p, hp_in⟩, hpJ⟩).val = (eJ ⟨c ⟨q, hq_in⟩, hqJ⟩).val := by omega
      have heq := congrArg Subtype.val (eJ.injective (Fin.ext hval))
      exact c.valid (show (G.induce ({u, v} : Set (Fin n))ᶜ).Adj ⟨p, hp_in⟩ ⟨q, hq_in⟩ from hpq) heq

end Erdos628DCEdgeCriticalAndLift
