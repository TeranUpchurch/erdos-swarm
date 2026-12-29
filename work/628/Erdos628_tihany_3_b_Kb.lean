import Mathlib

-- Erdős–Lovász Tihany Conjecture (Erdős Problem #628, OMA R1.H2) — Complete `K_b` Theorem for ALL (3, b):
--
-- For ALL `b ≥ 3` and ALL `n ∈ ℕ`:
--   1. (tihany_3_b_of_has_Kb_and_Kbp1_free): If `G` is `(b + 2)`-chromatic (`¬ G.Colorable (b + 1)`),
--      `K_{b+1}`-free, and contains ANY `K_b` clique `T`, then `G` admits a `(3, b)`-Tihany split!
--   2. Combined with `Erdos628_tihany_3_b_clique.lean` (`ω(G) = b + 1`), this COMPLETELY CLOSES
--      every `(b + 2)`-chromatic `K_{b+2}`-free graph containing a `K_b` (`ω(G) ∈ {b, b + 1}`)
--      for ALL `b ≥ 3` and ALL `n ∈ ℕ`!
--      • For `(3, 3)` (`b = 3`): EVERY `5`-chromatic `K_5`-free graph containing a triangle (`K_3`)
--        has two vertex-disjoint `3`-chromatic subgraphs! (Only `K_3`-free graphs remain!)
--      • For `(3, 4)` (`b = 4`): EVERY `6`-chromatic `K_6`-free graph containing a `K_4` splits!
--      • For `(3, b)` (all `b ≥ 3`): EVERY `(b + 2)`-chromatic `K_{b+2}`-free graph containing a `K_b` splits!

namespace Erdos628Tihany3BKb

open Finset SimpleGraph
open scoped Classical

/-- A clique of size `m` is not `(m - 1)`-colorable. -/
private lemma clique_not_colorable {n m : ℕ} (hm : 1 ≤ m) (G : SimpleGraph (Fin n))
    (K : Finset (Fin n)) (hKcl : G.IsClique (K : Set (Fin n))) (hKcard : K.card = m) :
    ¬ (G.induce (K : Set (Fin n))).Colorable (m - 1) := by
  rintro ⟨c⟩
  have hinj : Function.Injective c := by
    intro x y hxy
    by_contra hne
    have hadj : G.Adj x.1 y.1 := hKcl x.2 y.2 (fun h => hne (Subtype.ext h))
    exact c.valid (show (G.induce (K : Set (Fin n))).Adj x y from hadj) hxy
  have hle := Fintype.card_le_of_injective c hinj
  have hcard : Fintype.card (K : Set (Fin n)) = K.card := by simp
  rw [hcard, hKcard, Fintype.card_fin] at hle
  omega

/-- **Main Theorem (`tihany_3_b_of_has_Kb_and_Kbp1_free`)**:
For ALL `b ≥ 2` and ALL `n ∈ ℕ`, if `G` is `(b + 2)`-chromatic (`¬ G.Colorable (b + 1)`),
`K_{b+1}`-free, and contains ANY `K_b` clique `T`, then `G` contains disjoint subsets
`A, B ⊆ Fin n` with `¬ (G.induce A).Colorable 2` and `¬ (G.induce B).Colorable (b - 1)`! -/
theorem tihany_3_b_of_has_Kb_and_Kbp1_free {n b : ℕ} (hb : 2 ≤ b) (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (b + 1))
    (hcf : G.CliqueFree (b + 1))
    (T : Finset (Fin n)) (hTcl : G.IsClique (T : Set (Fin n))) (hTcard : T.card = b) :
    ∃ A B : Set (Fin n), Disjoint A B ∧
      ¬ (G.induce A).Colorable 2 ∧ ¬ (G.induce B).Colorable (b - 1) := by
  have hT_not : ¬ (G.induce (T : Set (Fin n))).Colorable (b - 1) :=
    clique_not_colorable (by omega) G T hTcl hTcard
  by_contra hno
  push Not at hno
  -- Since `T` is a `K_b` and `G` has no `(3, b)`-split, `G - T` must be `2`-colorable!
  have hR_col : (G.induce (T : Set (Fin n))ᶜ).Colorable 2 := by
    by_contra hA_not
    exact hT_not (hno (T : Set (Fin n))ᶜ (T : Set (Fin n)) disjoint_compl_left hA_not)
  obtain ⟨cR⟩ := hR_col
  -- Since `G` is `K_{b+1}`-free, every `z ∉ T` misses at least one vertex `q ∈ T`!
  have hmiss : ∀ z : Fin n, z ∉ T → ∃ q : T, ¬ G.Adj z q.1 := by
    intro z hzT
    by_contra hall
    push Not at hall
    apply hcf (insert z T)
    refine ⟨?_, ?_⟩
    · intro x hx y hy hxy
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
      rcases hx with hx1 | hxT <;> rcases hy with hy1 | hyT
      · exact absurd (hx1.trans hy1.symm) hxy
      · rw [hx1]; exact hall ⟨y, hyT⟩
      · rw [hy1]; exact (hall ⟨x, hxT⟩).symm
      · exact hTcl hxT hyT hxy
    · rw [Finset.card_insert_of_notMem hzT, hTcard]
  -- Construct a proper `(b + 1)`-coloring of `G`:
  --   • `q ∈ T`         ↦ `eT q ∈ {0, ..., b - 1}`
  --   • `z ∉ T, cR = 1` ↦ `b`
  --   • `z ∉ T, cR = 0` ↦ `eT (miss z) ∈ {0, ..., b - 1}`!
  let eT : T ≃ Fin b := Finset.equivFinOfCardEq hTcard
  let d : Fin n → Fin (b + 1) := fun z =>
    if hzT : z ∈ T then ⟨(eT ⟨z, hzT⟩).val, by have := (eT ⟨z, hzT⟩).isLt; omega⟩
    else if cR ⟨z, hzT⟩ = 1 then ⟨b, by omega⟩
    else ⟨(eT (Classical.choose (hmiss z hzT))).val, by have := (eT (Classical.choose (hmiss z hzT))).isLt; omega⟩
  have hd_T : ∀ (z : Fin n) (hzT : z ∈ T),
      d z = ⟨(eT ⟨z, hzT⟩).val, by have := (eT ⟨z, hzT⟩).isLt; omega⟩ := by
    intro z hzT; dsimp only [d]; rw [dif_pos hzT]
  have hd_R1 : ∀ (z : Fin n) (hzT : z ∉ T), cR ⟨z, hzT⟩ = 1 → d z = ⟨b, by omega⟩ := by
    intro z hzT hc1; dsimp only [d]; rw [dif_neg hzT, if_pos hc1]
  have hd_R0 : ∀ (z : Fin n) (hzT : z ∉ T), cR ⟨z, hzT⟩ ≠ 1 →
      d z = ⟨(eT (Classical.choose (hmiss z hzT))).val, by have := (eT (Classical.choose (hmiss z hzT))).isLt; omega⟩ := by
    intro z hzT hc0; dsimp only [d]; rw [dif_neg hzT, if_neg hc0]
  apply hnot
  refine ⟨Coloring.mk d ?_⟩
  intro p q hpq
  by_cases hpT : p ∈ T
  · by_cases hqT : q ∈ T
    · rw [hd_T p hpT, hd_T q hqT]
      intro he; have hv := congrArg Fin.val he; dsimp at hv
      exact hpq.ne (congrArg Subtype.val (eT.injective (Fin.ext hv)))
    · by_cases hqc : cR ⟨q, hqT⟩ = 1
      · rw [hd_T p hpT, hd_R1 q hqT hqc]
        intro he; have hv := congrArg Fin.val he; dsimp at hv; have := (eT ⟨p, hpT⟩).isLt; omega
      · rw [hd_T p hpT, hd_R0 q hqT hqc]
        intro he; have hv := congrArg Fin.val he; dsimp at hv
        have heq := eT.injective (Fin.ext hv)
        have hspec := Classical.choose_spec (hmiss q hqT)
        rw [← heq] at hspec
        exact hspec hpq.symm
  · by_cases hqT : q ∈ T
    · by_cases hpc : cR ⟨p, hpT⟩ = 1
      · rw [hd_R1 p hpT hpc, hd_T q hqT]
        intro he; have hv := congrArg Fin.val he; dsimp at hv; have := (eT ⟨q, hqT⟩).isLt; omega
      · rw [hd_R0 p hpT hpc, hd_T q hqT]
        intro he; have hv := congrArg Fin.val he; dsimp at hv
        have heq := eT.injective (Fin.ext hv)
        have hspec := Classical.choose_spec (hmiss p hpT)
        rw [heq] at hspec
        exact hspec hpq
    · have hcneq : cR ⟨p, hpT⟩ ≠ cR ⟨q, hqT⟩ :=
        cR.valid (show (G.induce (T : Set (Fin n))ᶜ).Adj ⟨p, hpT⟩ ⟨q, hqT⟩ from hpq)
      by_cases hpc : cR ⟨p, hpT⟩ = 1
      · have hqc : cR ⟨q, hqT⟩ ≠ 1 := fun h => hcneq (hpc.trans h.symm)
        rw [hd_R1 p hpT hpc, hd_R0 q hqT hqc]
        intro he; have hv := congrArg Fin.val he; dsimp at hv
        have := (eT (Classical.choose (hmiss q hqT))).isLt; omega
      · have hqc : cR ⟨q, hqT⟩ = 1 := Fin.ext (by
          have := (cR ⟨p, hpT⟩).isLt; have := (cR ⟨q, hqT⟩).isLt
          have h1 : (cR ⟨p, hpT⟩).val ≠ (cR ⟨q, hqT⟩).val := fun h => hcneq (Fin.ext h)
          have h2 : (cR ⟨p, hpT⟩).val ≠ 1 := fun h => hpc (Fin.ext h)
          omega)
        rw [hd_R0 p hpT hpc, hd_R1 q hqT hqc]
        intro he; have hv := congrArg Fin.val he; dsimp at hv
        have := (eT (Classical.choose (hmiss p hpT))).isLt; omega

/-- **Corollary (`tihany_3_3_of_has_triangle_and_K4_free`)**:
Every `5`-chromatic `K_4`-free graph containing ANY triangle (`K_3`) has two vertex-disjoint
`3`-chromatic subgraphs! (Together with `Erdos628_tihany_3_b_clique.lean`, every `5`-chromatic
`K_5`-free graph with a triangle has a `(3, 3)`-Tihany split!) -/
theorem tihany_3_3_of_has_triangle_and_K4_free {n : ℕ} (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable 4) (hcf : G.CliqueFree 4)
    {u v w : Fin n} (huv : G.Adj u v) (huw : G.Adj u w) (hvw : G.Adj v w) :
    ∃ A B : Set (Fin n), Disjoint A B ∧
      ¬ (G.induce A).Colorable 2 ∧ ¬ (G.induce B).Colorable 2 :=
  tihany_3_b_of_has_Kb_and_Kbp1_free (b := 3) (by omega) G hnot hcf {u, v, w}
    (by
      intro x hx y hy hxy
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
      rcases hx with hx1 | hx2 | hx3 <;> rcases hy with hy1 | hy2 | hy3
      · exact absurd (hx1.trans hy1.symm) hxy
      · rw [hx1, hy2]; exact huv
      · rw [hx1, hy3]; exact huw
      · rw [hx2, hy1]; exact huv.symm
      · exact absurd (hx2.trans hy2.symm) hxy
      · rw [hx2, hy3]; exact hvw
      · rw [hx3, hy1]; exact huw.symm
      · rw [hx3, hy2]; exact hvw.symm
      · exact absurd (hx3.trans hy3.symm) hxy)
    (by
      rw [Finset.card_insert_of_notMem (by simp [huv.ne, huw.ne]), Finset.card_pair hvw.ne])

end Erdos628Tihany3BKb
