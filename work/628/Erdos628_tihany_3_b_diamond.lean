import Mathlib

-- Erdős–Lovász Tihany Conjecture (Erdős Problem #628, OMA R1.H2) — K_{b+1}^- (Diamond) Theorem for ALL (3, b):
--
-- For ALL `b ≥ 3` and ALL `n ∈ ℕ`:
-- If `G` is `(b + 2)`-chromatic (`¬ G.Colorable (b + 1)`), `K_{b+1}`-free, and contains a `K_{b+1}^-`
-- (a clique `C` of size `b - 1` together with two distinct vertices `w₁, w₂ ∉ C` both adjacent to
-- every vertex of `C`), then `G` admits a `(3, b)`-Tihany split:
-- two disjoint vertex sets `A, B ⊆ V(G)` with `¬ (G.induce A).Colorable 2` and `¬ (G.induce B).Colorable (b - 1)`!
--
-- Combined with `Erdos628_tihany_3_b_clique.lean` (`ω(G) = b + 1`), this closes BOTH `K_{b+1}` AND
-- `K_{b+1}^-` simultaneously for ALL `b ≥ 3` (`(3, 3), (3, 4), (3, 5), ...`) and ALL `n ∈ ℕ`!
-- In particular, for `(3, 3)` (`b = 3`), every `5`-chromatic `K_5`-free graph containing a `K_4`
-- OR a diamond `K_4^-` has two vertex-disjoint `3`-chromatic subgraphs!

namespace Erdos628Tihany3BDiamond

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

/-- **Main Theorem (`tihany_3_b_of_has_diamond`)**:
For ALL `b ≥ 3` and ALL `n ∈ ℕ`, if `G` is `(b + 2)`-chromatic (`¬ G.Colorable (b + 1)`),
`K_{b+1}`-free, and contains a `K_{b+1}^-` (`C` a `(b - 1)`-clique, `w₁ ≠ w₂ ∉ C` both complete to `C`),
then `G` contains disjoint subsets `A, B ⊆ Fin n` with `¬ (G.induce A).Colorable 2` and
`¬ (G.induce B).Colorable (b - 1)`. -/
theorem tihany_3_b_of_has_diamond {n b : ℕ} (hb : 3 ≤ b) (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (b + 1))
    (hcf : G.CliqueFree (b + 1))
    (C : Finset (Fin n)) (hCcl : G.IsClique (C : Set (Fin n))) (hCcard : C.card = b - 1)
    {w₁ w₂ : Fin n} (hw12 : w₁ ≠ w₂) (hw₁C : w₁ ∉ C) (hw₂C : w₂ ∉ C)
    (hw₁adj : ∀ q ∈ C, G.Adj w₁ q) (hw₂adj : ∀ q ∈ C, G.Adj w₂ q) :
    ∃ A B : Set (Fin n), Disjoint A B ∧
      ¬ (G.induce A).Colorable 2 ∧ ¬ (G.induce B).Colorable (b - 1) := by
  -- First, `w₁` and `w₂` cannot be adjacent (else `insert w₁ (insert w₂ C)` is a `K_{b+1}`!).
  have hnw12 : ¬ G.Adj w₁ w₂ := by
    intro hadj
    let K := insert w₁ (insert w₂ C)
    have hw₁_not : w₁ ∉ insert w₂ C := by
      intro h; rcases Finset.mem_insert.mp h with rfl | hC
      · exact hw12 rfl
      · exact hw₁C hC
    apply hcf K
    refine ⟨?_, ?_⟩
    · intro x hx y hy hxy
      simp only [K, Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
      rcases hx with hx1 | hx2 | hxC <;> rcases hy with hy1 | hy2 | hyC
      · exact absurd (hx1.trans hy1.symm) hxy
      · rw [hx1, hy2]; exact hadj
      · rw [hx1]; exact hw₁adj y hyC
      · rw [hx2, hy1]; exact hadj.symm
      · exact absurd (hx2.trans hy2.symm) hxy
      · rw [hx2]; exact hw₂adj y hyC
      · rw [hy1]; exact (hw₁adj x hxC).symm
      · rw [hy2]; exact (hw₂adj x hxC).symm
      · exact hCcl hxC hyC hxy
    · rw [Finset.card_insert_of_notMem hw₁_not, Finset.card_insert_of_notMem hw₂C, hCcard]
      omega
  -- Second, `K₁ = insert w₁ C` is a `K_b` clique, so `¬ (G.induce K₁).Colorable (b - 1)`.
  let K₁ : Finset (Fin n) := insert w₁ C
  have hK₁cl : G.IsClique (K₁ : Set (Fin n)) := by
    intro x hx y hy hxy
    simp only [K₁, Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
    rcases hx with hx1 | hxC <;> rcases hy with hy1 | hyC
    · exact absurd (hx1.trans hy1.symm) hxy
    · rw [hx1]; exact hw₁adj y hyC
    · rw [hy1]; exact (hw₁adj x hxC).symm
    · exact hCcl hxC hyC hxy
  have hK₁card : K₁.card = b := by
    rw [Finset.card_insert_of_notMem hw₁C, hCcard]; omega
  have hK₁_not : ¬ (G.induce (K₁ : Set (Fin n))).Colorable (b - 1) :=
    clique_not_colorable (by omega) G K₁ hK₁cl hK₁card
  -- Suppose for contradiction that `G` has NO `(3, b)`-split.
  by_contra hno
  push Not at hno
  -- Then `G - K₁` must be `2`-colorable!
  have hR_col : (G.induce (K₁ : Set (Fin n))ᶜ).Colorable 2 := by
    by_contra hA_not
    exact hK₁_not (hno (K₁ : Set (Fin n))ᶜ (K₁ : Set (Fin n)) disjoint_compl_left hA_not)
  obtain ⟨cR⟩ := hR_col
  -- Let `D = insert w₁ (insert w₂ C)` and `eC : C ≃ Fin (b - 1)`.
  let eC : C ≃ Fin (b - 1) := Finset.equivFinOfCardEq hCcard
  -- Helper: any vertex `z ∉ D` that is complete to `C` cannot be adjacent to `w₁` or `w₂`!
  have hno_w1 : ∀ z : Fin n, z ∉ C → (∀ q ∈ C, G.Adj z q) → ¬ G.Adj z w₁ := by
    intro z hzC hzadj hzw1
    have hzw1_ne : z ≠ w₁ := hzw1.ne
    let K := insert z (insert w₁ C)
    have hz_not : z ∉ insert w₁ C := by
      intro h; rcases Finset.mem_insert.mp h with rfl | hC
      · exact hzw1_ne rfl
      · exact hzC hC
    apply hcf K
    refine ⟨?_, ?_⟩
    · intro x hx y hy hxy
      simp only [K, Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
      rcases hx with hx1 | hx2 | hxC <;> rcases hy with hy1 | hy2 | hyC
      · exact absurd (hx1.trans hy1.symm) hxy
      · rw [hx1, hy2]; exact hzw1
      · rw [hx1]; exact hzadj y hyC
      · rw [hx2, hy1]; exact hzw1.symm
      · exact absurd (hx2.trans hy2.symm) hxy
      · rw [hx2]; exact hw₁adj y hyC
      · rw [hy1]; exact (hzadj x hxC).symm
      · rw [hy2]; exact (hw₁adj x hxC).symm
      · exact hCcl hxC hyC hxy
    · rw [Finset.card_insert_of_notMem hz_not, Finset.card_insert_of_notMem hw₁C, hCcard]
      omega
  have hno_w2 : ∀ z : Fin n, z ∉ C → (∀ q ∈ C, G.Adj z q) → ¬ G.Adj z w₂ := by
    intro z hzC hzadj hzw2
    have hzw2_ne : z ≠ w₂ := hzw2.ne
    let K := insert z (insert w₂ C)
    have hz_not : z ∉ insert w₂ C := by
      intro h; rcases Finset.mem_insert.mp h with rfl | hC
      · exact hzw2_ne rfl
      · exact hzC hC
    apply hcf K
    refine ⟨?_, ?_⟩
    · intro x hx y hy hxy
      simp only [K, Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
      rcases hx with hx1 | hx2 | hxC <;> rcases hy with hy1 | hy2 | hyC
      · exact absurd (hx1.trans hy1.symm) hxy
      · rw [hx1, hy2]; exact hzw2
      · rw [hx1]; exact hzadj y hyC
      · rw [hx2, hy1]; exact hzw2.symm
      · exact absurd (hx2.trans hy2.symm) hxy
      · rw [hx2]; exact hw₂adj y hyC
      · rw [hy1]; exact (hzadj x hxC).symm
      · rw [hy2]; exact (hw₂adj x hxC).symm
      · exact hCcl hxC hyC hxy
    · rw [Finset.card_insert_of_notMem hz_not, Finset.card_insert_of_notMem hw₂C, hCcard]
      omega
  -- Construct a proper `(b + 1)`-coloring `d : Fin n → Fin (b + 1)` of `G`!
  --   • `q ∈ C`        ↦ `eC q` (`0 .. b - 2`)
  --   • `w₁, w₂`       ↦ `b - 1`
  --   • `z ∉ D, cR=1`  ↦ `b`
  --   • `z ∉ D, cR=0`  ↦ `eC q` if `∃ q ∈ C, ¬ G.Adj z q`, else `b - 1`!
  let d : Fin n → Fin (b + 1) := fun z =>
    if hzC : z ∈ C then ⟨(eC ⟨z, hzC⟩).val, by have := (eC ⟨z, hzC⟩).isLt; omega⟩
    else if hzw : z = w₁ ∨ z = w₂ then ⟨b - 1, by omega⟩
    else
      have hzK1 : z ∈ (K₁ : Set (Fin n))ᶜ := by
        intro hmem
        simp only [K₁, Finset.mem_coe, Finset.mem_insert] at hmem
        rcases hmem with rfl | hC
        · exact hzw (Or.inl rfl)
        · exact hzC hC
      if cR ⟨z, hzK1⟩ = 1 then ⟨b, by omega⟩
      else if hmiss : ∃ q : C, ¬ G.Adj z q.1 then
        ⟨(eC (Classical.choose hmiss)).val, by have := (eC (Classical.choose hmiss)).isLt; omega⟩
      else ⟨b - 1, by omega⟩
  -- Helper lemmas for `d`:
  have hd_C : ∀ (z : Fin n) (hzC : z ∈ C),
      d z = ⟨(eC ⟨z, hzC⟩).val, by have := (eC ⟨z, hzC⟩).isLt; omega⟩ := by
    intro z hzC; dsimp only [d]; rw [dif_pos hzC]
  have hd_w : ∀ z : Fin n, z = w₁ ∨ z = w₂ → d z = ⟨b - 1, by omega⟩ := by
    intro z hzw
    have hzC : z ∉ C := by rcases hzw with rfl | rfl; exact hw₁C; exact hw₂C
    dsimp only [d]; rw [dif_neg hzC, dif_pos hzw]
  have hd_R1 : ∀ (z : Fin n) (hzC : z ∉ C) (hzw : ¬ (z = w₁ ∨ z = w₂))
      (hzK1 : z ∈ (K₁ : Set (Fin n))ᶜ), cR ⟨z, hzK1⟩ = 1 → d z = ⟨b, by omega⟩ := by
    intro z hzC hzw hzK1 hc1
    dsimp only [d]; rw [dif_neg hzC, dif_neg hzw, if_pos hc1]
  have hd_R0_lt : ∀ (z : Fin n) (hzC : z ∉ C) (hzw : ¬ (z = w₁ ∨ z = w₂))
      (hzK1 : z ∈ (K₁ : Set (Fin n))ᶜ), cR ⟨z, hzK1⟩ ≠ 1 → (d z).val < b := by
    intro z hzC hzw hzK1 hc0
    dsimp only [d]; rw [dif_neg hzC, dif_neg hzw, if_neg hc0]
    split_ifs with hmiss
    · dsimp; have := (eC (Classical.choose hmiss)).isLt; omega
    · dsimp; omega
  apply hnot
  refine ⟨Coloring.mk d ?_⟩
  intro p q hpq
  -- Helper for an edge between `r ∉ D` (`cR = 0`) and `s ∈ C ∪ {w₁, w₂}`:
  have hR0_vs_C : ∀ (r : Fin n) (hrC : r ∉ C) (hrw : ¬ (r = w₁ ∨ r = w₂))
      (hrK1 : r ∈ (K₁ : Set (Fin n))ᶜ), cR ⟨r, hrK1⟩ ≠ 1 →
      ∀ (s : Fin n) (hsC : s ∈ C), G.Adj r s → d r ≠ d s := by
    intro r hrC hrw hrK1 hrc0 s hsC hrs
    rw [hd_C s hsC]
    dsimp only [d]; rw [dif_neg hrC, dif_neg hrw, if_neg hrc0]
    split_ifs with hmiss
    · intro he
      have hv := congrArg Fin.val he; dsimp at hv
      have heq := eC.injective (Fin.ext hv)
      have hspec := Classical.choose_spec hmiss
      rw [heq] at hspec
      exact hspec hrs
    · intro he; have hv := congrArg Fin.val he; dsimp at hv; have := (eC ⟨s, hsC⟩).isLt; omega
  have hR0_vs_w : ∀ (r : Fin n) (hrC : r ∉ C) (hrw : ¬ (r = w₁ ∨ r = w₂))
      (hrK1 : r ∈ (K₁ : Set (Fin n))ᶜ), cR ⟨r, hrK1⟩ ≠ 1 →
      ∀ (s : Fin n), (s = w₁ ∨ s = w₂) → G.Adj r s → d r ≠ d s := by
    intro r hrC hrw hrK1 hrc0 s hsw hrs
    rw [hd_w s hsw]
    dsimp only [d]; rw [dif_neg hrC, dif_neg hrw, if_neg hrc0]
    split_ifs with hmiss
    · intro he; have hv := congrArg Fin.val he; dsimp at hv; have := (eC (Classical.choose hmiss)).isLt; omega
    · push Not at hmiss
      have hall : ∀ q ∈ C, G.Adj r q := fun q hq => hmiss ⟨q, hq⟩
      rcases hsw with rfl | rfl
      · exact absurd hrs (hno_w1 r hrC hall)
      · exact absurd hrs (hno_w2 r hrC hall)
  -- Case split on `p` and `q` in `C`, `{w₁, w₂}`, or `R`:
  by_cases hpC : p ∈ C
  · by_cases hqC : q ∈ C
    · rw [hd_C p hpC, hd_C q hqC]
      intro he; have hv := congrArg Fin.val he; dsimp at hv
      exact hpq.ne (congrArg Subtype.val (eC.injective (Fin.ext hv)))
    · by_cases hqw : q = w₁ ∨ q = w₂
      · rw [hd_C p hpC, hd_w q hqw]
        intro he; have hv := congrArg Fin.val he; dsimp at hv; have := (eC ⟨p, hpC⟩).isLt; omega
      · have hqK1 : q ∈ (K₁ : Set (Fin n))ᶜ := by
          intro hmem; simp only [K₁, Finset.mem_coe, Finset.mem_insert] at hmem
          rcases hmem with rfl | hC; exact hqw (Or.inl rfl); exact hqC hC
        by_cases hqc : cR ⟨q, hqK1⟩ = 1
        · rw [hd_C p hpC, hd_R1 q hqC hqw hqK1 hqc]
          intro he; have hv := congrArg Fin.val he; dsimp at hv; have := (eC ⟨p, hpC⟩).isLt; omega
        · exact (hR0_vs_C q hqC hqw hqK1 hqc p hpC hpq.symm).symm
  · by_cases hpw : p = w₁ ∨ p = w₂
    · by_cases hqC : q ∈ C
      · rw [hd_w p hpw, hd_C q hqC]
        intro he; have hv := congrArg Fin.val he; dsimp at hv; have := (eC ⟨q, hqC⟩).isLt; omega
      · by_cases hqw : q = w₁ ∨ q = w₂
        · rcases hpw with rfl | rfl <;> rcases hqw with rfl | rfl
          · exact absurd rfl hpq.ne
          · exact absurd hpq hnw12
          · exact absurd hpq.symm hnw12
          · exact absurd rfl hpq.ne
        · have hqK1 : q ∈ (K₁ : Set (Fin n))ᶜ := by
            intro hmem; simp only [K₁, Finset.mem_coe, Finset.mem_insert] at hmem
            rcases hmem with rfl | hC; exact hqw (Or.inl rfl); exact hqC hC
          by_cases hqc : cR ⟨q, hqK1⟩ = 1
          · rw [hd_w p hpw, hd_R1 q hqC hqw hqK1 hqc]
            intro he; have hv := congrArg Fin.val he; dsimp at hv; omega
          · exact (hR0_vs_w q hqC hqw hqK1 hqc p hpw hpq.symm).symm
    · have hpK1 : p ∈ (K₁ : Set (Fin n))ᶜ := by
        intro hmem; simp only [K₁, Finset.mem_coe, Finset.mem_insert] at hmem
        rcases hmem with rfl | hC; exact hpw (Or.inl rfl); exact hpC hC
      by_cases hqC : q ∈ C
      · by_cases hpc : cR ⟨p, hpK1⟩ = 1
        · rw [hd_R1 p hpC hpw hpK1 hpc, hd_C q hqC]
          intro he; have hv := congrArg Fin.val he; dsimp at hv; have := (eC ⟨q, hqC⟩).isLt; omega
        · exact hR0_vs_C p hpC hpw hpK1 hpc q hqC hpq
      · by_cases hqw : q = w₁ ∨ q = w₂
        · by_cases hpc : cR ⟨p, hpK1⟩ = 1
          · rw [hd_R1 p hpC hpw hpK1 hpc, hd_w q hqw]
            intro he; have hv := congrArg Fin.val he; dsimp at hv; omega
          · exact hR0_vs_w p hpC hpw hpK1 hpc q hqw hpq
        · have hqK1 : q ∈ (K₁ : Set (Fin n))ᶜ := by
            intro hmem; simp only [K₁, Finset.mem_coe, Finset.mem_insert] at hmem
            rcases hmem with rfl | hC; exact hqw (Or.inl rfl); exact hqC hC
          have hcneq : cR ⟨p, hpK1⟩ ≠ cR ⟨q, hqK1⟩ :=
            cR.valid (show (G.induce (K₁ : Set (Fin n))ᶜ).Adj ⟨p, hpK1⟩ ⟨q, hqK1⟩ from hpq)
          by_cases hpc : cR ⟨p, hpK1⟩ = 1
          · have hqc : cR ⟨q, hqK1⟩ ≠ 1 := fun h => hcneq (hpc.trans h.symm)
            rw [hd_R1 p hpC hpw hpK1 hpc]
            have hlt := hd_R0_lt q hqC hqw hqK1 hqc
            intro he; have hv := congrArg Fin.val he; dsimp at hv; omega
          · have hqc : cR ⟨q, hqK1⟩ = 1 := Fin.ext (by
              have := (cR ⟨p, hpK1⟩).isLt; have := (cR ⟨q, hqK1⟩).isLt
              have h1 : (cR ⟨p, hpK1⟩).val ≠ (cR ⟨q, hqK1⟩).val := fun h => hcneq (Fin.ext h)
              have h2 : (cR ⟨p, hpK1⟩).val ≠ 1 := fun h => hpc (Fin.ext h)
              omega)
            rw [hd_R1 q hqC hqw hqK1 hqc]
            have hlt := hd_R0_lt p hpC hpw hpK1 hpc
            intro he; have hv := congrArg Fin.val he; dsimp at hv; omega

end Erdos628Tihany3BDiamond
