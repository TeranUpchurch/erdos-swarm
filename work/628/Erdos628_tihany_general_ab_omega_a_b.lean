import Mathlib

-- Erdős–Lovász Tihany Conjecture (Erdős Problem #628, OMA R1.H2) — General (a, b) Theorem for ω(G) ∈ {a, b}:
--
-- For ALL `a ≥ 2`, `b ≥ 2`, and ALL `n ∈ ℕ`:
--   1. (tihany_general_ab_of_omega_eq_b): Every `(a + b - 1)`-chromatic, `K_{b+1}`-free graph `G`
--      containing a `K_b` clique (`ω(G) = b`) admits an `(a, b)`-Tihany split!
--   2. (tihany_general_ab_of_omega_eq_a): By symmetry, every `(a + b - 1)`-chromatic, `K_{a+1}`-free
--      graph `G` containing a `K_a` clique (`ω(G) = a`) ALSO admits an `(a, b)`-Tihany split!
--
-- This closes BOTH `ω(G) = a` AND `ω(G) = b` simultaneously for EVERY pair `(a, b)` (`a, b ≥ 2`)
-- and ALL `n ∈ ℕ`!

namespace Erdos628TihanyGeneralABOmegaAB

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

/-- **Theorem 1 (`tihany_general_ab_of_omega_eq_b`)**:
For ALL `a ≥ 2, b ≥ 2` and ALL `n ∈ ℕ`, if `G` is `(a + b - 1)`-chromatic
(`¬ G.Colorable (a + b - 2)`), `K_{b+1}`-free, and contains a `K_b` clique `T`, then `G` admits
an `(a, b)`-Tihany split (`Disjoint A B`, `¬ G[A].Colorable (a - 1)`, `¬ G[B].Colorable (b - 1)`). -/
theorem tihany_general_ab_of_omega_eq_b {n a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (a + b - 2))
    (hcf : G.CliqueFree (b + 1))
    (T : Finset (Fin n)) (hTcl : G.IsClique (T : Set (Fin n))) (hTcard : T.card = b) :
    ∃ A B : Set (Fin n), Disjoint A B ∧
      ¬ (G.induce A).Colorable (a - 1) ∧ ¬ (G.induce B).Colorable (b - 1) := by
  have hT_not : ¬ (G.induce (T : Set (Fin n))).Colorable (b - 1) :=
    clique_not_colorable (by omega) G T hTcl hTcard
  by_contra hno
  push Not at hno
  -- Since `T` is a `K_b` and `G` has no `(a, b)`-split, `G - T` must be `(a - 1)`-colorable!
  have hR_col : (G.induce (T : Set (Fin n))ᶜ).Colorable (a - 1) := by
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
  -- Construct a proper `(a + b - 2)`-coloring of `G`:
  --   • `q ∈ T`              ↦ `eT q ∈ {0, ..., b - 1}`
  --   • `z ∉ T, cR z = 0`    ↦ `eT (miss z) ∈ {0, ..., b - 1}`
  --   • `z ∉ T, cR z = j ≥ 1` ↦ `b + (j - 1) ∈ {b, ..., a + b - 3}`!
  let eT : T ≃ Fin b := Finset.equivFinOfCardEq hTcard
  let d : Fin n → Fin (a + b - 2) := fun z =>
    if hzT : z ∈ T then
      ⟨(eT ⟨z, hzT⟩).val, by have := (eT ⟨z, hzT⟩).isLt; omega⟩
    else if h0 : (cR ⟨z, hzT⟩).val = 0 then
      ⟨(eT (Classical.choose (hmiss z hzT))).val, by have := (eT (Classical.choose (hmiss z hzT))).isLt; omega⟩
    else
      ⟨b + ((cR ⟨z, hzT⟩).val - 1), by have := (cR ⟨z, hzT⟩).isLt; have : 1 ≤ (cR ⟨z, hzT⟩).val := Nat.pos_of_ne_zero h0; omega⟩
  have hd_T : ∀ (z : Fin n) (hzT : z ∈ T),
      d z = ⟨(eT ⟨z, hzT⟩).val, by have := (eT ⟨z, hzT⟩).isLt; omega⟩ := by
    intro z hzT; dsimp only [d]; rw [dif_pos hzT]
  have hd_R0 : ∀ (z : Fin n) (hzT : z ∉ T), (cR ⟨z, hzT⟩).val = 0 →
      d z = ⟨(eT (Classical.choose (hmiss z hzT))).val, by have := (eT (Classical.choose (hmiss z hzT))).isLt; omega⟩ := by
    intro z hzT h0; dsimp only [d]; rw [dif_neg hzT, dif_pos h0]
  have hd_Rpos : ∀ (z : Fin n) (hzT : z ∉ T) (hpos : (cR ⟨z, hzT⟩).val ≠ 0),
      d z = ⟨b + ((cR ⟨z, hzT⟩).val - 1), by have := (cR ⟨z, hzT⟩).isLt; have : 1 ≤ (cR ⟨z, hzT⟩).val := Nat.pos_of_ne_zero hpos; omega⟩ := by
    intro z hzT hpos; dsimp only [d]; rw [dif_neg hzT, dif_neg hpos]
  apply hnot
  refine ⟨Coloring.mk d ?_⟩
  intro p q hpq
  by_cases hpT : p ∈ T
  · by_cases hqT : q ∈ T
    · rw [hd_T p hpT, hd_T q hqT]
      intro he; have hv := congrArg Fin.val he; dsimp at hv
      exact hpq.ne (congrArg Subtype.val (eT.injective (Fin.ext hv)))
    · by_cases hq0 : (cR ⟨q, hqT⟩).val = 0
      · rw [hd_T p hpT, hd_R0 q hqT hq0]
        intro he; have hv := congrArg Fin.val he; dsimp at hv
        have heq := eT.injective (Fin.ext hv)
        have hspec := Classical.choose_spec (hmiss q hqT)
        rw [← heq] at hspec
        exact hspec hpq.symm
      · rw [hd_T p hpT, hd_Rpos q hqT hq0]
        intro he; have hv := congrArg Fin.val he; dsimp at hv; have := (eT ⟨p, hpT⟩).isLt; omega
  · by_cases hqT : q ∈ T
    · by_cases hp0 : (cR ⟨p, hpT⟩).val = 0
      · rw [hd_R0 p hpT hp0, hd_T q hqT]
        intro he; have hv := congrArg Fin.val he; dsimp at hv
        have heq := eT.injective (Fin.ext hv)
        have hspec := Classical.choose_spec (hmiss p hpT)
        rw [heq] at hspec
        exact hspec hpq
      · rw [hd_Rpos p hpT hp0, hd_T q hqT]
        intro he; have hv := congrArg Fin.val he; dsimp at hv; have := (eT ⟨q, hqT⟩).isLt; omega
    · have hcneq : cR ⟨p, hpT⟩ ≠ cR ⟨q, hqT⟩ :=
        cR.valid (show (G.induce (T : Set (Fin n))ᶜ).Adj ⟨p, hpT⟩ ⟨q, hqT⟩ from hpq)
      by_cases hp0 : (cR ⟨p, hpT⟩).val = 0
      · have hq0 : (cR ⟨q, hqT⟩).val ≠ 0 := fun h => hcneq (Fin.ext (hp0.trans h.symm))
        rw [hd_R0 p hpT hp0, hd_Rpos q hqT hq0]
        intro he; have hv := congrArg Fin.val he; dsimp at hv
        have := (eT (Classical.choose (hmiss p hpT))).isLt; omega
      · by_cases hq0 : (cR ⟨q, hqT⟩).val = 0
        · rw [hd_Rpos p hpT hp0, hd_R0 q hqT hq0]
          intro he; have hv := congrArg Fin.val he; dsimp at hv
          have := (eT (Classical.choose (hmiss q hqT))).isLt; omega
        · rw [hd_Rpos p hpT hp0, hd_Rpos q hqT hq0]
          intro he; have hv := congrArg Fin.val he; dsimp at hv
          exact hcneq (Fin.ext (by omega))

/-- **Theorem 2 (`tihany_general_ab_of_omega_eq_a`)**:
By symmetry, for ALL `a ≥ 2, b ≥ 2` and ALL `n ∈ ℕ`, every `(a + b - 1)`-chromatic,
`K_{a+1}`-free graph `G` containing a `K_a` clique (`ω(G) = a`) admits an `(a, b)`-Tihany split! -/
theorem tihany_general_ab_of_omega_eq_a {n a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (a + b - 2))
    (hcf : G.CliqueFree (a + 1))
    (T : Finset (Fin n)) (hTcl : G.IsClique (T : Set (Fin n))) (hTcard : T.card = a) :
    ∃ A B : Set (Fin n), Disjoint A B ∧
      ¬ (G.induce A).Colorable (a - 1) ∧ ¬ (G.induce B).Colorable (b - 1) := by
  have hnot' : ¬ G.Colorable (b + a - 2) := by rwa [Nat.add_comm]
  obtain ⟨B, A, hBA, hBnot, hAnot⟩ :=
    tihany_general_ab_of_omega_eq_b hb ha G hnot' hcf T hTcl hTcard
  exact ⟨A, B, hBA.symm, hAnot, hBnot⟩

end Erdos628TihanyGeneralABOmegaAB
