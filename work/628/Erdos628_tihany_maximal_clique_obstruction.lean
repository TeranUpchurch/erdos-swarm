import Mathlib

-- Erdős–Lovász Tihany Conjecture (Erdős Problem #628, OMA R1.H2) — Maximal Clique Obstruction for ALL (a, b):
--
-- Strengthens `Erdos628_tihany_general_ab_omega_a_b.lean` from a global `CliqueFree` assumption to a
-- LOCAL maximal-clique theorem for ALL `a ≥ 2, b ≥ 2` and ALL `n ∈ ℕ`:
--   1. (every_Kb_extends_to_Kbp1): In ANY `(a + b - 1)`-chromatic graph `G` with NO `(a, b)`-Tihany
--      split, EVERY `K_b` clique `T` MUST extend to a `K_{b+1}` clique (`∃ z ∉ T, ∀ q ∈ T, G.Adj z q`)!
--   2. (every_Ka_extends_to_Kap1): Symmetrically, EVERY `K_a` clique `T` MUST extend to a `K_{a+1}`!
--      (In particular, in any `(3, 5)` counterexample at `ω = 4`, EVERY triangle lies in a `K_4`!)
--   3. (compl_Ka_and_common_nbrs_not_colorable): For ANY `K_a` clique `T` in a `K_{a+2}`-free
--      `(a + b - 1)`-chromatic graph with NO `(a, b)`-split (`b ≥ 3`), the common neighborhood
--      `S_T = {z ∉ T | ∀ q ∈ T, G.Adj z q}` is a NONEMPTY INDEPENDENT SET, AND
--      `¬ (G.induce (T ∪ S_T)ᶜ).Colorable (b - 2)`!

namespace Erdos628TihanyMaximalCliqueObstruction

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

/-- **Theorem 1 (`every_Kb_extends_to_Kbp1`)**:
In ANY `(a + b - 1)`-chromatic graph `G` (`a, b ≥ 2`) with NO `(a, b)`-Tihany split,
EVERY `K_b` clique `T` has a common neighbor `z ∉ T` (so `T` extends to a `K_{b+1}`!). -/
theorem every_Kb_extends_to_Kbp1 {n a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (a + b - 2))
    (hno_split : ∀ A B : Set (Fin n), Disjoint A B →
      (G.induce A).Colorable (a - 1) ∨ (G.induce B).Colorable (b - 1))
    (T : Finset (Fin n)) (hTcl : G.IsClique (T : Set (Fin n))) (hTcard : T.card = b) :
    ∃ z : Fin n, z ∉ T ∧ ∀ q ∈ T, G.Adj z q := by
  by_contra hno_ext
  push Not at hno_ext
  have hmiss : ∀ z : Fin n, z ∉ T → ∃ q : T, ¬ G.Adj z q.1 := by
    intro z hzT
    obtain ⟨q, hqT, hnq⟩ := hno_ext z hzT
    exact ⟨⟨q, hqT⟩, hnq⟩
  have hT_not : ¬ (G.induce (T : Set (Fin n))).Colorable (b - 1) :=
    clique_not_colorable (by omega) G T hTcl hTcard
  have hR_col : (G.induce (T : Set (Fin n))ᶜ).Colorable (a - 1) := by
    rcases hno_split (T : Set (Fin n))ᶜ (T : Set (Fin n)) disjoint_compl_left with hA | hB
    · exact hA
    · exact absurd hB hT_not
  obtain ⟨cR⟩ := hR_col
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

/-- **Theorem 2 (`every_Ka_extends_to_Kap1`)**:
Symmetrically, in ANY `(a + b - 1)`-chromatic graph `G` (`a, b ≥ 2`) with NO `(a, b)`-Tihany split,
EVERY `K_a` clique `T` extends to a `K_{a+1}` clique! -/
theorem every_Ka_extends_to_Kap1 {n a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (a + b - 2))
    (hno_split : ∀ A B : Set (Fin n), Disjoint A B →
      (G.induce A).Colorable (a - 1) ∨ (G.induce B).Colorable (b - 1))
    (T : Finset (Fin n)) (hTcl : G.IsClique (T : Set (Fin n))) (hTcard : T.card = a) :
    ∃ z : Fin n, z ∉ T ∧ ∀ q ∈ T, G.Adj z q := by
  have hnot' : ¬ G.Colorable (b + a - 2) := by rwa [Nat.add_comm]
  have hno_split' : ∀ B A : Set (Fin n), Disjoint B A →
      (G.induce B).Colorable (b - 1) ∨ (G.induce A).Colorable (a - 1) :=
    fun B A hBA => (hno_split A B hBA.symm).symm
  exact every_Kb_extends_to_Kbp1 hb ha G hnot' hno_split' T hTcl hTcard

/-- **Theorem 3 (`compl_Ka_and_common_nbrs_not_colorable`)**:
For ANY `K_a` clique `T` in a `K_{a+2}`-free `(a + b - 1)`-chromatic graph (`a ≥ 2, b ≥ 3`),
let `S_T = {z ∉ T | ∀ q ∈ T, G.Adj z q}`. Then `S_T` is an INDEPENDENT SET, AND
`G - (T ∪ S_T)` is NOT `(b - 2)`-colorable! -/
theorem compl_Ka_and_common_nbrs_not_colorable {n a b : ℕ} (ha : 2 ≤ a) (hb : 3 ≤ b)
    (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (a + b - 2))
    (hcf : G.CliqueFree (a + 2))
    (T : Finset (Fin n)) (hTcl : G.IsClique (T : Set (Fin n))) (hTcard : T.card = a) :
    let ST : Finset (Fin n) := Finset.univ.filter (fun z => z ∉ T ∧ ∀ q ∈ T, G.Adj z q)
    (∀ x ∈ ST, ∀ y ∈ ST, ¬ G.Adj x y) ∧
    ¬ (G.induce ((T ∪ ST : Finset (Fin n)) : Set (Fin n))ᶜ).Colorable (b - 2) := by
  intro ST
  have hST_ind : ∀ x ∈ ST, ∀ y ∈ ST, ¬ G.Adj x y := by
    intro x hx y hy hxy
    obtain ⟨hxT, hxadj⟩ := (Finset.mem_filter.mp hx).2
    obtain ⟨hyT, hyadj⟩ := (Finset.mem_filter.mp hy).2
    let K := insert x (insert y T)
    have hx_not : x ∉ insert y T := by
      intro h; rcases Finset.mem_insert.mp h with rfl | hT
      · exact hxy.ne rfl
      · exact hxT hT
    apply hcf K
    refine ⟨?_, ?_⟩
    · intro u hu v hv huv
      simp only [K, Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hu hv
      rcases hu with hu1 | hu2 | huT <;> rcases hv with hv1 | hv2 | hvT
      · exact absurd (hu1.trans hv1.symm) huv
      · rw [hu1, hv2]; exact hxy
      · rw [hu1]; exact hxadj v hvT
      · rw [hu2, hv1]; exact hxy.symm
      · exact absurd (hu2.trans hv2.symm) huv
      · rw [hu2]; exact hyadj v hvT
      · rw [hv1]; exact (hxadj u huT).symm
      · rw [hv2]; exact (hyadj u huT).symm
      · exact hTcl huT hvT huv
    · rw [Finset.card_insert_of_notMem hx_not, Finset.card_insert_of_notMem hyT, hTcard]
  refine ⟨hST_ind, ?_⟩
  rintro ⟨cR⟩
  -- Every `z ∉ T ∪ ST` misses at least one vertex of `T`!
  have hmiss : ∀ z : Fin n, z ∉ T ∪ ST → ∃ q : T, ¬ G.Adj z q.1 := by
    intro z hz
    have hzT : z ∉ T := fun h => hz (Finset.mem_union_left _ h)
    have hzST : z ∉ ST := fun h => hz (Finset.mem_union_right _ h)
    by_contra hall
    push Not at hall
    exact hzST (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzT, fun q hq => hall ⟨q, hq⟩⟩)
  -- Color `T` with `0 .. a - 1`, `ST` with `a`, `cR = 0` with missed color in `0 .. a - 1`,
  -- and `cR = j ≥ 1` with `a + j ∈ {a + 1, ..., a + b - 3}`!
  let eT : T ≃ Fin a := Finset.equivFinOfCardEq hTcard
  let d : Fin n → Fin (a + b - 2) := fun z =>
    if hzT : z ∈ T then
      ⟨(eT ⟨z, hzT⟩).val, by have := (eT ⟨z, hzT⟩).isLt; omega⟩
    else if hzST : z ∈ ST then
      ⟨a, by omega⟩
    else
      have hzU : z ∉ T ∪ ST := by
        intro h; rcases Finset.mem_union.mp h with h1 | h2; exact hzT h1; exact hzST h2
      if h0 : (cR ⟨z, hzU⟩).val = 0 then
        ⟨(eT (Classical.choose (hmiss z hzU))).val, by have := (eT (Classical.choose (hmiss z hzU))).isLt; omega⟩
      else
        ⟨a + (cR ⟨z, hzU⟩).val, by have := (cR ⟨z, hzU⟩).isLt; have : 1 ≤ (cR ⟨z, hzU⟩).val := Nat.pos_of_ne_zero h0; omega⟩
  have hd_T : ∀ (z : Fin n) (hzT : z ∈ T),
      d z = ⟨(eT ⟨z, hzT⟩).val, by have := (eT ⟨z, hzT⟩).isLt; omega⟩ := by
    intro z hzT; dsimp only [d]; rw [dif_pos hzT]
  have hd_ST : ∀ (z : Fin n) (hzST : z ∈ ST), d z = ⟨a, by omega⟩ := by
    intro z hzST
    have hzT : z ∉ T := (Finset.mem_filter.mp hzST).2.1
    dsimp only [d]; rw [dif_neg hzT, dif_pos hzST]
  have hd_R0 : ∀ (z : Fin n) (hzU : z ∉ T ∪ ST), (cR ⟨z, hzU⟩).val = 0 →
      d z = ⟨(eT (Classical.choose (hmiss z hzU))).val, by have := (eT (Classical.choose (hmiss z hzU))).isLt; omega⟩ := by
    intro z hzU h0
    have hzT : z ∉ T := fun h => hzU (Finset.mem_union_left _ h)
    have hzST : z ∉ ST := fun h => hzU (Finset.mem_union_right _ h)
    dsimp only [d]; rw [dif_neg hzT, dif_neg hzST, dif_pos h0]
  have hd_Rpos : ∀ (z : Fin n) (hzU : z ∉ T ∪ ST) (hpos : (cR ⟨z, hzU⟩).val ≠ 0),
      d z = ⟨a + (cR ⟨z, hzU⟩).val, by have := (cR ⟨z, hzU⟩).isLt; have : 1 ≤ (cR ⟨z, hzU⟩).val := Nat.pos_of_ne_zero hpos; omega⟩ := by
    intro z hzU hpos
    have hzT : z ∉ T := fun h => hzU (Finset.mem_union_left _ h)
    have hzST : z ∉ ST := fun h => hzU (Finset.mem_union_right _ h)
    dsimp only [d]; rw [dif_neg hzT, dif_neg hzST, dif_neg hpos]
  apply hnot
  refine ⟨Coloring.mk d ?_⟩
  intro p q hpq
  by_cases hpT : p ∈ T
  · by_cases hqT : q ∈ T
    · rw [hd_T p hpT, hd_T q hqT]
      intro he; have hv := congrArg Fin.val he; dsimp at hv
      exact hpq.ne (congrArg Subtype.val (eT.injective (Fin.ext hv)))
    · by_cases hqST : q ∈ ST
      · rw [hd_T p hpT, hd_ST q hqST]
        intro he; have hv := congrArg Fin.val he; dsimp at hv; have := (eT ⟨p, hpT⟩).isLt; omega
      · have hqU : q ∉ T ∪ ST := by intro h; rcases Finset.mem_union.mp h with h1 | h2; exact hqT h1; exact hqST h2
        by_cases hq0 : (cR ⟨q, hqU⟩).val = 0
        · rw [hd_T p hpT, hd_R0 q hqU hq0]
          intro he; have hv := congrArg Fin.val he; dsimp at hv
          have heq := eT.injective (Fin.ext hv)
          have hspec := Classical.choose_spec (hmiss q hqU)
          rw [← heq] at hspec; exact hspec hpq.symm
        · rw [hd_T p hpT, hd_Rpos q hqU hq0]
          intro he; have hv := congrArg Fin.val he; dsimp at hv; have := (eT ⟨p, hpT⟩).isLt; omega
  · by_cases hpST : p ∈ ST
    · by_cases hqT : q ∈ T
      · rw [hd_ST p hpST, hd_T q hqT]
        intro he; have hv := congrArg Fin.val he; dsimp at hv; have := (eT ⟨q, hqT⟩).isLt; omega
      · by_cases hqST : q ∈ ST
        · exact absurd hpq (hST_ind p hpST q hqST)
        · have hqU : q ∉ T ∪ ST := by intro h; rcases Finset.mem_union.mp h with h1 | h2; exact hqT h1; exact hqST h2
          by_cases hq0 : (cR ⟨q, hqU⟩).val = 0
          · rw [hd_ST p hpST, hd_R0 q hqU hq0]
            intro he; have hv := congrArg Fin.val he; dsimp at hv
            have := (eT (Classical.choose (hmiss q hqU))).isLt; omega
          · rw [hd_ST p hpST, hd_Rpos q hqU hq0]
            intro he; have hv := congrArg Fin.val he; dsimp at hv
            have : 1 ≤ (cR ⟨q, hqU⟩).val := Nat.pos_of_ne_zero hq0; omega
    · have hpU : p ∉ T ∪ ST := by intro h; rcases Finset.mem_union.mp h with h1 | h2; exact hpT h1; exact hpST h2
      by_cases hqT : q ∈ T
      · by_cases hp0 : (cR ⟨p, hpU⟩).val = 0
        · rw [hd_R0 p hpU hp0, hd_T q hqT]
          intro he; have hv := congrArg Fin.val he; dsimp at hv
          have heq := eT.injective (Fin.ext hv)
          have hspec := Classical.choose_spec (hmiss p hpU)
          rw [heq] at hspec; exact hspec hpq
        · rw [hd_Rpos p hpU hp0, hd_T q hqT]
          intro he; have hv := congrArg Fin.val he; dsimp at hv; have := (eT ⟨q, hqT⟩).isLt; omega
      · by_cases hqST : q ∈ ST
        · by_cases hp0 : (cR ⟨p, hpU⟩).val = 0
          · rw [hd_R0 p hpU hp0, hd_ST q hqST]
            intro he; have hv := congrArg Fin.val he; dsimp at hv
            have := (eT (Classical.choose (hmiss p hpU))).isLt; omega
          · rw [hd_Rpos p hpU hp0, hd_ST q hqST]
            intro he; have hv := congrArg Fin.val he; dsimp at hv
            have : 1 ≤ (cR ⟨p, hpU⟩).val := Nat.pos_of_ne_zero hp0; omega
        · have hqU : q ∉ T ∪ ST := by intro h; rcases Finset.mem_union.mp h with h1 | h2; exact hqT h1; exact hqST h2
          have hcneq : cR ⟨p, hpU⟩ ≠ cR ⟨q, hqU⟩ :=
            cR.valid (show (G.induce ((T ∪ ST : Finset (Fin n)) : Set (Fin n))ᶜ).Adj ⟨p, hpU⟩ ⟨q, hqU⟩ from hpq)
          by_cases hp0 : (cR ⟨p, hpU⟩).val = 0
          · have hq0 : (cR ⟨q, hqU⟩).val ≠ 0 := fun h => hcneq (Fin.ext (hp0.trans h.symm))
            rw [hd_R0 p hpU hp0, hd_Rpos q hqU hq0]
            intro he; have hv := congrArg Fin.val he; dsimp at hv
            have := (eT (Classical.choose (hmiss p hpU))).isLt; omega
          · by_cases hq0 : (cR ⟨q, hqU⟩).val = 0
            · rw [hd_Rpos p hpU hp0, hd_R0 q hqU hq0]
              intro he; have hv := congrArg Fin.val he; dsimp at hv
              have := (eT (Classical.choose (hmiss q hqU))).isLt; omega
            · rw [hd_Rpos p hpU hp0, hd_Rpos q hqU hq0]
              intro he; have hv := congrArg Fin.val he; dsimp at hv
              exact hcneq (Fin.ext (by omega))

end Erdos628TihanyMaximalCliqueObstruction
