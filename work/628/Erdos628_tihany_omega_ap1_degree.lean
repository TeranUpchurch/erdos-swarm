import Mathlib

-- Erdős–Lovász Tihany Conjecture (Erdős Problem #628, OMA R1.H2) — Degree Lower Bound at `ω = a + 1`:
--
-- For ALL `a ≥ 2, b ≥ 2` and ALL `n ∈ ℕ`:
-- In ANY `(a + b - 1)`-chromatic `K_{a+2}`-free graph `G` with NO `(a, b)`-Tihany split:
--   1. (omega_ap1_clique_vertex_deg_ge): Every vertex `q` belonging to a `K_{a+1}` clique `Q`
--      satisfies **`a * (b - 1) ≤ deg(q)`** (since `q` is adjacent to `Q \ {q}` plus all `a`
--      pairwise disjoint petals `P(q')` for `q' ∈ Q \ {q}`, each of size `≥ b - 2`!).
--   2. (omega_ap1_Ka_vertex_deg_ge): Since every `K_a` clique extends to a `K_{a+1}` clique,
--      EVERY vertex `v` belonging to ANY `K_a` clique satisfies **`a * (b - 1) ≤ deg(v)`**!
--      • For `(3, 5)` at `ω = 4` (`K_5`-free, `7`-chromatic): EVERY vertex in ANY triangle has
--        **`deg(v) ≥ 12`** (double the `7`-critical minimum degree `δ ≥ 6`)!

namespace Erdos628TihanyOmegaAp1Degree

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

/-- Every `K_a` clique `T` has at least `b - 1` common neighbors outside `T` when no `(a, b)`-split exists. -/
private lemma card_common_nbr_of_Ka_ge_b_sub_1 {n a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (G : SimpleGraph (Fin n)) (hnot : ¬ G.Colorable (a + b - 2))
    (hno_split : ∀ A B : Set (Fin n), Disjoint A B →
      (G.induce A).Colorable (a - 1) ∨ (G.induce B).Colorable (b - 1))
    (T : Finset (Fin n)) (hTcl : G.IsClique (T : Set (Fin n))) (hTcard : T.card = a) :
    b - 1 ≤ (Finset.univ.filter (fun z : Fin n => z ∉ T ∧ ∀ x ∈ T, G.Adj z x)).card := by
  have hT_not : ¬ (G.induce (T : Set (Fin n))).Colorable (a - 1) :=
    clique_not_colorable (by omega) G T hTcl hTcard
  have hR_col : (G.induce (T : Set (Fin n))ᶜ).Colorable (b - 1) := by
    rcases hno_split (T : Set (Fin n)) (T : Set (Fin n))ᶜ disjoint_compl_right with hA | hB
    · exact absurd hA hT_not
    · exact hB
  obtain ⟨c⟩ := hR_col
  have hevery : ∀ col : Fin (b - 1),
      ∃ z : ↥(T : Set (Fin n))ᶜ, (∀ x ∈ T, G.Adj z.1 x) ∧ c z = col := by
    intro col
    by_contra hno
    push Not at hno
    have hmiss : ∀ (z : Fin n) (hzT : z ∉ T), c ⟨z, hzT⟩ = col → ∃ x : T, ¬ G.Adj z x.1 := by
      intro z hzT hcz
      by_contra hall
      push Not at hall
      exact hno ⟨z, hzT⟩ (fun x hx => hall ⟨x, hx⟩) hcz
    let rest : Finset (Fin (b - 1)) := Finset.univ.erase col
    have hrest_card : rest.card = b - 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; omega
    let eRest : rest ≃ Fin (b - 2) := Finset.equivFinOfCardEq hrest_card
    let eT : T ≃ Fin a := Finset.equivFinOfCardEq hTcard
    let d : Fin n → Fin (a + b - 2) := fun z =>
      if hzT : z ∈ T then ⟨(eT ⟨z, hzT⟩).val, by have := (eT ⟨z, hzT⟩).isLt; omega⟩
      else if hcol : c ⟨z, hzT⟩ = col then
        ⟨(eT (Classical.choose (hmiss z hzT hcol))).val,
          by have := (eT (Classical.choose (hmiss z hzT hcol))).isLt; omega⟩
      else
        ⟨a + (eRest ⟨c ⟨z, hzT⟩, Finset.mem_erase.mpr ⟨hcol, Finset.mem_univ _⟩⟩).val,
          by have := (eRest ⟨c ⟨z, hzT⟩, Finset.mem_erase.mpr ⟨hcol, Finset.mem_univ _⟩⟩).isLt; omega⟩
    have hd_T : ∀ (z : Fin n) (hzT : z ∈ T),
        d z = ⟨(eT ⟨z, hzT⟩).val, by have := (eT ⟨z, hzT⟩).isLt; omega⟩ := by
      intro z hzT; dsimp only [d]; rw [dif_pos hzT]
    have hd_col : ∀ (z : Fin n) (hzT : z ∉ T) (hcol : c ⟨z, hzT⟩ = col),
        d z = ⟨(eT (Classical.choose (hmiss z hzT hcol))).val,
          by have := (eT (Classical.choose (hmiss z hzT hcol))).isLt; omega⟩ := by
      intro z hzT hcol; dsimp only [d]; rw [dif_neg hzT, dif_pos hcol]
    have hd_other : ∀ (z : Fin n) (hzT : z ∉ T) (hcol : c ⟨z, hzT⟩ ≠ col),
        d z = ⟨a + (eRest ⟨c ⟨z, hzT⟩, Finset.mem_erase.mpr ⟨hcol, Finset.mem_univ _⟩⟩).val,
          by have := (eRest ⟨c ⟨z, hzT⟩, Finset.mem_erase.mpr ⟨hcol, Finset.mem_univ _⟩⟩).isLt; omega⟩ := by
      intro z hzT hcol; dsimp only [d]; rw [dif_neg hzT, dif_neg hcol]
    apply hnot
    refine ⟨Coloring.mk d ?_⟩
    intro p q hpq
    by_cases hpT : p ∈ T
    · by_cases hqT : q ∈ T
      · rw [hd_T p hpT, hd_T q hqT]
        intro he; have hv := congrArg Fin.val he; dsimp at hv
        exact hpq.ne (congrArg Subtype.val (eT.injective (Fin.ext hv)))
      · by_cases hqcol : c ⟨q, hqT⟩ = col
        · rw [hd_T p hpT, hd_col q hqT hqcol]
          intro he; have hv := congrArg Fin.val he; dsimp at hv
          have heq := eT.injective (Fin.ext hv)
          have hspec := Classical.choose_spec (hmiss q hqT hqcol)
          rw [← heq] at hspec; exact hspec hpq.symm
        · rw [hd_T p hpT, hd_other q hqT hqcol]
          intro he; have hv := congrArg Fin.val he; dsimp at hv; have := (eT ⟨p, hpT⟩).isLt; omega
    · by_cases hqT : q ∈ T
      · by_cases hpcol : c ⟨p, hpT⟩ = col
        · rw [hd_col p hpT hpcol, hd_T q hqT]
          intro he; have hv := congrArg Fin.val he; dsimp at hv
          have heq := eT.injective (Fin.ext hv)
          have hspec := Classical.choose_spec (hmiss p hpT hpcol)
          rw [heq] at hspec; exact hspec hpq
        · rw [hd_other p hpT hpcol, hd_T q hqT]
          intro he; have hv := congrArg Fin.val he; dsimp at hv; have := (eT ⟨q, hqT⟩).isLt; omega
      · have hcneq : c ⟨p, hpT⟩ ≠ c ⟨q, hqT⟩ :=
          c.valid (show (G.induce (T : Set (Fin n))ᶜ).Adj ⟨p, hpT⟩ ⟨q, hqT⟩ from hpq)
        by_cases hpcol : c ⟨p, hpT⟩ = col
        · have hqcol : c ⟨q, hqT⟩ ≠ col := fun h => hcneq (hpcol.trans h.symm)
          rw [hd_col p hpT hpcol, hd_other q hqT hqcol]
          intro he; have hv := congrArg Fin.val he; dsimp at hv
          have := (eT (Classical.choose (hmiss p hpT hpcol))).isLt; omega
        · by_cases hqcol : c ⟨q, hqT⟩ = col
          · rw [hd_other p hpT hpcol, hd_col q hqT hqcol]
            intro he; have hv := congrArg Fin.val he; dsimp at hv
            have := (eT (Classical.choose (hmiss q hqT hqcol))).isLt; omega
          · rw [hd_other p hpT hpcol, hd_other q hqT hqcol]
            intro he; have hv := congrArg Fin.val he; dsimp at hv
            have hval : (eRest ⟨c ⟨p, hpT⟩, Finset.mem_erase.mpr ⟨hpcol, Finset.mem_univ _⟩⟩).val =
                (eRest ⟨c ⟨q, hqT⟩, Finset.mem_erase.mpr ⟨hqcol, Finset.mem_univ _⟩⟩).val := by omega
            exact hcneq (congrArg Subtype.val (eRest.injective (Fin.ext hval)))
  let ST := Finset.univ.filter (fun z : Fin n => z ∉ T ∧ ∀ x ∈ T, G.Adj z x)
  have hST_notT : ∀ z : Fin n, z ∈ ST → z ∉ T := fun z hz => (Finset.mem_filter.mp hz).2.1
  let img := ST.attach.image (fun z => c ⟨z.1, hST_notT z.1 z.2⟩)
  have hsub : (Finset.univ : Finset (Fin (b - 1))) ⊆ img := by
    intro col _
    obtain ⟨z, hzadj, hcz⟩ := hevery col
    exact Finset.mem_image.mpr ⟨⟨z.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, z.2, hzadj⟩⟩, Finset.mem_attach _ _, hcz⟩
  have hle1 := Finset.card_le_card hsub
  have hle2 : img.card ≤ ST.attach.card := Finset.card_image_le
  rw [Finset.card_univ, Fintype.card_fin] at hle1
  rw [Finset.card_attach] at hle2
  exact hle1.trans hle2

private noncomputable def petal {n : ℕ} (G : SimpleGraph (Fin n)) (Q : Finset (Fin n)) (q : Fin n) :
    Finset (Fin n) :=
  Finset.univ.filter (fun z => z ∉ Q ∧ ∀ x ∈ Q.erase q, G.Adj z x)

/-- **Theorem 1 (`omega_ap1_clique_vertex_deg_ge`)**:
In ANY `(a + b - 1)`-chromatic `K_{a+2}`-free graph (`a, b ≥ 2`) with NO `(a, b)`-split,
EVERY vertex `q` belonging to a `K_{a+1}` clique `Q` satisfies **`a * (b - 1) ≤ deg(q)`**! -/
theorem omega_ap1_clique_vertex_deg_ge {n a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (G : SimpleGraph (Fin n)) (hnot : ¬ G.Colorable (a + b - 2)) (hcf : G.CliqueFree (a + 2))
    (hno_split : ∀ A B : Set (Fin n), Disjoint A B →
      (G.induce A).Colorable (a - 1) ∨ (G.induce B).Colorable (b - 1))
    (Q : Finset (Fin n)) (hQcl : G.IsClique (Q : Set (Fin n))) (hQcard : Q.card = a + 1)
    {q : Fin n} (hq : q ∈ Q) :
    a * (b - 1) ≤ (Finset.univ.filter (fun w : Fin n => G.Adj q w)).card := by
  let Q' := Q.erase q
  have hQ'card : Q'.card = a := by rw [Finset.card_erase_of_mem hq, hQcard]; omega
  let P := Q'.biUnion (petal G Q)
  have hQ'_disj_P : Disjoint Q' P := by
    rw [Finset.disjoint_left]
    intro x hxQ' hxP
    obtain ⟨q', _, hxq'⟩ := Finset.mem_biUnion.mp hxP
    exact (Finset.mem_filter.mp hxq').2.1 (Finset.mem_of_mem_erase hxQ')
  have hP_disj : Set.PairwiseDisjoint (Q' : Set (Fin n)) (petal G Q) := by
    intro q₁ _ q₂ _ hq12
    change Disjoint (petal G Q q₁) (petal G Q q₂)
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    obtain ⟨hzQ, hzadj1⟩ := (Finset.mem_filter.mp hz1).2
    obtain ⟨_, hzadj2⟩ := (Finset.mem_filter.mp hz2).2
    apply hcf (insert z Q)
    refine ⟨?_, ?_⟩
    · intro u hu v hv huv
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hu hv
      rcases hu with hu1 | huQ <;> rcases hv with hv1 | hvQ
      · exact absurd (hu1.trans hv1.symm) huv
      · rw [hu1]
        by_cases hvq1 : v = q₁
        · exact hzadj2 v (Finset.mem_erase.mpr ⟨hvq1 ▸ hq12, hvQ⟩)
        · exact hzadj1 v (Finset.mem_erase.mpr ⟨hvq1, hvQ⟩)
      · rw [hv1]
        by_cases huq1 : u = q₁
        · exact (hzadj2 u (Finset.mem_erase.mpr ⟨huq1 ▸ hq12, huQ⟩)).symm
        · exact (hzadj1 u (Finset.mem_erase.mpr ⟨huq1, huQ⟩)).symm
      · exact hQcl huQ hvQ huv
    · rw [Finset.card_insert_of_notMem hzQ, hQcard]
  have hpetal_ge : ∀ q' ∈ Q', b - 2 ≤ (petal G Q q').card := by
    intro q' hq'
    have hq'Q : q' ∈ Q := Finset.mem_of_mem_erase hq'
    let T := Q.erase q'
    have hTcl : G.IsClique (T : Set (Fin n)) := hQcl.subset (by intro x hx; exact Finset.mem_of_mem_erase hx)
    have hTcard : T.card = a := by rw [Finset.card_erase_of_mem hq'Q, hQcard]; omega
    have hge := card_common_nbr_of_Ka_ge_b_sub_1 ha hb G hnot hno_split T hTcl hTcard
    let ST := Finset.univ.filter (fun z : Fin n => z ∉ T ∧ ∀ x ∈ T, G.Adj z x)
    have hsub : ST ⊆ insert q' (petal G Q q') := by
      intro z hz
      obtain ⟨hzT, hzadj⟩ := (Finset.mem_filter.mp hz).2
      by_cases hzq' : z = q'
      · rw [hzq']; exact Finset.mem_insert_self q' _
      · have hzQ : z ∉ Q := fun hQ => hzT (Finset.mem_erase.mpr ⟨hzq', hQ⟩)
        exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzQ, hzadj⟩)
    have hq'_not : q' ∉ petal G Q q' := fun h => (Finset.mem_filter.mp h).2.1 hq'Q
    have hle := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hq'_not] at hle
    change b - 1 ≤ ST.card at hge
    omega
  -- Every vertex in `Q' ∪ P` is adjacent to `q`!
  have hsub_nbr : Q' ∪ P ⊆ Finset.univ.filter (fun w : Fin n => G.Adj q w) := by
    intro w hw
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rcases Finset.mem_union.mp hw with hwQ' | hwP
    · exact hQcl hq (Finset.mem_of_mem_erase hwQ') (Finset.mem_erase.mp hwQ').1.symm
    · obtain ⟨q', hq'Q', hwq'⟩ := Finset.mem_biUnion.mp hwP
      have hq_in : q ∈ Q.erase q' := Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hq'Q').1.symm, hq⟩
      exact ((Finset.mem_filter.mp hwq').2.2 q hq_in).symm
  have hP_card : P.card = ∑ q' ∈ Q', (petal G Q q').card := Finset.card_biUnion hP_disj
  have hsum_ge : ∑ _q' ∈ Q', (b - 2) ≤ ∑ q' ∈ Q', (petal G Q q').card :=
    Finset.sum_le_sum (fun q' hq' => hpetal_ge q' hq')
  rw [Finset.sum_const, hQ'card, smul_eq_mul] at hsum_ge
  have hle := Finset.card_le_card hsub_nbr
  rw [Finset.card_union_of_disjoint hQ'_disj_P, hQ'card, hP_card] at hle
  have hmul : a * (b - 1) = a + a * (b - 2) := by
    have : b - 1 = 1 + (b - 2) := by omega
    rw [this, Nat.mul_add, Nat.mul_one]
  omega

/-- **Theorem 2 (`omega_ap1_Ka_vertex_deg_ge`)**:
In ANY `(a + b - 1)`-chromatic `K_{a+2}`-free graph (`a, b ≥ 2`) with NO `(a, b)`-split,
EVERY vertex `v` belonging to ANY `K_a` clique `T` satisfies **`a * (b - 1) ≤ deg(v)`**!
(In particular, for `(3, 5)` at `ω = 4`, EVERY vertex in ANY triangle has **`deg(v) ≥ 12`**!) -/
theorem omega_ap1_Ka_vertex_deg_ge {n a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (G : SimpleGraph (Fin n)) (hnot : ¬ G.Colorable (a + b - 2)) (hcf : G.CliqueFree (a + 2))
    (hno_split : ∀ A B : Set (Fin n), Disjoint A B →
      (G.induce A).Colorable (a - 1) ∨ (G.induce B).Colorable (b - 1))
    (T : Finset (Fin n)) (hTcl : G.IsClique (T : Set (Fin n))) (hTcard : T.card = a)
    {v : Fin n} (hv : v ∈ T) :
    a * (b - 1) ≤ (Finset.univ.filter (fun w : Fin n => G.Adj v w)).card := by
  have hge := card_common_nbr_of_Ka_ge_b_sub_1 ha hb G hnot hno_split T hTcl hTcard
  have hpos : 0 < (Finset.univ.filter (fun z : Fin n => z ∉ T ∧ ∀ x ∈ T, G.Adj z x)).card := by omega
  obtain ⟨z, hz⟩ := Finset.card_pos.mp hpos
  obtain ⟨hzT, hzadj⟩ := (Finset.mem_filter.mp hz).2
  let Q := insert z T
  have hQcl : G.IsClique (Q : Set (Fin n)) := by
    intro x hx y hy hxy
    simp only [Q, Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
    rcases hx with hx1 | hxT <;> rcases hy with hy1 | hyT
    · exact absurd (hx1.trans hy1.symm) hxy
    · rw [hx1]; exact hzadj y hyT
    · rw [hy1]; exact (hzadj x hxT).symm
    · exact hTcl hxT hyT hxy
  have hQcard : Q.card = a + 1 := by rw [Finset.card_insert_of_notMem hzT, hTcard]
  exact omega_ap1_clique_vertex_deg_ge ha hb G hnot hcf hno_split Q hQcl hQcard (Finset.mem_insert_of_mem hv)

end Erdos628TihanyOmegaAp1Degree
