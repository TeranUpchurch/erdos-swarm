import Mathlib

-- Erdős–Lovász Tihany Conjecture (Erdős Problem #628, OMA R1.H2) — Common-Neighbor & Kempe-Chain Theorem for ALL (a, b):
--
-- For ALL `a ≥ 2`, `b ≥ 2`, and ALL `n ∈ ℕ`:
-- In ANY `(a + b - 1)`-chromatic graph `G` (`¬ G.Colorable (a + b - 2)`) with NO `(a, b)`-Tihany split:
--   1. (every_color_on_common_nbr_of_Ka): For EVERY `K_a` clique `T` and EVERY `(b - 1)`-coloring `c`
--      of `G - T`, EVERY color `i : Fin (b - 1)` appears on `S_T = {z ∉ T | ∀ q ∈ T, G.Adj z q}`!
--   2. (card_common_nbr_of_Ka_ge_b_sub_1): Consequently, EVERY `K_a` clique `T` has **`|S_T| ≥ b - 1`**
--      common neighbors! (Proving the exact OMA `R1.H2.R1.H1` common-neighbor lower bound!)
--   3. (card_common_nbr_of_Kb_ge_a_sub_1): By symmetry, EVERY `K_b` clique `T` has **`|S_T| ≥ a - 1`**!
--   4. (common_nbr_of_Ka_kempe_connected): In EVERY `(b - 1)`-coloring `c` of `G - T`, for EVERY pair
--      of distinct colors `i ≠ j : Fin (b - 1)`, there exist `u, w ∈ S_T` with `c u = i`, `c w = j`
--      lying in the SAME `(i, j)`-Kempe component of `G - T`!

namespace Erdos628TihanyCliqueCommonNbrKempe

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

/-- **Theorem 1 (`every_color_on_common_nbr_of_Ka`)**:
For ALL `a ≥ 2, b ≥ 2`, if `¬ G.Colorable (a + b - 2)` and `T` is a `K_a` clique, then in EVERY
`(b - 1)`-coloring `c` of `G - T`, EVERY color `col : Fin (b - 1)` appears on a common neighbor
of `T` (`∃ z ∉ T, (∀ q ∈ T, G.Adj z q) ∧ c z = col`)! -/
theorem every_color_on_common_nbr_of_Ka {n a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (G : SimpleGraph (Fin n)) (hnot : ¬ G.Colorable (a + b - 2))
    (T : Finset (Fin n)) (hTcard : T.card = a)
    (c : (G.induce (T : Set (Fin n))ᶜ).Coloring (Fin (b - 1)))
    (col : Fin (b - 1)) :
    ∃ z : ↥(T : Set (Fin n))ᶜ, (∀ q ∈ T, G.Adj z.1 q) ∧ c z = col := by
  by_contra hno
  push Not at hno
  -- Every vertex `z ∉ T` with `c z = col` misses some vertex `q ∈ T`!
  have hmiss : ∀ (z : Fin n) (hzT : z ∉ T), c ⟨z, hzT⟩ = col → ∃ q : T, ¬ G.Adj z q.1 := by
    intro z hzT hcz
    by_contra hall
    push Not at hall
    exact hno ⟨z, hzT⟩ (fun q hq => hall ⟨q, hq⟩) hcz
  -- Map `Fin (b - 1) \ {col}` into `{a, ..., a + b - 3}` via `Finset.equivFinOfCardEq`.
  let rest : Finset (Fin (b - 1)) := Finset.univ.erase col
  have hrest_card : rest.card = b - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; omega
  let eRest : rest ≃ Fin (b - 2) := Finset.equivFinOfCardEq hrest_card
  let eT : T ≃ Fin a := Finset.equivFinOfCardEq hTcard
  let d : Fin n → Fin (a + b - 2) := fun z =>
    if hzT : z ∈ T then
      ⟨(eT ⟨z, hzT⟩).val, by have := (eT ⟨z, hzT⟩).isLt; omega⟩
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
          have heq := eRest.injective (Fin.ext hval)
          exact hcneq (congrArg Subtype.val heq)

/-- **Theorem 2 (`card_common_nbr_of_Ka_ge_b_sub_1`)**:
In ANY `(a + b - 1)`-chromatic graph `G` (`a, b ≥ 2`) with NO `(a, b)`-Tihany split,
EVERY `K_a` clique `T` has AT LEAST `b - 1` common neighbors outside `T`! -/
theorem card_common_nbr_of_Ka_ge_b_sub_1 {n a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (G : SimpleGraph (Fin n)) (hnot : ¬ G.Colorable (a + b - 2))
    (hno_split : ∀ A B : Set (Fin n), Disjoint A B →
      (G.induce A).Colorable (a - 1) ∨ (G.induce B).Colorable (b - 1))
    (T : Finset (Fin n)) (hTcl : G.IsClique (T : Set (Fin n))) (hTcard : T.card = a) :
    b - 1 ≤ (Finset.univ.filter (fun z : Fin n => z ∉ T ∧ ∀ q ∈ T, G.Adj z q)).card := by
  have hT_not : ¬ (G.induce (T : Set (Fin n))).Colorable (a - 1) :=
    clique_not_colorable (by omega) G T hTcl hTcard
  have hR_col : (G.induce (T : Set (Fin n))ᶜ).Colorable (b - 1) := by
    rcases hno_split (T : Set (Fin n)) (T : Set (Fin n))ᶜ disjoint_compl_right with hA | hB
    · exact absurd hA hT_not
    · exact hB
  obtain ⟨c⟩ := hR_col
  let ST := Finset.univ.filter (fun z : Fin n => z ∉ T ∧ ∀ q ∈ T, G.Adj z q)
  have hST_notT : ∀ z : Fin n, z ∈ ST → z ∉ T := fun z hz => (Finset.mem_filter.mp hz).2.1
  let img := ST.attach.image (fun z => c ⟨z.1, hST_notT z.1 z.2⟩)
  have hsub : (Finset.univ : Finset (Fin (b - 1))) ⊆ img := by
    intro col _
    obtain ⟨z, hzadj, hcz⟩ := every_color_on_common_nbr_of_Ka ha hb G hnot T hTcard c col
    have hzST : z.1 ∈ ST := Finset.mem_filter.mpr ⟨Finset.mem_univ _, z.2, hzadj⟩
    exact Finset.mem_image.mpr ⟨⟨z.1, hzST⟩, Finset.mem_attach _ _, hcz⟩
  have hle1 := Finset.card_le_card hsub
  have hle2 : img.card ≤ ST.attach.card := Finset.card_image_le
  rw [Finset.card_univ, Fintype.card_fin] at hle1
  rw [Finset.card_attach] at hle2
  exact hle1.trans hle2

/-- **Corollary 3 (`card_common_nbr_of_Kb_ge_a_sub_1`)**:
By symmetry, EVERY `K_b` clique `T` has AT LEAST `a - 1` common neighbors outside `T`! -/
theorem card_common_nbr_of_Kb_ge_a_sub_1 {n a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (G : SimpleGraph (Fin n)) (hnot : ¬ G.Colorable (a + b - 2))
    (hno_split : ∀ A B : Set (Fin n), Disjoint A B →
      (G.induce A).Colorable (a - 1) ∨ (G.induce B).Colorable (b - 1))
    (T : Finset (Fin n)) (hTcl : G.IsClique (T : Set (Fin n))) (hTcard : T.card = b) :
    a - 1 ≤ (Finset.univ.filter (fun z : Fin n => z ∉ T ∧ ∀ q ∈ T, G.Adj z q)).card := by
  have hnot' : ¬ G.Colorable (b + a - 2) := by rwa [Nat.add_comm]
  have hno_split' : ∀ B A : Set (Fin n), Disjoint B A →
      (G.induce B).Colorable (b - 1) ∨ (G.induce A).Colorable (a - 1) :=
    fun B A hBA => (hno_split A B hBA.symm).symm
  exact card_common_nbr_of_Ka_ge_b_sub_1 hb ha G hnot' hno_split' T hTcl hTcard

/-- One-step `(i, j)`-Kempe adjacency in `G - T`. -/
def TKempeAdj {n r : ℕ} (G : SimpleGraph (Fin n)) (T : Finset (Fin n))
    (c : (G.induce (T : Set (Fin n))ᶜ).Coloring (Fin r)) (i j : Fin r)
    (x y : ↥(T : Set (Fin n))ᶜ) : Prop :=
  G.Adj x.1 y.1 ∧ (c x = i ∨ c x = j) ∧ (c y = i ∨ c y = j)

/-- `(i, j)`-Kempe reachability in `G - T`. -/
def TKempeReach {n r : ℕ} (G : SimpleGraph (Fin n)) (T : Finset (Fin n))
    (c : (G.induce (T : Set (Fin n))ᶜ).Coloring (Fin r)) (i j : Fin r)
    (x y : ↥(T : Set (Fin n))ᶜ) : Prop :=
  Relation.ReflTransGen (TKempeAdj G T c i j) x y

/-- **Theorem 4 (`common_nbr_of_Ka_kempe_connected`)**:
For EVERY `K_a` clique `T`, EVERY `(b - 1)`-coloring `c` of `G - T`, and EVERY pair of distinct
colors `i ≠ j : Fin (b - 1)`, there exist common neighbors `u, w ∈ S_T` with `c u = i`, `c w = j`
in the SAME `(i, j)`-Kempe component of `G - T`! -/
theorem common_nbr_of_Ka_kempe_connected {n a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (G : SimpleGraph (Fin n)) (hnot : ¬ G.Colorable (a + b - 2))
    (T : Finset (Fin n)) (hTcard : T.card = a)
    (c : (G.induce (T : Set (Fin n))ᶜ).Coloring (Fin (b - 1)))
    {i j : Fin (b - 1)} (hij : i ≠ j) :
    ∃ u w : ↥(T : Set (Fin n))ᶜ,
      (∀ q ∈ T, G.Adj u.1 q) ∧ c u = i ∧
      (∀ q ∈ T, G.Adj w.1 q) ∧ c w = j ∧
      TKempeReach G T c i j u w := by
  by_contra hno
  push Not at hno
  let Q : ↥(T : Set (Fin n))ᶜ → Prop := fun x =>
    ∃ u : ↥(T : Set (Fin n))ᶜ, (∀ q ∈ T, G.Adj u.1 q) ∧ c u = i ∧ TKempeReach G T c i j u x
  let swapFun : ↥(T : Set (Fin n))ᶜ → Fin (b - 1) := fun x =>
    if Q x then
      if c x = i then j
      else if c x = j then i
      else c x
    else c x
  have hswap_prop : ∀ {x y : ↥(T : Set (Fin n))ᶜ},
      (G.induce (T : Set (Fin n))ᶜ).Adj x y → swapFun x ≠ swapFun y := by
    intro x y hxy
    have hcxy : c x ≠ c y := c.valid hxy
    by_cases hQx : Q x
    · by_cases hQy : Q y
      · dsimp only [swapFun]; rw [if_pos hQx, if_pos hQy]
        by_cases hxi : c x = i
        · rw [if_pos hxi]
          by_cases hyi : c y = i
          · exact absurd (hxi.trans hyi.symm) hcxy
          · by_cases hyj : c y = j
            · rw [if_neg hyi, if_pos hyj]; exact hij.symm
            · rw [if_neg hyi, if_neg hyj]; exact fun h => hyj h.symm
        · by_cases hxj : c x = j
          · rw [if_neg hxi, if_pos hxj]
            by_cases hyi : c y = i
            · rw [if_pos hyi]; exact hij
            · by_cases hyj : c y = j
              · exact absurd (hxj.trans hyj.symm) hcxy
              · rw [if_neg hyi, if_neg hyj]; exact fun h => hyi h.symm
          · rw [if_neg hxi, if_neg hxj]
            by_cases hyi : c y = i
            · rw [if_pos hyi]; exact hxj
            · by_cases hyj : c y = j
              · rw [if_neg hyi, if_pos hyj]; exact hxi
              · rw [if_neg hyi, if_neg hyj]; exact hcxy
      · dsimp only [swapFun]; rw [if_pos hQx, if_neg hQy]
        have hnot_both : ¬ ((c x = i ∨ c x = j) ∧ (c y = i ∨ c y = j)) := by
          intro hboth
          obtain ⟨u, huadj, hcu, hreach⟩ := hQx
          exact hQy ⟨u, huadj, hcu, Relation.ReflTransGen.tail hreach ⟨hxy, hboth.1, hboth.2⟩⟩
        by_cases hxi : c x = i
        · rw [if_pos hxi]; intro he; exact hnot_both ⟨Or.inl hxi, Or.inr he.symm⟩
        · by_cases hxj : c x = j
          · rw [if_neg hxi, if_pos hxj]; intro he; exact hnot_both ⟨Or.inr hxj, Or.inl he.symm⟩
          · rw [if_neg hxi, if_neg hxj]; exact hcxy
    · by_cases hQy : Q y
      · dsimp only [swapFun]; rw [if_neg hQx, if_pos hQy]
        have hnot_both : ¬ ((c x = i ∨ c x = j) ∧ (c y = i ∨ c y = j)) := by
          intro hboth
          obtain ⟨u, huadj, hcu, hreach⟩ := hQy
          exact hQx ⟨u, huadj, hcu, Relation.ReflTransGen.tail hreach ⟨hxy.symm, hboth.2, hboth.1⟩⟩
        by_cases hyi : c y = i
        · rw [if_pos hyi]; intro he; exact hnot_both ⟨Or.inr he, Or.inl hyi⟩
        · by_cases hyj : c y = j
          · rw [if_neg hyi, if_pos hyj]; intro he; exact hnot_both ⟨Or.inl he, Or.inr hyj⟩
          · rw [if_neg hyi, if_neg hyj]; exact hcxy
      · dsimp only [swapFun]; rw [if_neg hQx, if_neg hQy]; exact hcxy
  let c' : (G.induce (T : Set (Fin n))ᶜ).Coloring (Fin (b - 1)) := Coloring.mk swapFun hswap_prop
  obtain ⟨w, hwadj, hcw'⟩ := every_color_on_common_nbr_of_Ka ha hb G hnot T hTcard c' i
  have hcw : swapFun w = i := hcw'
  by_cases hQw : Q w
  · dsimp only [swapFun] at hcw; rw [if_pos hQw] at hcw
    by_cases hwi : c w = i
    · rw [if_pos hwi] at hcw; exact hij hcw.symm
    · by_cases hwj : c w = j
      · obtain ⟨u, huadj, hcu, hreach⟩ := hQw
        exact hno u w huadj hcu hwadj hwj hreach
      · rw [if_neg hwi, if_neg hwj] at hcw; exact hwi hcw
  · dsimp only [swapFun] at hcw; rw [if_neg hQw] at hcw
    exact hQw ⟨w, hwadj, hcw, Relation.ReflTransGen.refl⟩

end Erdos628TihanyCliqueCommonNbrKempe
