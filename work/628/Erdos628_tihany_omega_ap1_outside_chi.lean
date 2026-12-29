import Mathlib

/-!
# Erdős Problem #628 — General `(a, b)` Flower Complement Chromatic & Order Bound

For ANY integers `a ≥ 2`, `b ≥ 3`, and ANY `n ∈ ℕ`, let `G` be a graph on `Fin n`
with `¬ G.Colorable (a + b - 2)` and no `(a, b)`-split.

1. `tihany_clique_non_complete_indep_obstruction`: For any `K_a` clique `T` and
   any independent set `A` disjoint from `T ∪ N(T)`, the subgraph `G - (T ∪ A)`
   is NOT `(b - 2)`-colorable.
2. `tihany_omega_ap1_outside_flower_not_col`: If `G` is `K_{a+2}`-free (`ω ≤ a + 1`)
   and `Q` is any `K_{a+1}`, let `F(Q) = ⋃_{v ∈ Q} N(Q \ {v})` be the `(a + 1)`-petal
   flower around `Q`. Then `G[F(Q)]` is `(a + 1)`-colorable, and `G - F(Q)` is
   NOT `(b - 3)`-colorable (i.e., `χ(G - F(Q)) ≥ b - 2`).
3. `tihany_omega_ap1_order_improved`: If `G` is `K_{a+2}`-free with no `(a, b)`-split
   and contains a `K_{a+1}`, then:
     `n ≥ (a + 1) * (b - 1) + (b - 2)`.
   In particular, for `(3, 5)` at `ω = 4`, **`n ≥ 19`** unconditionally (improving `n ≥ 16`).

All proofs are 100% pure-math, general `(a, b)`, all-`n`, standard Lean 4 axioms only.
-/

open SimpleGraph Finset
open scoped Classical

namespace Erdos628TihanyFlowerOutside

/-- For any `K_a` clique `T` in a non-`(a + b - 2)`-colorable graph `G`, and any
    independent set `A` disjoint from `T` such that every `x ∈ A` misses at least
    one vertex of `T`, the remaining graph `G - (T ∪ A)` is NOT `(b - 2)`-colorable. -/
theorem tihany_clique_non_complete_indep_obstruction {n a b : ℕ}
    (ha : 2 ≤ a) (hb : 2 ≤ b)
    (G : SimpleGraph (Fin n))
    (hchi : ¬ G.Colorable (a + b - 2))
    (T : Finset (Fin n)) (hT_card : T.card = a)
    (A : Finset (Fin n))
    (hA_indep : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y)
    (hA_miss : ∀ x ∈ A, ∃ t ∈ T, ¬ G.Adj x t) :
    ¬ (G.induce {v : Fin n | v ∉ T ∧ v ∉ A}).Colorable (b - 2) := by
  rintro ⟨c⟩
  have hcard_T : Fintype.card {t : Fin n // t ∈ T} = a := by
    rw [Fintype.card_coe]; exact hT_card
  let eT : {t : Fin n // t ∈ T} ≃ Fin a := Fintype.equivFinOfCardEq hcard_T
  have hchoose : ∀ x : Fin n, x ∈ A → {t : Fin n // t ∈ T ∧ ¬ G.Adj x t} := fun x hx =>
    ⟨Classical.choose (hA_miss x hx), Classical.choose_spec (hA_miss x hx)⟩
  have hcol : G.Colorable (a + b - 2) := by
    refine ⟨SimpleGraph.Coloring.mk (fun v =>
      if hvT : v ∈ T then
        ⟨(eT ⟨v, hvT⟩).val, by have := (eT ⟨v, hvT⟩).isLt; omega⟩
      else if hvA : v ∈ A then
        let t := hchoose v hvA
        ⟨(eT ⟨t.1, t.2.1⟩).val, by have := (eT ⟨t.1, t.2.1⟩).isLt; omega⟩
      else
        ⟨a + (c ⟨v, ⟨hvT, hvA⟩⟩).val, by have := (c ⟨v, ⟨hvT, hvA⟩⟩).isLt; omega⟩) ?_⟩
    intro x y hxy
    by_cases hxT : x ∈ T <;> by_cases hyT : y ∈ T
    · simp only [hxT, hyT, ↓reduceDIte, ne_eq, Fin.mk.injEq]
      intro heq
      have hfin : eT ⟨x, hxT⟩ = eT ⟨y, hyT⟩ := Fin.ext heq
      have hsub : (⟨x, hxT⟩ : {t : Fin n // t ∈ T}) = ⟨y, hyT⟩ := eT.injective hfin
      exact G.ne_of_adj hxy (congrArg Subtype.val hsub)
    · by_cases hyA : y ∈ A
      · simp only [hxT, hyT, hyA, ↓reduceDIte, ne_eq, Fin.mk.injEq]
        intro heq
        have hfin : eT ⟨x, hxT⟩ = eT ⟨(hchoose y hyA).1, (hchoose y hyA).2.1⟩ := Fin.ext heq
        have hsub := eT.injective hfin
        have hxeq : x = (hchoose y hyA).1 := congrArg Subtype.val hsub
        exact (hchoose y hyA).2.2 (hxeq ▸ hxy.symm)
      · simp only [hxT, hyT, hyA, ↓reduceDIte, ne_eq, Fin.mk.injEq]
        have := (eT ⟨x, hxT⟩).isLt; omega
    · by_cases hxA : x ∈ A
      · simp only [hxT, hxA, hyT, ↓reduceDIte, ne_eq, Fin.mk.injEq]
        intro heq
        have hfin : eT ⟨(hchoose x hxA).1, (hchoose x hxA).2.1⟩ = eT ⟨y, hyT⟩ := Fin.ext heq
        have hsub := eT.injective hfin
        have hyeq : (hchoose x hxA).1 = y := congrArg Subtype.val hsub
        exact (hchoose x hxA).2.2 (hyeq ▸ hxy)
      · simp only [hxT, hxA, hyT, ↓reduceDIte, ne_eq, Fin.mk.injEq]
        have := (eT ⟨y, hyT⟩).isLt; omega
    · by_cases hxA : x ∈ A <;> by_cases hyA : y ∈ A
      · exact absurd hxy (hA_indep x hxA y hyA)
      · simp only [hxT, hxA, hyT, hyA, ↓reduceDIte, ne_eq, Fin.mk.injEq]
        have := (eT ⟨(hchoose x hxA).1, (hchoose x hxA).2.1⟩).isLt; omega
      · simp only [hxT, hxA, hyT, hyA, ↓reduceDIte, ne_eq, Fin.mk.injEq]
        have := (eT ⟨(hchoose y hyA).1, (hchoose y hyA).2.1⟩).isLt; omega
      · simp only [hxT, hxA, hyT, hyA, ↓reduceDIte, ne_eq, Fin.mk.injEq]
        intro heq
        have hc : c ⟨x, ⟨hxT, hxA⟩⟩ = c ⟨y, ⟨hyT, hyA⟩⟩ := Fin.ext (by omega)
        exact c.valid
          (show (G.induce {v : Fin n | v ∉ T ∧ v ∉ A}).Adj ⟨x, ⟨hxT, hxA⟩⟩ ⟨y, ⟨hyT, hyA⟩⟩ from hxy) hc
  exact hchi hcol

/-- Every color in `Fin (b - 1)` appears on `N(T)` in any `(b - 1)`-coloring of `G - T`. -/
lemma tihany_common_nbr_all_colors {n a b : ℕ}
    (ha : 2 ≤ a) (hb : 2 ≤ b)
    (G : SimpleGraph (Fin n))
    (hchi : ¬ G.Colorable (a + b - 2))
    (T : Finset (Fin n)) (hT_card : T.card = a)
    (c : (G.induce {v : Fin n | v ∉ T}).Coloring (Fin (b - 1)))
    (col : Fin (b - 1)) :
    ∃ w : Fin n, ∃ hw : w ∉ T, (∀ t ∈ T, G.Adj w t) ∧ c ⟨w, hw⟩ = col := by
  by_contra hnone
  push Not at hnone
  let A : Finset (Fin n) := Finset.univ.filter (fun v =>
    ∃ hv : v ∉ T, c ⟨v, hv⟩ = col)
  have hA_indep : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y := by
    intro x hx y hy hxy
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    rcases hx with ⟨hxT, hcx⟩
    rcases hy with ⟨hyT, hcy⟩
    exact c.valid (show (G.induce {v : Fin n | v ∉ T}).Adj ⟨x, hxT⟩ ⟨y, hyT⟩ from hxy) (hcx.trans hcy.symm)
  have hA_miss : ∀ x ∈ A, ∃ t ∈ T, ¬ G.Adj x t := by
    intro x hx
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rcases hx with ⟨hxT, hcx⟩
    by_contra hall
    push Not at hall
    exact hnone x hxT hall hcx
  have hrem : (G.induce {v : Fin n | v ∉ T ∧ v ∉ A}).Colorable (b - 2) := by
    refine ⟨SimpleGraph.Coloring.mk (fun v =>
      let cv := c ⟨v.1, v.2.1⟩
      if hlt : cv.val < col.val then ⟨cv.val, by have := col.isLt; omega⟩
      else ⟨cv.val - 1, by
        have hne : cv ≠ col := fun heq => v.2.2 (by
          simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨v.2.1, heq⟩)
        have hne_val : cv.val ≠ col.val := fun h => hne (Fin.ext h)
        have := cv.isLt; omega⟩) ?_⟩
    intro x y hxy
    have hvalid : c ⟨x.1, x.2.1⟩ ≠ c ⟨y.1, y.2.1⟩ :=
      c.valid (show (G.induce {v : Fin n | v ∉ T}).Adj ⟨x.1, x.2.1⟩ ⟨y.1, y.2.1⟩ from hxy)
    have hnx : c ⟨x.1, x.2.1⟩ ≠ col := fun heq => x.2.2 (by
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨x.2.1, heq⟩)
    have hny : c ⟨y.1, y.2.1⟩ ≠ col := fun heq => y.2.2 (by
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨y.2.1, heq⟩)
    have hval_ne : (c ⟨x.1, x.2.1⟩).val ≠ (c ⟨y.1, y.2.1⟩).val := fun h => hvalid (Fin.ext h)
    have hnx_val : (c ⟨x.1, x.2.1⟩).val ≠ col.val := fun h => hnx (Fin.ext h)
    have hny_val : (c ⟨y.1, y.2.1⟩).val ≠ col.val := fun h => hny (Fin.ext h)
    simp only [ne_eq]
    split_ifs <;> simp only [Fin.mk.injEq] <;> omega
  exact tihany_clique_non_complete_indep_obstruction ha hb G hchi T hT_card A hA_indep hA_miss hrem

/-- For any `K_{a+1}` clique `Q` in a `K_{a+2}`-free graph `G`, the flower
    `F(Q) = {w | ∃ v ∈ Q, ∀ u ∈ Q, u ≠ v → G.Adj w u}` is `(a + 1)`-colorable,
    and hence `G - F(Q)` is NOT `(b - 3)`-colorable. -/
theorem tihany_omega_ap1_outside_flower_not_col {n a b : ℕ}
    (ha : 2 ≤ a) (hb : 3 ≤ b)
    (G : SimpleGraph (Fin n))
    (hchi : ¬ G.Colorable (a + b - 2))
    (hcf : G.CliqueFree (a + 2))
    (Q : Finset (Fin n)) (hQ_clique : G.IsNClique (a + 1) Q) :
    let F : Finset (Fin n) := Finset.univ.filter (fun w => ∃ v ∈ Q, ∀ u ∈ Q, u ≠ v → G.Adj w u)
    ¬ (G.induce {v : Fin n | v ∉ F}).Colorable (b - 3) := by
  intro F
  rintro ⟨c⟩
  have hQ_card : Q.card = a + 1 := hQ_clique.card_eq
  have hcard_Q : Fintype.card {q : Fin n // q ∈ Q} = a + 1 := by
    rw [Fintype.card_coe]; exact hQ_card
  let eQ : {q : Fin n // q ∈ Q} ≃ Fin (a + 1) := Fintype.equivFinOfCardEq hcard_Q
  have hpetal : ∀ w : Fin n, w ∈ F → {v : Fin n // v ∈ Q ∧ ∀ u ∈ Q, u ≠ v → G.Adj w u} := by
    intro w hw
    have hw' : ∃ v ∈ Q, ∀ u ∈ Q, u ≠ v → G.Adj w u := (Finset.mem_filter.mp hw).2
    exact ⟨Classical.choose hw', Classical.choose_spec hw'⟩
  have hpetal_indep : ∀ (x y v : Fin n), v ∈ Q →
      (∀ u ∈ Q, u ≠ v → G.Adj x u) →
      (∀ u ∈ Q, u ≠ v → G.Adj y u) →
      ¬ G.Adj x y := by
    intro x y v hvQ hx hy hxy
    have hx_not_Qerase : x ∉ Q.erase v := by
      intro hmem
      have hxQ := Finset.mem_of_mem_erase hmem
      have hxv := Finset.ne_of_mem_erase hmem
      exact (hx x hxQ hxv).ne rfl
    have hy_not_Qerase : y ∉ Q.erase v := by
      intro hmem
      have hyQ := Finset.mem_of_mem_erase hmem
      have hyv := Finset.ne_of_mem_erase hmem
      exact (hy y hyQ hyv).ne rfl
    have hxy_ne : x ≠ y := G.ne_of_adj hxy
    let K : Finset (Fin n) := insert x (insert y (Q.erase v))
    have hK_card : K.card = a + 2 := by
      have h1 : (Q.erase v).card = a := by rw [Finset.card_erase_of_mem hvQ, hQ_card]; omega
      have h2 : (insert y (Q.erase v)).card = a + 1 := by
        rw [Finset.card_insert_of_notMem hy_not_Qerase, h1]
      have hx_not : x ∉ insert y (Q.erase v) := by
        simp [hxy_ne, hx_not_Qerase]
      rw [Finset.card_insert_of_notMem hx_not, h2]
    have hK_clique : G.IsClique (K : Set (Fin n)) := by
      intro p hp q hq hpq
      simp only [K, Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, Finset.mem_erase] at hp hq
      rcases hp with rfl | rfl | ⟨hpv, hpQ⟩ <;> rcases hq with rfl | rfl | ⟨hqv, hqQ⟩
      · exact absurd rfl hpq
      · exact hxy
      · exact hx q hqQ hqv
      · exact hxy.symm
      · exact absurd rfl hpq
      · exact hy q hqQ hqv
      · exact (hx p hpQ hpv).symm
      · exact (hy p hpQ hpv).symm
      · exact hQ_clique.isClique hpQ hqQ hpq
    exact hcf K ⟨hK_clique, hK_card⟩
  have hcol : G.Colorable (a + b - 2) := by
    refine ⟨SimpleGraph.Coloring.mk (fun w =>
      if hwF : w ∈ F then
        let p := hpetal w hwF
        ⟨(eQ ⟨p.1, p.2.1⟩).val, by have := (eQ ⟨p.1, p.2.1⟩).isLt; omega⟩
      else
        ⟨(a + 1) + (c ⟨w, hwF⟩).val, by have := (c ⟨w, hwF⟩).isLt; omega⟩) ?_⟩
    intro x y hxy
    by_cases hxF : x ∈ F <;> by_cases hyF : y ∈ F
    · simp only [hxF, hyF, ↓reduceDIte, ne_eq, Fin.mk.injEq]
      intro heq
      have hfin : eQ ⟨(hpetal x hxF).1, (hpetal x hxF).2.1⟩ =
          eQ ⟨(hpetal y hyF).1, (hpetal y hyF).2.1⟩ := Fin.ext heq
      have hsub := eQ.injective hfin
      have hv_eq : (hpetal x hxF).1 = (hpetal y hyF).1 := congrArg Subtype.val hsub
      exact hpetal_indep x y (hpetal x hxF).1 (hpetal x hxF).2.1 (hpetal x hxF).2.2
        (hv_eq ▸ (hpetal y hyF).2.2) hxy
    · simp only [hxF, hyF, ↓reduceDIte, ne_eq, Fin.mk.injEq]
      have := (eQ ⟨(hpetal x hxF).1, (hpetal x hxF).2.1⟩).isLt; omega
    · simp only [hxF, hyF, ↓reduceDIte, ne_eq, Fin.mk.injEq]
      have := (eQ ⟨(hpetal y hyF).1, (hpetal y hyF).2.1⟩).isLt; omega
    · simp only [hxF, hyF, ↓reduceDIte, ne_eq, Fin.mk.injEq]
      intro heq
      have hceq : c ⟨x, hxF⟩ = c ⟨y, hyF⟩ := Fin.ext (by omega)
      exact c.valid (show (G.induce {v : Fin n | v ∉ F}).Adj ⟨x, hxF⟩ ⟨y, hyF⟩ from hxy) hceq
  exact hchi hcol

/-- Improved all-`n` order lower bound at `ω(G) = a + 1`:
    If `G` is `K_{a+2}`-free, not `(a + b - 2)`-colorable, has no `(a, b)`-split
    (specifically `G - T` is `(b - 1)`-colorable for every `K_a` `T ⊂ Q`),
    and contains a `K_{a+1}`, then:
      `n ≥ (a + 1) * (b - 1) + (b - 2)`.
    For `(3, 5)` at `ω = 4`, this gives **`n ≥ 19`** unconditionally! -/
theorem tihany_omega_ap1_order_improved {n a b : ℕ}
    (ha : 2 ≤ a) (hb : 3 ≤ b)
    (G : SimpleGraph (Fin n))
    (hchi : ¬ G.Colorable (a + b - 2))
    (hcf : G.CliqueFree (a + 2))
    (Q : Finset (Fin n)) (hQ_clique : G.IsNClique (a + 1) Q)
    (hno_split : ∀ v ∈ Q, (G.induce {w : Fin n | w ∉ Q.erase v}).Colorable (b - 1)) :
    (a + 1) * (b - 1) + (b - 2) ≤ n := by
  let S : Fin n → Finset (Fin n) := fun v =>
    Finset.univ.filter (fun w => ∀ u ∈ Q, u ≠ v → G.Adj w u)
  let F : Finset (Fin n) := Finset.univ.filter (fun w => ∃ v ∈ Q, ∀ u ∈ Q, u ≠ v → G.Adj w u)
  have hS_card : ∀ v ∈ Q, b - 1 ≤ (S v).card := by
    intro v hvQ
    rcases hno_split v hvQ with ⟨c⟩
    have hcard_Tv : (Q.erase v).card = a := by
      rw [Finset.card_erase_of_mem hvQ, hQ_clique.card_eq]; omega
    have hhex : ∀ col : Fin (b - 1), ∃ w ∈ S v,
        ∃ hw : w ∉ Q.erase v, c ⟨w, hw⟩ = col := by
      intro col
      rcases tihany_common_nbr_all_colors ha (by omega) G hchi (Q.erase v) hcard_Tv c col with
        ⟨w, hw_not, hw_adj, hw_col⟩
      refine ⟨w, ?_, hw_not, hw_col⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      intro u huQ huv
      exact hw_adj u (Finset.mem_erase.mpr ⟨huv, huQ⟩)
    let f : Fin (b - 1) → Fin n := fun col => Classical.choose (hhex col)
    have hf_mem : ∀ col, f col ∈ S v := fun col => (Classical.choose_spec (hhex col)).1
    have hf_inj : Function.Injective f := by
      intro c1 c2 hfeq
      rcases (Classical.choose_spec (hhex c1)).2 with ⟨h1, hc1⟩
      rcases (Classical.choose_spec (hhex c2)).2 with ⟨h2, hc2⟩
      have : (⟨f c1, h1⟩ : {w : Fin n // w ∉ Q.erase v}) = ⟨f c2, h2⟩ := Subtype.ext hfeq
      rw [← hc1, ← hc2, this]
    calc b - 1 = (Finset.univ : Finset (Fin (b - 1))).card := by simp
      _ = (Finset.univ.image f).card := (Finset.card_image_of_injective _ hf_inj).symm
      _ ≤ (S v).card := Finset.card_le_card (fun x hx => by
          rcases Finset.mem_image.mp hx with ⟨col, _, rfl⟩
          exact hf_mem col)
  have hS_disj : Set.PairwiseDisjoint (Q : Set (Fin n)) S := by
    intro v1 hv1 v2 hv2 hne
    change Disjoint (S v1) (S v2)
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hw1 hw2
    have hw_not_Q : w ∉ Q := by
      intro hwQ
      by_cases h1 : w = v1
      · exact (hw2 w hwQ (h1 ▸ hne)).ne rfl
      · exact (hw1 w hwQ h1).ne rfl
    let K : Finset (Fin n) := insert w Q
    have hK_card : K.card = a + 2 := by
      rw [Finset.card_insert_of_notMem hw_not_Q, hQ_clique.card_eq]
    have hK_clique : G.IsClique (K : Set (Fin n)) := by
      intro p hp q hq hpq
      simp only [K, Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hp hq
      rcases hp with rfl | hpQ <;> rcases hq with rfl | hqQ
      · exact absurd rfl hpq
      · by_cases h1 : q = v1
        · exact hw2 q hqQ (h1 ▸ hne)
        · exact hw1 q hqQ h1
      · by_cases h1 : p = v1
        · exact (hw2 p hpQ (h1 ▸ hne)).symm
        · exact (hw1 p hpQ h1).symm
      · exact hQ_clique.isClique hpQ hqQ hpq
    exact hcf K ⟨hK_clique, hK_card⟩
  have hF_eq : F = Q.biUnion S := by
    ext w
    simp [F, S]
  have hF_card : (a + 1) * (b - 1) ≤ F.card := by
    rw [hF_eq, Finset.card_biUnion hS_disj]
    calc (a + 1) * (b - 1) = ∑ _v ∈ Q, (b - 1) := by
          rw [Finset.sum_const, hQ_clique.card_eq, smul_eq_mul]
      _ ≤ ∑ v ∈ Q, (S v).card := Finset.sum_le_sum hS_card
  have hFc_card : b - 2 ≤ Fᶜ.card := by
    by_contra hlt
    push Not at hlt
    have hcard_sub : Fintype.card {v : Fin n // v ∉ F} ≤ b - 3 := by
      have h1 : Fintype.card {v : Fin n // v ∉ F} = Fᶜ.card :=
        Fintype.card_of_subtype Fᶜ (fun z => by simp)
      omega
    have hcol : (G.induce {v : Fin n | v ∉ F}).Colorable (b - 3) := by
      let e := Fintype.equivFin {v : Fin n // v ∉ F}
      refine ⟨SimpleGraph.Coloring.mk (fun v => ⟨(e v).val, by have := (e v).isLt; omega⟩) ?_⟩
      intro x y hxy heq
      have hxy_ne : x ≠ y := hxy.ne
      exact hxy_ne (e.injective (Fin.ext (by simpa using heq)))
    exact tihany_omega_ap1_outside_flower_not_col ha hb G hchi hcf Q hQ_clique hcol
  have hsum : F.card + Fᶜ.card = n := by
    rw [Finset.card_add_card_compl, Fintype.card_fin]
  omega

end Erdos628TihanyFlowerOutside
