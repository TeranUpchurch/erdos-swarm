import Mathlib

/-!
# Erdős Problem #628 — Unique `(a + 1)`-Coloring of Flowers at `ω = a + 1` for `(a, a + 2)`
(General `(a, a + 2)` including `(3, 5)` at `ω = 4`, ALL `n ∈ ℕ`)

Let `a ≥ 2` and `G` be a `K_{a+2}`-free graph on `Fin n` with `¬ G.Colorable (2 * a)`
(`χ(G) ≥ 2a + 1`, the `(a, a + 2)` Tihany threshold; for `a = 3`, this is `(3, 5)` at `ω = 4`!).
Let `Q` be any `K_{a+1}` clique in `G`, and let `F(Q) = ⋃_{v ∈ Q} S_v` be its
`(a + 1)`-petal flower, where `S_v = {w | ∀ u ∈ Q, u ≠ v → G.Adj w u}`.

1. **`tihany_flower_unique_coloring`**: In ANY `(a + 1)`-coloring `c` of an induced
   subgraph containing `F(Q)`, `c` is injective on `Q` and EVERY vertex `w ∈ S_v`
   is forced to have the exact color `c(v)`.
2. **`tihany_flower_no_universal_outside_in_col`**: No vertex `z` outside `F(Q)` that
   is adjacent to at least one vertex in EVERY petal `S_v` (`v ∈ Q`) can be included
   in ANY `(a + 1)`-colorable induced subgraph containing `F(Q)`.
3. **`tihany_flower_universal_hit_leaves_am1_col`**: If `G` has no `(a, a + 2)`-split
   and `z ∉ F(Q)` hits all `a + 1` petals of `F(Q)`, then `G - (F(Q) ∪ {z})` MUST be
   `(a - 1)`-colorable (for `(3, 5)`: **bipartite**)!
4. **`tihany_flower_universal_hit_outside_deg`**: Under the same hypotheses, `z` MUST
   have at least `a - 1` neighbors in `V \ (F(Q) ∪ {z})` (and hits every color class
   of every `(a - 1)`-coloring of `G - (F(Q) ∪ {z})`).

Pure-math, all `a ≥ 2`, all-`n`, standard Lean 4 axioms only.
-/

open SimpleGraph Finset
open scoped Classical

namespace Erdos628TihanyFlowerUniqueCol

/-- In any `(a + 1)`-coloring `c` of an induced subgraph `G[U]` containing `Q` (a `K_{a+1}`),
    every vertex `w ∈ U` in petal `S_v` (`∀ u ∈ Q, u ≠ v → G.Adj w u`) is forced to have
    color `c(v)`. -/
theorem tihany_flower_unique_coloring {n a : ℕ}
    (G : SimpleGraph (Fin n))
    (Q : Finset (Fin n)) (hQ : G.IsNClique (a + 1) Q)
    (U : Set (Fin n)) (hQU : ∀ q ∈ Q, q ∈ U)
    (c : (G.induce U).Coloring (Fin (a + 1)))
    {v w : Fin n} (hvQ : v ∈ Q) (hwU : w ∈ U)
    (hw_petal : ∀ u ∈ Q, u ≠ v → G.Adj w u) :
    c ⟨w, hwU⟩ = c ⟨v, hQU v hvQ⟩ := by
  -- `c` maps `Q` injectively into `Fin (a + 1)`, so it is surjective on `Q`!
  have hinj : Function.Injective (fun q : {x : Fin n // x ∈ Q} => c ⟨q.1, hQU q.1 q.2⟩) := by
    intro x y hxy; by_contra hne
    have hxy_ne : x.1 ≠ y.1 := fun h => hne (Subtype.ext h)
    exact c.valid (show (G.induce U).Adj ⟨x.1, hQU x.1 x.2⟩ ⟨y.1, hQU y.1 y.2⟩ from
      hQ.isClique x.2 y.2 hxy_ne) hxy
  have hcard : Fintype.card {x : Fin n // x ∈ Q} = Fintype.card (Fin (a + 1)) := by
    rw [Fintype.card_coe, hQ.card_eq, Fintype.card_fin]
  have hsurj : Function.Surjective (fun q : {x : Fin n // x ∈ Q} => c ⟨q.1, hQU q.1 q.2⟩) :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hcard⟩ |>.2
  obtain ⟨⟨u, huQ⟩, hu_eq⟩ := hsurj (c ⟨w, hwU⟩)
  by_cases huv : u = v
  · subst huv; exact hu_eq.symm
  · exfalso
    exact c.valid (show (G.induce U).Adj ⟨w, hwU⟩ ⟨u, hQU u huQ⟩ from hw_petal u huQ huv) hu_eq.symm

/-- No `(a + 1)`-colorable induced subgraph `G[U]` containing `F(Q)` can also contain
    a vertex `z` that is adjacent to at least one vertex in EVERY petal `S_v` (`v ∈ Q`). -/
theorem tihany_flower_no_universal_outside_in_col {n a : ℕ}
    (G : SimpleGraph (Fin n))
    (Q : Finset (Fin n)) (hQ : G.IsNClique (a + 1) Q)
    (U : Set (Fin n))
    (hFU : ∀ w : Fin n, (∃ v ∈ Q, ∀ u ∈ Q, u ≠ v → G.Adj w u) → w ∈ U)
    {z : Fin n} (hzU : z ∈ U)
    (hz_hits : ∀ v ∈ Q, ∃ w : Fin n, (∀ u ∈ Q, u ≠ v → G.Adj w u) ∧ G.Adj z w) :
    ¬ (G.induce U).Colorable (a + 1) := by
  rintro ⟨c⟩
  have hQU : ∀ q ∈ Q, q ∈ U := fun q hqQ =>
    hFU q ⟨q, hqQ, fun u huQ huq => hQ.isClique hqQ huQ huq.symm⟩
  -- Since `c` is surjective on `Q`, `c ⟨z, hzU⟩ = c ⟨v, _⟩` for some `v ∈ Q`!
  have hinj : Function.Injective (fun q : {x : Fin n // x ∈ Q} => c ⟨q.1, hQU q.1 q.2⟩) := by
    intro x y hxy; by_contra hne
    exact c.valid (show (G.induce U).Adj ⟨x.1, hQU x.1 x.2⟩ ⟨y.1, hQU y.1 y.2⟩ from
      hQ.isClique x.2 y.2 (fun h => hne (Subtype.ext h))) hxy
  have hcard : Fintype.card {x : Fin n // x ∈ Q} = Fintype.card (Fin (a + 1)) := by
    rw [Fintype.card_coe, hQ.card_eq, Fintype.card_fin]
  have hsurj := ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hcard⟩).2
  obtain ⟨⟨v, hvQ⟩, hv_eq⟩ := hsurj (c ⟨z, hzU⟩)
  obtain ⟨w, hw_petal, hzw⟩ := hz_hits v hvQ
  have hwU : w ∈ U := hFU w ⟨v, hvQ, hw_petal⟩
  have hcw : c ⟨w, hwU⟩ = c ⟨v, hQU v hvQ⟩ :=
    tihany_flower_unique_coloring G Q hQ U hQU c hvQ hwU hw_petal
  exact c.valid (show (G.induce U).Adj ⟨z, hzU⟩ ⟨w, hwU⟩ from hzw) (hv_eq.symm.trans hcw.symm)

/-- If `G` has NO `(a, a + 2)`-split, `Q` is a `K_{a+1}`, and `z ∉ F(Q)` hits all `a + 1`
    petals of `F(Q)`, then `G - (F(Q) ∪ {z})` MUST be `(a - 1)`-colorable!
    (For `(3, 5)` at `ω = 4`, `G - (F(Q) ∪ {z})` is bipartite!) -/
theorem tihany_flower_universal_hit_leaves_am1_col {n a : ℕ}
    (G : SimpleGraph (Fin n))
    (hno_split : ∀ S : Finset (Fin n),
      (G.induce {v : Fin n | v ∈ S}).Colorable (a - 1) ∨
      (G.induce {v : Fin n | v ∉ S}).Colorable (a + 1))
    (Q : Finset (Fin n)) (hQ : G.IsNClique (a + 1) Q)
    (z : Fin n)
    (hz_hits : ∀ v ∈ Q, ∃ w : Fin n, (∀ u ∈ Q, u ≠ v → G.Adj w u) ∧ G.Adj z w) :
    let F : Finset (Fin n) := Finset.univ.filter (fun w => ∃ v ∈ Q, ∀ u ∈ Q, u ≠ v → G.Adj w u)
    (G.induce {v : Fin n | v ∉ F ∧ v ≠ z}).Colorable (a - 1) := by
  intro F
  let S : Finset (Fin n) := (insert z F)ᶜ
  have hS_eq : {v : Fin n | v ∈ S} = {v : Fin n | v ∉ F ∧ v ≠ z} := by
    ext v; simp [S, and_comm]
  rcases hno_split S with hSa | hSb
  · rwa [hS_eq] at hSa
  · exfalso
    have hFU : ∀ w : Fin n, (∃ v ∈ Q, ∀ u ∈ Q, u ≠ v → G.Adj w u) → w ∉ S := by
      intro w hw; simp [S, F, hw]
    have hzU : z ∉ S := by simp [S]
    exact tihany_flower_no_universal_outside_in_col G Q hQ {v : Fin n | v ∉ S} hFU hzU hz_hits hSb

/-- Under the same hypotheses (with `G` `K_{a+2}`-free and `¬ G.Colorable (2 * a)`),
    any vertex `z ∉ F(Q)` hitting all `a + 1` petals of `F(Q)` must hit EVERY color class
    of every `(a - 1)`-coloring of `G - (F(Q) ∪ {z})`, and hence has at least `a - 1`
    neighbors in `V \ (F(Q) ∪ {z})`! -/
theorem tihany_flower_universal_hit_outside_deg {n a : ℕ} (ha : 2 ≤ a)
    (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (2 * a))
    (hcf : G.CliqueFree (a + 2))
    (hno_split : ∀ S : Finset (Fin n),
      (G.induce {v : Fin n | v ∈ S}).Colorable (a - 1) ∨
      (G.induce {v : Fin n | v ∉ S}).Colorable (a + 1))
    (Q : Finset (Fin n)) (hQ : G.IsNClique (a + 1) Q)
    (z : Fin n)
    (hz_hits : ∀ v ∈ Q, ∃ w : Fin n, (∀ u ∈ Q, u ≠ v → G.Adj w u) ∧ G.Adj z w) :
    let F : Finset (Fin n) := Finset.univ.filter (fun w => ∃ v ∈ Q, ∀ u ∈ Q, u ≠ v → G.Adj w u)
    a - 1 ≤ (Finset.univ.filter (fun y : Fin n => y ∉ F ∧ y ≠ z ∧ G.Adj z y)).card := by
  intro F
  obtain ⟨c⟩ := tihany_flower_universal_hit_leaves_am1_col G hno_split Q hQ z hz_hits
  -- Also F(Q) is (a + 1)-colorable (since G is K_{a+2}-free, each petal is independent and pairwise disjoint)
  have hQ_card : Q.card = a + 1 := hQ.card_eq
  let eQ : {q : Fin n // q ∈ Q} ≃ Fin (a + 1) := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hQ_card)
  have hpetal : ∀ w : Fin n, w ∈ F → {v : Fin n // v ∈ Q ∧ ∀ u ∈ Q, u ≠ v → G.Adj w u} := fun w hw =>
    ⟨Classical.choose (Finset.mem_filter.mp hw).2, Classical.choose_spec (Finset.mem_filter.mp hw).2⟩
  have hpetal_indep : ∀ (x y v : Fin n), v ∈ Q →
      (∀ u ∈ Q, u ≠ v → G.Adj x u) → (∀ u ∈ Q, u ≠ v → G.Adj y u) → ¬ G.Adj x y := by
    intro x y v hvQ hx hy hxy
    have hx_not : x ∉ Q.erase v := fun hm => (hx x (Finset.mem_of_mem_erase hm) (Finset.ne_of_mem_erase hm)).ne rfl
    have hy_not : y ∉ Q.erase v := fun hm => (hy y (Finset.mem_of_mem_erase hm) (Finset.ne_of_mem_erase hm)).ne rfl
    let K : Finset (Fin n) := insert x (insert y (Q.erase v))
    have hK_card : K.card = a + 2 := by
      rw [Finset.card_insert_of_notMem (by simp [hxy.ne, hx_not]),
          Finset.card_insert_of_notMem hy_not, Finset.card_erase_of_mem hvQ, hQ_card]; omega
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
      · exact hQ.isClique hpQ hqQ hpq
    exact hcf K ⟨hK_clique, hK_card⟩
  -- Every color col : Fin (a - 1) MUST appear on a neighbor of z in G - (F ∪ {z})!
  have hall_col : ∀ col : Fin (a - 1),
      ∃ y : Fin n, ∃ hy : y ∉ F ∧ y ≠ z, G.Adj z y ∧ c ⟨y, hy⟩ = col := by
    intro col; by_contra hnone; push Not at hnone
    apply hnot
    refine ⟨Coloring.mk (fun w =>
      if hwF : w ∈ F then
        let p := hpetal w hwF
        ⟨(eQ ⟨p.1, p.2.1⟩).val, by have := (eQ ⟨p.1, p.2.1⟩).isLt; omega⟩
      else if hwz : w = z then
        ⟨(a + 1) + col.val, by have := col.isLt; omega⟩
      else
        ⟨(a + 1) + (c ⟨w, ⟨hwF, hwz⟩⟩).val, by have := (c ⟨w, ⟨hwF, hwz⟩⟩).isLt; omega⟩) ?_⟩
    intro x y hxy
    by_cases hxF : x ∈ F <;> by_cases hyF : y ∈ F
    · simp only [hxF, hyF, ↓reduceDIte, ne_eq, Fin.mk.injEq]
      intro heq
      have hv_eq : (hpetal x hxF).1 = (hpetal y hyF).1 :=
        congrArg Subtype.val (eQ.injective (Fin.ext heq))
      exact hpetal_indep x y (hpetal x hxF).1 (hpetal x hxF).2.1 (hpetal x hxF).2.2
        (hv_eq ▸ (hpetal y hyF).2.2) hxy
    · by_cases hyz : y = z
      · simp only [hxF, hyF, ↓reduceDIte]; simp only [hyz, ↓reduceDIte, ne_eq, Fin.mk.injEq]
        have := (eQ ⟨(hpetal x hxF).1, (hpetal x hxF).2.1⟩).isLt; omega
      · simp only [hxF, hyF, hyz, ↓reduceDIte, ne_eq, Fin.mk.injEq]
        have := (eQ ⟨(hpetal x hxF).1, (hpetal x hxF).2.1⟩).isLt; omega
    · by_cases hxz : x = z
      · simp only [hxF, hyF, ↓reduceDIte]; simp only [hxz, ↓reduceDIte, ne_eq, Fin.mk.injEq]
        have := (eQ ⟨(hpetal y hyF).1, (hpetal y hyF).2.1⟩).isLt; omega
      · simp only [hxF, hxz, hyF, ↓reduceDIte, ne_eq, Fin.mk.injEq]
        have := (eQ ⟨(hpetal y hyF).1, (hpetal y hyF).2.1⟩).isLt; omega
    · by_cases hxz : x = z <;> by_cases hyz : y = z
      · exact absurd (hxz.trans hyz.symm) hxy.ne
      · subst hxz; simp only [hxF, hyF, hyz, ↓reduceDIte, ne_eq, Fin.mk.injEq]
        intro heq; exact hnone y ⟨hyF, hyz⟩ hxy (Fin.ext (by omega))
      · subst hyz; simp only [hxF, hxz, hyF, ↓reduceDIte, ne_eq, Fin.mk.injEq]
        intro heq; exact hnone x ⟨hxF, hxz⟩ hxy.symm (Fin.ext (by omega))
      · simp only [hxF, hxz, hyF, hyz, ↓reduceDIte, ne_eq, Fin.mk.injEq]
        intro heq
        exact c.valid (show (G.induce {v : Fin n | v ∉ F ∧ v ≠ z}).Adj ⟨x, ⟨hxF, hxz⟩⟩ ⟨y, ⟨hyF, hyz⟩⟩ from hxy)
          (Fin.ext (by omega))
  let Nout := Finset.univ.filter (fun y : Fin n => y ∉ F ∧ y ≠ z ∧ G.Adj z y)
  let f : Fin (a - 1) → Fin n := fun col => Classical.choose (hall_col col)
  have hf_mem : ∀ col, f col ∈ Nout := by
    intro col
    obtain ⟨hy, hadj, _⟩ := Classical.choose_spec (hall_col col)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy.1, hy.2, hadj⟩
  have hf_inj : Function.Injective f := by
    intro c1 c2 heq
    obtain ⟨h1, _, hc1⟩ := Classical.choose_spec (hall_col c1)
    obtain ⟨h2, _, hc2⟩ := Classical.choose_spec (hall_col c2)
    have hsub : (⟨f c1, h1⟩ : {v : Fin n // v ∉ F ∧ v ≠ z}) = ⟨f c2, h2⟩ := Subtype.ext heq
    rw [← hc1, ← hc2, hsub]
  calc a - 1 = (Finset.univ : Finset (Fin (a - 1))).card := by simp
    _ = (Finset.univ.image f).card := (Finset.card_image_of_injective _ hf_inj).symm
    _ ≤ Nout.card := Finset.card_le_card (fun x hx => by
        rcases Finset.mem_image.mp hx with ⟨col, _, rfl⟩; exact hf_mem col)

end Erdos628TihanyFlowerUniqueCol
