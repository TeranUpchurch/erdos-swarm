import Mathlib

-- General-k Non-Bipartite Outside & Diameter-Order Theorem for ALL k ≥ 4 (Erdős Problem #628):
--
-- For EVERY `k`-chromatic double-critical graph `G` (`k ≥ 4`, `¬ G.Colorable (k - 1)`,
-- `∀ ab, (G - {a, b}).Colorable (k - 2)`):
--   1. (dc_nbr_is_k_sub_3_colorable): For EVERY vertex `u` whose non-neighborhood `B(u) = V \ N[u]`
--      contains an edge, the open neighborhood `G[N(u)]` is `(k - 3)`-colorable!
--   2. (dc_outside_not_bipartite): Consequently, for EVERY such vertex `u`, the non-neighborhood
--      `G[B(u)]` is **NOT `2`-colorable (`χ(G[B(u)]) ≥ 3`)**!
--   3. (dc_diameter_ge_3_order_bound): Whenever `δ(G) ≥ k + 1` and two vertices `u, w` lie at
--      distance `≥ 3` (`u ≠ w`, `¬ G.Adj u w`, `N(u) ∩ N(w) = ∅`), the order satisfies
--      **`2 * k + 4 ≤ n`**! (In particular, for `k = 6` with `δ ≥ 8`, `n ≥ 18`, so any `k = 6`
--      double-critical graph on `n ≤ 17` must have diameter `2`!)

namespace Erdos628DCOutsideChromaticGe3

open Finset SimpleGraph
open scoped Classical

/-- **Theorem 1 (`dc_nbr_is_k_sub_3_colorable`)**:
If `B(u) = {v | v ≠ u ∧ ¬ G.Adj u v}` contains an edge `w z`, then `G[N(u)]` is `(k - 3)`-colorable! -/
theorem dc_nbr_is_k_sub_3_colorable {n k : ℕ} (hk : 3 ≤ k) (G : SimpleGraph (Fin n))
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable (k - 2))
    (u : Fin n) {w z : Fin n}
    (hwu : w ≠ u) (hnw : ¬ G.Adj u w) (hzu : z ≠ u) (hnz : ¬ G.Adj u z) (hwz : G.Adj w z) :
    (G.induce {v : Fin n | G.Adj u v}).Colorable (k - 3) := by
  obtain ⟨c⟩ := hdbl hwz
  have hu_in : u ∈ ({w, z} : Set (Fin n))ᶜ := by simp [hwu.symm, hzu.symm]
  have hNu_in : ∀ v : Fin n, G.Adj u v → v ∈ ({w, z} : Set (Fin n))ᶜ := by
    intro v huv hmem
    rcases hmem with h1 | h2
    · exact hnw (h1 ▸ huv)
    · exact hnz ((Set.mem_singleton_iff.mp h2) ▸ huv)
  let cu := c ⟨u, hu_in⟩
  let rest : Finset (Fin (k - 2)) := Finset.univ.erase cu
  have hrest_card : rest.card = k - 3 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; omega
  let eRest : rest ≃ Fin (k - 3) := Finset.equivFinOfCardEq hrest_card
  have hne_cu : ∀ v : ↥{v : Fin n | G.Adj u v}, c ⟨v.1, hNu_in v.1 v.2⟩ ≠ cu := fun v h =>
    c.valid (show (G.induce ({w, z} : Set (Fin n))ᶜ).Adj ⟨u, hu_in⟩ ⟨v.1, hNu_in v.1 v.2⟩ from v.2) h.symm
  refine ⟨Coloring.mk
    (fun v => eRest ⟨c ⟨v.1, hNu_in v.1 v.2⟩, Finset.mem_erase.mpr ⟨hne_cu v, Finset.mem_univ _⟩⟩) ?_⟩
  intro p q hpq heq
  have hinj := congrArg Subtype.val (eRest.injective heq)
  exact c.valid (show (G.induce ({w, z} : Set (Fin n))ᶜ).Adj ⟨p.1, hNu_in p.1 p.2⟩ ⟨q.1, hNu_in q.1 q.2⟩ from hpq) hinj

/-- **Theorem 2 (`dc_outside_not_bipartite`)**:
For ALL `k ≥ 4` and ALL `n ∈ ℕ`, if `B(u) = {v | v ≠ u ∧ ¬ G.Adj u v}` contains an edge `w z`,
then **`G[B(u)]` is NOT `2`-colorable (`χ(G[B(u)]) ≥ 3`)**! -/
theorem dc_outside_not_bipartite {n k : ℕ} (hk : 4 ≤ k) (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (k - 1))
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable (k - 2))
    (u : Fin n) {w z : Fin n}
    (hwu : w ≠ u) (hnw : ¬ G.Adj u w) (hzu : z ≠ u) (hnz : ¬ G.Adj u z) (hwz : G.Adj w z) :
    ¬ (G.induce {v : Fin n | v ≠ u ∧ ¬ G.Adj u v}).Colorable 2 := by
  rintro ⟨cB⟩
  obtain ⟨cN⟩ := dc_nbr_is_k_sub_3_colorable (by omega) G hdbl u hwu hnw hzu hnz hwz
  apply hnot
  -- Color `N(u)` with `0 .. k - 4`, `u` with `k - 3`, and `B(u)` with `{k - 3, k - 2}`!
  let d : Fin n → Fin (k - 1) := fun x =>
    if hxN : G.Adj u x then
      ⟨(cN ⟨x, hxN⟩).val, by have := (cN ⟨x, hxN⟩).isLt; omega⟩
    else if hxu : x = u then
      ⟨k - 3, by omega⟩
    else
      ⟨(k - 3) + (cB ⟨x, ⟨hxu, hxN⟩⟩).val, by have := (cB ⟨x, ⟨hxu, hxN⟩⟩).isLt; omega⟩
  have hd_N : ∀ (x : Fin n) (hxN : G.Adj u x),
      d x = ⟨(cN ⟨x, hxN⟩).val, by have := (cN ⟨x, hxN⟩).isLt; omega⟩ := by
    intro x hxN; dsimp only [d]; rw [dif_pos hxN]
  have hd_u : d u = ⟨k - 3, by omega⟩ := by
    dsimp only [d]; rw [dif_neg (G.loopless.irrefl u), dif_pos rfl]
  have hd_B : ∀ (x : Fin n) (hxu : x ≠ u) (hxN : ¬ G.Adj u x),
      d x = ⟨(k - 3) + (cB ⟨x, ⟨hxu, hxN⟩⟩).val, by have := (cB ⟨x, ⟨hxu, hxN⟩⟩).isLt; omega⟩ := by
    intro x hxu hxN; dsimp only [d]; rw [dif_neg hxN, dif_neg hxu]
  refine ⟨Coloring.mk d ?_⟩
  intro p q hpq
  by_cases hpN : G.Adj u p
  · by_cases hqN : G.Adj u q
    · rw [hd_N p hpN, hd_N q hqN]
      intro he; have hv := congrArg Fin.val he; dsimp at hv
      exact cN.valid (show (G.induce {v : Fin n | G.Adj u v}).Adj ⟨p, hpN⟩ ⟨q, hqN⟩ from hpq) (Fin.ext hv)
    · by_cases hqu : q = u
      · rw [hqu, hd_N p hpN, hd_u]
        intro he; have hv := congrArg Fin.val he; dsimp at hv; have := (cN ⟨p, hpN⟩).isLt; omega
      · rw [hd_N p hpN, hd_B q hqu hqN]
        intro he; have hv := congrArg Fin.val he; dsimp at hv; have := (cN ⟨p, hpN⟩).isLt; omega
  · by_cases hpu : p = u
    · have hqN : G.Adj u q := hpu ▸ hpq
      rw [hpu, hd_u, hd_N q hqN]
      intro he; have hv := congrArg Fin.val he; dsimp at hv; have := (cN ⟨q, hqN⟩).isLt; omega
    · by_cases hqN : G.Adj u q
      · rw [hd_B p hpu hpN, hd_N q hqN]
        intro he; have hv := congrArg Fin.val he; dsimp at hv; have := (cN ⟨q, hqN⟩).isLt; omega
      · by_cases hqu : q = u
        · exact absurd (hqu ▸ hpq.symm) hpN
        · rw [hd_B p hpu hpN, hd_B q hqu hqN]
          intro he; have hv := congrArg Fin.val he; dsimp at hv
          exact cB.valid (show (G.induce {v : Fin n | v ≠ u ∧ ¬ G.Adj u v}).Adj ⟨p, ⟨hpu, hpN⟩⟩ ⟨q, ⟨hqu, hqN⟩⟩ from hpq)
            (Fin.ext (by omega))

/-- **Theorem 3 (`dc_diameter_ge_3_order_bound`)**:
If `δ(G) ≥ d` and two vertices `u, w` have `u ≠ w`, `¬ G.Adj u w`, and `N(u) ∩ N(w) = ∅`,
then **`2 * d + 2 ≤ n`**! (For `δ ≥ k + 1`, this gives `2 * k + 4 ≤ n`!) -/
theorem dc_diameter_ge_3_order_bound {n d : ℕ} (G : SimpleGraph (Fin n))
    (hdelta : ∀ v : Fin n, d ≤ (Finset.univ.filter (fun x : Fin n => G.Adj v x)).card)
    {u w : Fin n} (huw : u ≠ w) (hnadj : ¬ G.Adj u w)
    (hno_cn : ∀ x : Fin n, ¬ (G.Adj u x ∧ G.Adj w x)) :
    2 * d + 2 ≤ n := by
  let Nu := insert u (Finset.univ.filter (fun x : Fin n => G.Adj u x))
  let Nw := insert w (Finset.univ.filter (fun x : Fin n => G.Adj w x))
  have hdisj : Disjoint Nu Nw := by
    rw [Finset.disjoint_left]
    intro x hxu hxw
    rcases Finset.mem_insert.mp hxu with rfl | hxu'
    · rcases Finset.mem_insert.mp hxw with h1 | hxw'
      · exact huw h1
      · exact hnadj (Finset.mem_filter.mp hxw').2.symm
    · rcases Finset.mem_insert.mp hxw with h1 | hxw'
      · exact hnadj (h1 ▸ (Finset.mem_filter.mp hxu').2)
      · exact hno_cn x ⟨(Finset.mem_filter.mp hxu').2, (Finset.mem_filter.mp hxw').2⟩
  have hu_not : u ∉ Finset.univ.filter (fun x : Fin n => G.Adj u x) := by
    intro h; exact (Finset.mem_filter.mp h).2.ne rfl
  have hw_not : w ∉ Finset.univ.filter (fun x : Fin n => G.Adj w x) := by
    intro h; exact (Finset.mem_filter.mp h).2.ne rfl
  have hNu_ge : d + 1 ≤ Nu.card := by
    rw [Finset.card_insert_of_notMem hu_not]; have := hdelta u; omega
  have hNw_ge : d + 1 ≤ Nw.card := by
    rw [Finset.card_insert_of_notMem hw_not]; have := hdelta w; omega
  have hle := Finset.card_le_univ (Nu ∪ Nw)
  rw [Finset.card_union_of_disjoint hdisj, Fintype.card_fin] at hle
  omega

end Erdos628DCOutsideChromaticGe3
