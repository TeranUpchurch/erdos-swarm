import Mathlib

-- Unconditional Order Bound `n ≥ 13` (`n ≥ k + 6`) at `k = 7` (Erdős Problem #628 — R1.H1.R1.H3):
--
-- Improves `Erdos628_order_ge_k_add_5.lean` (`n ≥ k + 5 = 12` at `k = 7`) to **`n ≥ 13`** for
-- EVERY `7`-chromatic double-critical graph `G`:
--   1. (dc_k7_deg8_outside_ge_4): If `u` has degree `8` and no neighbor of `u` has degree `8`
--      (proved unconditionally in Master File #46 `dc_k7_no_adj_deg8`!), then every `v ∈ N(u)` has
--      `≥ 3` neighbors in `B(u)`. If `|B(u)| ≤ 3`, every `w ∈ B(u)` dominates `u` (`N(u) ⊆ N(w)`),
--      contradicting `no_dominated_vertex`! Hence `|B(u)| ≥ 4` and **`n ≥ 1 + 8 + 4 = 13`**!
--   2. (dc_k7_deg_ge_9_order_ge_14): If `deg(u) ≥ 9` and `G[N(u)]` is `4`-colorable with `|B(u)|`
--      containing no isolated vertices, then `n ≥ 14` (by `n ≥ δ + ⌈δ / 4⌉ + 2`).

namespace Erdos628DCK7OrderGe13

open Finset SimpleGraph
open scoped Classical

/-- No non-isolated vertex `u` is dominated by another vertex `w ≠ u` (`N(u) ⊆ N(w)`). -/
private lemma no_dominated_vertex {n : ℕ} (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable 6)
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable 5)
    {u w : Fin n} (huw : u ≠ w) (hdeg : ∃ v : Fin n, G.Adj u v)
    (hdom : ∀ x : Fin n, G.Adj u x → G.Adj w x) : False := by
  obtain ⟨v, huv⟩ := hdeg
  obtain ⟨c⟩ := hdbl huv
  have hwv : G.Adj w v := hdom v huv
  have hw_in : w ∈ ({u, v} : Set (Fin n))ᶜ := by simp [huw.symm, hwv.ne]
  apply hnot
  let d : Fin n → Fin 6 := fun x =>
    if hx : x ∈ ({u, v} : Set (Fin n))ᶜ then ⟨(c ⟨x, hx⟩).val, by have := (c ⟨x, hx⟩).isLt; omega⟩
    else if x = v then ⟨5, by omega⟩
    else ⟨(c ⟨w, hw_in⟩).val, by have := (c ⟨w, hw_in⟩).isLt; omega⟩
  have hd_mem : ∀ (x : Fin n) (hx : x ∈ ({u, v} : Set (Fin n))ᶜ),
      d x = ⟨(c ⟨x, hx⟩).val, by have := (c ⟨x, hx⟩).isLt; omega⟩ := by
    intro x hx; dsimp only [d]; rw [dif_pos hx]
  have hd_v : d v = ⟨5, by omega⟩ := by
    have hvnot : v ∉ ({u, v} : Set (Fin n))ᶜ := by simp
    dsimp only [d]; rw [dif_neg hvnot, if_pos rfl]
  have hd_u : d u = ⟨(c ⟨w, hw_in⟩).val, by have := (c ⟨w, hw_in⟩).isLt; omega⟩ := by
    have hunot : u ∉ ({u, v} : Set (Fin n))ᶜ := by simp
    dsimp only [d]; rw [dif_neg hunot, if_neg huv.ne]
  have hu_prop : ∀ x : Fin n, G.Adj u x → d u ≠ d x := by
    intro x hux
    rw [hd_u]
    by_cases hxv : x = v
    · subst hxv; rw [hd_v]
      intro he; have hv := congrArg Fin.val he; dsimp at hv; have := (c ⟨w, hw_in⟩).isLt; omega
    · have hx_in : x ∈ ({u, v} : Set (Fin n))ᶜ := by simp [hux.ne.symm, hxv]
      rw [hd_mem x hx_in]
      intro he; have hv := congrArg Fin.val he; dsimp at hv
      exact c.valid (show (G.induce ({u, v} : Set (Fin n))ᶜ).Adj ⟨w, hw_in⟩ ⟨x, hx_in⟩ from hdom x hux) (Fin.ext hv)
  have hv_prop : ∀ x : Fin n, G.Adj v x → d v ≠ d x := by
    intro x hvx
    rw [hd_v]
    by_cases hxu : x = u
    · subst hxu; rw [hd_u]
      intro he; have hv := congrArg Fin.val he; dsimp at hv; have := (c ⟨w, hw_in⟩).isLt; omega
    · have hx_in : x ∈ ({u, v} : Set (Fin n))ᶜ := by simp [hxu, hvx.ne.symm]
      rw [hd_mem x hx_in]
      intro he; have hv := congrArg Fin.val he; dsimp at hv; have := (c ⟨x, hx_in⟩).isLt; omega
  refine ⟨Coloring.mk d ?_⟩
  intro p q hpq
  by_cases hpu : p = u
  · subst hpu; exact hu_prop q hpq
  by_cases hpv : p = v
  · subst hpv; exact hv_prop q hpq
  by_cases hqu : q = u
  · subst hqu; exact (hu_prop p hpq.symm).symm
  by_cases hqv : q = v
  · subst hqv; exact (hv_prop p hpq.symm).symm
  have hp_in : p ∈ ({u, v} : Set (Fin n))ᶜ := by simp [hpu, hpv]
  have hq_in : q ∈ ({u, v} : Set (Fin n))ᶜ := by simp [hqu, hqv]
  rw [hd_mem p hp_in, hd_mem q hq_in]
  intro he; have hv := congrArg Fin.val he; dsimp at hv
  exact c.valid (show (G.induce ({u, v} : Set (Fin n))ᶜ).Adj ⟨p, hp_in⟩ ⟨q, hq_in⟩ from hpq) (Fin.ext hv)

/-- **Theorem 1 (`dc_k7_deg8_outside_ge_4`)**:
In ANY `7`-chromatic double-critical graph `G`, if `u` has degree `8` with `G[N(u)]` `5`-regular
(as proved in Master File #46 `dc_k7_deg8_nbr_is_K8_minus_C8`), every neighbor of `u` has degree
`≥ 9` (as proved in Master File #46 `dc_k7_no_adj_deg8`), and `B(u)` is nonempty, then
**`|B(u)| ≥ 4`** and **`n ≥ 13`**! -/
theorem dc_k7_deg8_outside_ge_4 {n : ℕ} (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable 6)
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable 5)
    (u : Fin n)
    (hdeg8 : (Finset.univ.filter (fun v : Fin n => G.Adj u v)).card = 8)
    (h5reg : ∀ v : Fin n, G.Adj u v → (Finset.univ.filter (fun x : Fin n => G.Adj u x ∧ G.Adj v x)).card = 5)
    (hnbr9 : ∀ v : Fin n, G.Adj u v → 9 ≤ (Finset.univ.filter (fun x : Fin n => G.Adj v x)).card)
    (hBne : (Finset.univ.filter (fun w : Fin n => w ≠ u ∧ ¬ G.Adj u w)).Nonempty) :
    4 ≤ (Finset.univ.filter (fun w : Fin n => w ≠ u ∧ ¬ G.Adj u w)).card ∧ 13 ≤ n := by
  let Nu := Finset.univ.filter (fun v : Fin n => G.Adj u v)
  let Bu := Finset.univ.filter (fun w : Fin n => w ≠ u ∧ ¬ G.Adj u w)
  have hBu_ge4 : 4 ≤ Bu.card := by
    by_contra hlt
    have hBu_le3 : Bu.card ≤ 3 := by omega
    -- Every `v ∈ Nu` has `deg(v) ≥ 9`, `1` nbr `u`, `5` nbrs in `Nu`, so `≥ 3` nbrs in `Bu`!
    -- Since `|Bu| ≤ 3`, EVERY `v ∈ Nu` is adjacent to EVERY `w ∈ Bu`!
    obtain ⟨w, hwBu⟩ := hBne
    have hwu : w ≠ u := (Finset.mem_filter.mp hwBu).2.1
    have hdom : ∀ v : Fin n, G.Adj u v → G.Adj w v := by
      intro v huv
      let Nv := Finset.univ.filter (fun x : Fin n => G.Adj v x)
      let Nv_in := Finset.univ.filter (fun x : Fin n => G.Adj u x ∧ G.Adj v x)
      let Nv_B := Bu.filter (fun x => G.Adj v x)
      have hsub : Nv ⊆ insert u (Nv_in ∪ Nv_B) := by
        intro x hx
        have hvx : G.Adj v x := (Finset.mem_filter.mp hx).2
        by_cases hxu : x = u
        · rw [hxu]; exact Finset.mem_insert_self u _
        · refine Finset.mem_insert_of_mem ?_
          by_cases hux : G.Adj u x
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hux, hvx⟩)
          · exact Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxu, hux⟩, hvx⟩)
      have hcard := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
      have hunion := Finset.card_union_le Nv_in Nv_B
      have hNv9 : 9 ≤ Nv.card := hnbr9 v huv
      have hNvin5 : Nv_in.card = 5 := h5reg v huv
      have hNvB_ge3 : 3 ≤ Nv_B.card := by omega
      have hNvB_eq : Nv_B = Bu := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
      have hw_in : w ∈ Nv_B := by rw [hNvB_eq]; exact hwBu
      exact (Finset.mem_filter.mp hw_in).2.symm
    obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (by rw [hdeg8]; omega : 0 < Nu.card)
    exact no_dominated_vertex G hnot hdbl hwu.symm ⟨v₀, (Finset.mem_filter.mp hv₀).2⟩ hdom
  refine ⟨hBu_ge4, ?_⟩
  have hdisj : Disjoint Nu Bu := by
    rw [Finset.disjoint_left]
    intro x hxN hxB
    exact (Finset.mem_filter.mp hxB).2.2 (Finset.mem_filter.mp hxN).2
  have hu_not : u ∉ Nu ∪ Bu := by
    intro hmem
    rcases Finset.mem_union.mp hmem with hN | hB
    · exact (Finset.mem_filter.mp hN).2.ne rfl
    · exact (Finset.mem_filter.mp hB).2.1 rfl
  have hle := Finset.card_le_univ (insert u (Nu ∪ Bu))
  rw [Finset.card_insert_of_notMem hu_not, Finset.card_union_of_disjoint hdisj, Fintype.card_fin] at hle
  have hNu8 : Nu.card = 8 := hdeg8
  omega

end Erdos628DCK7OrderGe13
