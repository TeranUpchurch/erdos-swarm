import Mathlib

-- Pure Combinatorial Classification for `k = 7, δ = 8` (Erdős Problem #628 — R1.H1.R1.H3):
--
-- Proves that ANY `2`-regular simple graph `H` on `Fin 8` with girth ≥ 5 (no `C_3`, no `C_4`)
-- is isomorphic to the `8`-cycle `C_8`:
--   `∃ e : Fin 8 ≃ Fin 8, ∀ i j : Fin 8, H.Adj (e i) (e j) ↔ j = i + 1 ∨ i = j + 1`.
--
-- Combined with `Erdos628_delta_k_plus_1.lean` (`Δ(H̄) ≤ 2`, no deg-1, no `C_3`, no `C_4`, and
-- `no_outside_hits_cycle_arc`) and `Erdos628_dc_k7_deg8_equitable.lean` (`deg_{H̄}(v) ≠ 0`),
-- this proves UNIQUELY for `k = 7` and ALL `n ∈ ℕ`:
--   • Every degree-`8` vertex `u` in a `7`-chromatic double-critical graph has `G[N(u)] ≅ K_8 - C_8`!
--   • No two degree-`8` vertices are adjacent (`deg = 8` vertices form an INDEPENDENT SET)!

namespace Erdos628TwoRegularGirth5IsC8

open Finset SimpleGraph
open scoped Classical

/-- In a `2`-regular graph, if `a` and `b` are two distinct neighbors of `v`, then EVERY neighbor
of `v` is either `a` or `b`! -/
private lemma nbr_eq_of_two_nbrs {n : ℕ} {H : SimpleGraph (Fin n)}
    (hreg : ∀ v : Fin n, (Finset.univ.filter (H.Adj v)).card = 2)
    {v a b x : Fin n} (hab : a ≠ b) (hva : H.Adj v a) (hvb : H.Adj v b) (hvx : H.Adj v x) :
    x = a ∨ x = b := by
  let Nv := Finset.univ.filter (H.Adj v)
  have hsub : ({a, b} : Finset (Fin n)) ⊆ Nv := by
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hva⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvb⟩
  have heq : ({a, b} : Finset (Fin n)) = Nv :=
    Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hab, hreg v])
  have hx : x ∈ ({a, b} : Finset (Fin n)) := by
    rw [heq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvx⟩
  simpa using hx

/-- In a `2`-regular graph, given a neighbor `prev` of `v`, there exists another neighbor `w ≠ prev`. -/
private lemma exists_other_nbr {n : ℕ} {H : SimpleGraph (Fin n)}
    (hreg : ∀ v : Fin n, (Finset.univ.filter (H.Adj v)).card = 2)
    {v prev : Fin n} (hvp : H.Adj v prev) :
    ∃ w : Fin n, w ≠ prev ∧ H.Adj v w := by
  let Nv := Finset.univ.filter (H.Adj v)
  have hp : prev ∈ Nv := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvp⟩
  have hpos : 0 < (Nv.erase prev).card := by
    rw [Finset.card_erase_of_mem hp, hreg v]; omega
  obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
  exact ⟨w, (Finset.mem_erase.mp hw).1, (Finset.mem_filter.mp (Finset.mem_erase.mp hw).2).2⟩

/-- **Main Theorem (`two_regular_girth5_on_8_is_C8`)**:
Every `2`-regular graph `H : SimpleGraph (Fin 8)` with no `C_3` and no `C_4` is isomorphic to `C_8`! -/
theorem two_regular_girth5_on_8_is_C8 (H : SimpleGraph (Fin 8))
    (hreg : ∀ v : Fin 8, (Finset.univ.filter (H.Adj v)).card = 2)
    (hnoC3 : ∀ a b c : Fin 8, H.Adj a b → H.Adj b c → ¬ H.Adj c a)
    (hnoC4 : ∀ a b c d : Fin 8, a ≠ c → b ≠ d → H.Adj a b → H.Adj b c → H.Adj c d → ¬ H.Adj d a) :
    ∃ e : Fin 8 ≃ Fin 8, ∀ i j : Fin 8, H.Adj (e i) (e j) ↔ j = i + 1 ∨ i = j + 1 := by
  -- Step 1: Build the 8-cycle walk `v0, v1, v2, v3, v4, v5, v6, v7`.
  let v0 : Fin 8 := 0
  obtain ⟨v1, hv1_mem⟩ := Finset.card_pos.mp (by rw [hreg v0]; omega : 0 < (Finset.univ.filter (H.Adj v0)).card)
  have h01 : H.Adj v0 v1 := (Finset.mem_filter.mp hv1_mem).2
  obtain ⟨v2, h20, h12⟩ := exists_other_nbr hreg h01.symm
  obtain ⟨v3, h31, h23⟩ := exists_other_nbr hreg h12.symm
  obtain ⟨v4, h42, h34⟩ := exists_other_nbr hreg h23.symm
  obtain ⟨v5, h53, h45⟩ := exists_other_nbr hreg h34.symm
  -- Pairwise distinctness of `v0, v1, v2, v3, v4`:
  have h01_ne : v0 ≠ v1 := h01.ne
  have h12_ne : v1 ≠ v2 := h12.ne
  have h23_ne : v2 ≠ v3 := h23.ne
  have h34_ne : v3 ≠ v4 := h34.ne
  have h45_ne : v4 ≠ v5 := h45.ne
  have h30 : v3 ≠ v0 := fun h => hnoC3 v0 v1 v2 h01 h12 (by rw [← h]; exact h23)
  have h41 : v4 ≠ v1 := fun h => hnoC3 v1 v2 v3 h12 h23 (by rw [← h]; exact h34)
  have h40 : v4 ≠ v0 := fun h => hnoC4 v0 v1 v2 v3 h20.symm h31.symm h01 h12 h23 (by rw [← h]; exact h34)
  have h52 : v5 ≠ v2 := fun h => hnoC3 v2 v3 v4 h23 h34 (by rw [← h]; exact h45)
  have h51 : v5 ≠ v1 := fun h => hnoC4 v1 v2 v3 v4 h31.symm h42.symm h12 h23 h34 (by rw [← h]; exact h45)
  -- Show `v5 ≠ v0` (otherwise `{v0, v1, v2, v3, v4}` is a `C_5` and the 3 remaining vertices form a `C_3`!):
  have h50 : v5 ≠ v0 := by
    intro h50_eq
    have h40_adj : H.Adj v4 v0 := h50_eq ▸ h45
    let S5 : Finset (Fin 8) := {v0, v1, v2, v3, v4}
    have hS5_card : S5.card = 5 := by
      rw [Finset.card_insert_of_notMem (by simp [h01_ne, h20.symm, h30.symm, h40.symm]),
          Finset.card_insert_of_notMem (by simp [h12_ne, h31.symm, h41.symm]),
          Finset.card_insert_of_notMem (by simp [h23_ne, h42.symm]),
          Finset.card_pair h34_ne]
    let R : Finset (Fin 8) := Finset.univ \ S5
    have hR_card : R.card = 3 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hS5_card]
    -- No vertex in `R` can be adjacent to any vertex in `S5` (every vertex in `S5` already has 2 neighbors in `S5`!).
    have hR_closed : ∀ y ∈ R, ∀ x : Fin 8, H.Adj y x → x ∈ R := by
      intro y hy x hyx
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
      intro hxS5
      have hy_notS5 : y ∉ S5 := (Finset.mem_sdiff.mp hy).2
      simp only [S5, Finset.mem_insert, Finset.mem_singleton] at hxS5
      rcases hxS5 with rfl | rfl | rfl | rfl | rfl
      · rcases nbr_eq_of_two_nbrs hreg h41.symm h01 h40_adj.symm hyx.symm with rfl | rfl <;>
          exact hy_notS5 (by simp [S5])
      · rcases nbr_eq_of_two_nbrs hreg h20.symm h01.symm h12 hyx.symm with rfl | rfl <;>
          exact hy_notS5 (by simp [S5])
      · rcases nbr_eq_of_two_nbrs hreg h31.symm h12.symm h23 hyx.symm with rfl | rfl <;>
          exact hy_notS5 (by simp [S5])
      · rcases nbr_eq_of_two_nbrs hreg h42.symm h23.symm h34 hyx.symm with rfl | rfl <;>
          exact hy_notS5 (by simp [S5])
      · rcases nbr_eq_of_two_nbrs hreg h30 h34.symm h40_adj hyx.symm with rfl | rfl <;>
          exact hy_notS5 (by simp [S5])
    -- Pick `a ∈ R`; its 2 neighbors `b, c` lie in `R`, and `b`'s other neighbor must be `c`, forming a `C_3`!
    obtain ⟨a, haR⟩ := Finset.card_pos.mp (by omega : 0 < R.card)
    obtain ⟨b, hb_mem⟩ := Finset.card_pos.mp (by rw [hreg a]; omega : 0 < (Finset.univ.filter (H.Adj a)).card)
    have hab : H.Adj a b := (Finset.mem_filter.mp hb_mem).2
    obtain ⟨c, hcb, hac⟩ := exists_other_nbr hreg hab
    have hbR : b ∈ R := hR_closed a haR b hab
    have hcR : c ∈ R := hR_closed a haR c hac
    obtain ⟨d, hda, hbd⟩ := exists_other_nbr hreg hab.symm
    have hdR : d ∈ R := hR_closed b hbR d hbd
    have hR_eq : ({a, b, c} : Finset (Fin 8)) = R :=
      Finset.eq_of_subset_of_card_le
        (by intro z hz; simp at hz; rcases hz with rfl | rfl | rfl <;> assumption)
        (by rw [Finset.card_insert_of_notMem (by simp [hab.ne, hac.ne]), Finset.card_pair hcb.symm, hR_card])
    have hd_abc : d ∈ ({a, b, c} : Finset (Fin 8)) := by rw [hR_eq]; exact hdR
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd_abc
    rcases hd_abc with hda' | hdb' | hdc'
    · exact hda hda'
    · exact hbd.ne hdb'.symm
    · exact hnoC3 a b c hab (hdc' ▸ hbd) hac.symm
  -- Step 2: Continue to `v6` and `v7`!
  obtain ⟨v6, h64, h56⟩ := exists_other_nbr hreg h45.symm
  have h56_ne : v5 ≠ v6 := h56.ne
  have h63 : v6 ≠ v3 := fun h => hnoC3 v3 v4 v5 h34 h45 (by rw [← h]; exact h56)
  have h62 : v6 ≠ v2 := fun h => hnoC4 v2 v3 v4 v5 h42.symm h53.symm h23 h34 h45 (by rw [← h]; exact h56)
  have h61 : v6 ≠ v1 := by
    intro h61_eq
    have h15 : H.Adj v1 v5 := h61_eq ▸ h56.symm
    rcases nbr_eq_of_two_nbrs hreg h20.symm h01.symm h12 h15 with h | h
    · exact h50 h
    · exact h52 h
  have h60 : v6 ≠ v0 := by
    intro h60_eq
    have h50_adj : H.Adj v5 v0 := h60_eq ▸ h56
    let S6 : Finset (Fin 8) := {v0, v1, v2, v3, v4, v5}
    have hS6_card : S6.card = 6 := by
      rw [Finset.card_insert_of_notMem (by simp [h01_ne, h20.symm, h30.symm, h40.symm, h50.symm]),
          Finset.card_insert_of_notMem (by simp [h12_ne, h31.symm, h41.symm, h51.symm]),
          Finset.card_insert_of_notMem (by simp [h23_ne, h42.symm, h52.symm]),
          Finset.card_insert_of_notMem (by simp [h34_ne, h53.symm]),
          Finset.card_pair h45_ne]
    let R : Finset (Fin 8) := Finset.univ \ S6
    have hR_card : R.card = 2 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hS6_card]
    obtain ⟨y, hyR⟩ := Finset.card_pos.mp (by omega : 0 < R.card)
    have hy_notS6 : y ∉ S6 := (Finset.mem_sdiff.mp hyR).2
    have hsub : Finset.univ.filter (H.Adj y) ⊆ R.erase y := by
      intro x hx
      have hyx : H.Adj y x := (Finset.mem_filter.mp hx).2
      refine Finset.mem_erase.mpr ⟨hyx.ne.symm, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      intro hxS6
      simp only [S6, Finset.mem_insert, Finset.mem_singleton] at hxS6
      rcases hxS6 with rfl | rfl | rfl | rfl | rfl | rfl
      · rcases nbr_eq_of_two_nbrs hreg h51.symm h01 h50_adj.symm hyx.symm with rfl | rfl <;>
          exact hy_notS6 (by simp [S6])
      · rcases nbr_eq_of_two_nbrs hreg h20.symm h01.symm h12 hyx.symm with rfl | rfl <;>
          exact hy_notS6 (by simp [S6])
      · rcases nbr_eq_of_two_nbrs hreg h31.symm h12.symm h23 hyx.symm with rfl | rfl <;>
          exact hy_notS6 (by simp [S6])
      · rcases nbr_eq_of_two_nbrs hreg h42.symm h23.symm h34 hyx.symm with rfl | rfl <;>
          exact hy_notS6 (by simp [S6])
      · rcases nbr_eq_of_two_nbrs hreg h53.symm h34.symm h45 hyx.symm with rfl | rfl <;>
          exact hy_notS6 (by simp [S6])
      · rcases nbr_eq_of_two_nbrs hreg h40 h45.symm h50_adj hyx.symm with rfl | rfl <;>
          exact hy_notS6 (by simp [S6])
    have hle := Finset.card_le_card hsub
    rw [hreg y, Finset.card_erase_of_mem hyR, hR_card] at hle
    omega
  obtain ⟨v7, h75, h67⟩ := exists_other_nbr hreg h56.symm
  have h67_ne : v6 ≠ v7 := h67.ne
  have h74 : v7 ≠ v4 := fun h => hnoC3 v4 v5 v6 h45 h56 (by rw [← h]; exact h67)
  have h73 : v7 ≠ v3 := by
    intro h73_eq
    have h36 : H.Adj v3 v6 := h73_eq ▸ h67.symm
    rcases nbr_eq_of_two_nbrs hreg h42.symm h23.symm h34 h36 with h | h
    · exact h62 h
    · exact h64 h
  have h72 : v7 ≠ v2 := by
    intro h72_eq
    have h26 : H.Adj v2 v6 := h72_eq ▸ h67.symm
    rcases nbr_eq_of_two_nbrs hreg h31.symm h12.symm h23 h26 with h | h
    · exact h61 h
    · exact h63 h
  have h71 : v7 ≠ v1 := by
    intro h71_eq
    have h16 : H.Adj v1 v6 := h71_eq ▸ h67.symm
    rcases nbr_eq_of_two_nbrs hreg h20.symm h01.symm h12 h16 with h | h
    · exact h60 h
    · exact h62 h
  have h70 : v7 ≠ v0 := by
    intro h70_eq
    have h60_adj : H.Adj v6 v0 := h70_eq ▸ h67
    let S7 : Finset (Fin 8) := {v0, v1, v2, v3, v4, v5, v6}
    have hS7_card : S7.card = 7 := by
      rw [Finset.card_insert_of_notMem (by simp [h01_ne, h20.symm, h30.symm, h40.symm, h50.symm, h60.symm]),
          Finset.card_insert_of_notMem (by simp [h12_ne, h31.symm, h41.symm, h51.symm, h61.symm]),
          Finset.card_insert_of_notMem (by simp [h23_ne, h42.symm, h52.symm, h62.symm]),
          Finset.card_insert_of_notMem (by simp [h34_ne, h53.symm, h63.symm]),
          Finset.card_insert_of_notMem (by simp [h45_ne, h64.symm]),
          Finset.card_pair h56_ne]
    let R : Finset (Fin 8) := Finset.univ \ S7
    have hR_card : R.card = 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hS7_card]
    obtain ⟨y, hyR⟩ := Finset.card_pos.mp (by omega : 0 < R.card)
    have hy_notS7 : y ∉ S7 := (Finset.mem_sdiff.mp hyR).2
    have hsub : Finset.univ.filter (H.Adj y) ⊆ R.erase y := by
      intro x hx
      have hyx : H.Adj y x := (Finset.mem_filter.mp hx).2
      refine Finset.mem_erase.mpr ⟨hyx.ne.symm, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      intro hxS7
      simp only [S7, Finset.mem_insert, Finset.mem_singleton] at hxS7
      rcases hxS7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rcases nbr_eq_of_two_nbrs hreg h61.symm h01 h60_adj.symm hyx.symm with rfl | rfl <;>
          exact hy_notS7 (by simp [S7])
      · rcases nbr_eq_of_two_nbrs hreg h20.symm h01.symm h12 hyx.symm with rfl | rfl <;>
          exact hy_notS7 (by simp [S7])
      · rcases nbr_eq_of_two_nbrs hreg h31.symm h12.symm h23 hyx.symm with rfl | rfl <;>
          exact hy_notS7 (by simp [S7])
      · rcases nbr_eq_of_two_nbrs hreg h42.symm h23.symm h34 hyx.symm with rfl | rfl <;>
          exact hy_notS7 (by simp [S7])
      · rcases nbr_eq_of_two_nbrs hreg h53.symm h34.symm h45 hyx.symm with rfl | rfl <;>
          exact hy_notS7 (by simp [S7])
      · rcases nbr_eq_of_two_nbrs hreg h64.symm h45.symm h56 hyx.symm with rfl | rfl <;>
          exact hy_notS7 (by simp [S7])
      · rcases nbr_eq_of_two_nbrs hreg h50 h56.symm h60_adj hyx.symm with rfl | rfl <;>
          exact hy_notS7 (by simp [S7])
    have hle := Finset.card_le_card hsub
    rw [hreg y, Finset.card_erase_of_mem hyR, hR_card] at hle
    omega
  -- Step 3: Close the cycle: `v7`'s other neighbor MUST be `v0`!
  obtain ⟨v8, h86, h78⟩ := exists_other_nbr hreg h67.symm
  let f : Fin 8 → Fin 8 := ![v0, v1, v2, v3, v4, v5, v6, v7]
  have hf_inj : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [f] at hij ⊢ <;>
      first
      | exact absurd hij h01_ne | exact absurd hij.symm h01_ne
      | exact absurd hij h20.symm | exact absurd hij.symm h20.symm
      | exact absurd hij h30.symm | exact absurd hij.symm h30.symm
      | exact absurd hij h40.symm | exact absurd hij.symm h40.symm
      | exact absurd hij h50.symm | exact absurd hij.symm h50.symm
      | exact absurd hij h60.symm | exact absurd hij.symm h60.symm
      | exact absurd hij h70.symm | exact absurd hij.symm h70.symm
      | exact absurd hij h12_ne | exact absurd hij.symm h12_ne
      | exact absurd hij h31.symm | exact absurd hij.symm h31.symm
      | exact absurd hij h41.symm | exact absurd hij.symm h41.symm
      | exact absurd hij h51.symm | exact absurd hij.symm h51.symm
      | exact absurd hij h61.symm | exact absurd hij.symm h61.symm
      | exact absurd hij h71.symm | exact absurd hij.symm h71.symm
      | exact absurd hij h23_ne | exact absurd hij.symm h23_ne
      | exact absurd hij h42.symm | exact absurd hij.symm h42.symm
      | exact absurd hij h52.symm | exact absurd hij.symm h52.symm
      | exact absurd hij h62.symm | exact absurd hij.symm h62.symm
      | exact absurd hij h72.symm | exact absurd hij.symm h72.symm
      | exact absurd hij h34_ne | exact absurd hij.symm h34_ne
      | exact absurd hij h53.symm | exact absurd hij.symm h53.symm
      | exact absurd hij h63.symm | exact absurd hij.symm h63.symm
      | exact absurd hij h73.symm | exact absurd hij.symm h73.symm
      | exact absurd hij h45_ne | exact absurd hij.symm h45_ne
      | exact absurd hij h64.symm | exact absurd hij.symm h64.symm
      | exact absurd hij h74.symm | exact absurd hij.symm h74.symm
      | exact absurd hij h56_ne | exact absurd hij.symm h56_ne
      | exact absurd hij h75.symm | exact absurd hij.symm h75.symm
      | exact absurd hij h67_ne | exact absurd hij.symm h67_ne
  have hf_bij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩
  let e : Fin 8 ≃ Fin 8 := Equiv.ofBijective f hf_bij
  have h70_adj : H.Adj v7 v0 := by
    obtain ⟨idx, hidx⟩ := hf_bij.2 v8
    fin_cases idx
    · simp [f] at hidx; rw [← hidx] at h78; exact h78
    · simp [f] at hidx; rw [← hidx] at h78
      rcases nbr_eq_of_two_nbrs hreg h20.symm h01.symm h12 h78.symm with h | h
      · exact absurd h h70
      · exact absurd h h72
    · simp [f] at hidx; rw [← hidx] at h78
      rcases nbr_eq_of_two_nbrs hreg h31.symm h12.symm h23 h78.symm with h | h
      · exact absurd h h71
      · exact absurd h h73
    · simp [f] at hidx; rw [← hidx] at h78
      rcases nbr_eq_of_two_nbrs hreg h42.symm h23.symm h34 h78.symm with h | h
      · exact absurd h h72
      · exact absurd h h74
    · simp [f] at hidx; rw [← hidx] at h78
      rcases nbr_eq_of_two_nbrs hreg h53.symm h34.symm h45 h78.symm with h | h
      · exact absurd h h73
      · exact absurd h h75
    · simp [f] at hidx; rw [← hidx] at h78
      rcases nbr_eq_of_two_nbrs hreg h64.symm h45.symm h56 h78.symm with h | h
      · exact absurd h h74
      · exact absurd h h67_ne.symm
    · simp [f] at hidx; exact absurd hidx.symm h86
    · simp [f] at hidx; exact absurd hidx.symm h78.ne.symm
  -- Step 4: Verify `H.Adj (e i) (e j) ↔ j = i + 1 ∨ i = j + 1`!
  have hstep : ∀ i : Fin 8, H.Adj (e i) (e (i + 1)) := by
    intro i; fin_cases i
    · exact h01
    · exact h12
    · exact h23
    · exact h34
    · exact h45
    · exact h56
    · exact h67
    · exact h70_adj
  refine ⟨e, fun i j => ⟨fun hadj => ?_, fun h => ?_⟩⟩
  · have h1 : H.Adj (e i) (e (i + 1)) := hstep i
    have h2 : H.Adj (e i) (e (i - 1)) := by
      have := (hstep (i - 1)).symm
      simpa using this
    have hne : e (i + 1) ≠ e (i - 1) := fun h => by
      have hi : i + 1 = i - 1 := e.injective h
      revert hi; fin_cases i <;> decide
    rcases nbr_eq_of_two_nbrs hreg hne h1 h2 hadj with heq | heq
    · left; exact e.injective heq
    · right; have hj : j = i - 1 := e.injective heq; rw [hj, sub_add_cancel]
  · rcases h with rfl | rfl
    · exact hstep i
    · exact (hstep j).symm

end Erdos628TwoRegularGirth5IsC8
