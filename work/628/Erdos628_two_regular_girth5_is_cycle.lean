import Mathlib

/-!
# Erdős Problem #628 — General `2`-Regular Girth-`≥ 5` Cycle Classification (`5 ≤ m ≤ 9`)

For EVERY `m` with `5 ≤ m ≤ 9`, EVERY `2`-regular graph `H` on `Fin m` with no `C_3`
and no `C_4` (girth `≥ 5`) is isomorphic to the `m`-cycle `C_m`:
there exists a bijection `π : Fin m ≃ Fin m` such that:
  `∀ i j : Fin m, H.Adj (π i) (π j) ↔ j = i + 1 ∨ i = j + 1`.

**Application to Erdős #628:**
- At `m = 8`: gives `G[N(u)] ≅ K_8 - C_8` uniquely at `k = 7, deg(u) = 8`.
- At `m = 9` (combined with `|A| ≤ k - 7 = 1` from `Erdos628_dc_master_color_class_sandwich.lean`
  and `m = 8`): classifies `G[N(u)]` at `k = 8, deg(u) = 9` into ONLY TWO graphs for ALL `n ∈ ℕ`:
  **`K_9 - C_9`** or **`K_1 + (K_8 - C_8)`**!

Pure-math, standard Lean 4 axioms only.
-/

open SimpleGraph Finset
open scoped Classical

namespace Erdos628TwoRegularGirth5Cycle

/-- **Main Theorem (`two_regular_girth5_is_cycle`)**:
For EVERY `m` with `5 ≤ m ≤ 9`, every `2`-regular graph `H` on `Fin m` with no triangles
(`C_3`) and no `4`-cycles (`C_4`) is isomorphic to `C_m`! -/
theorem two_regular_girth5_is_cycle {m : ℕ} [NeZero m] (hm5 : 5 ≤ m) (hm9 : m ≤ 9)
    (H : SimpleGraph (Fin m))
    (hreg : ∀ v : Fin m, (Finset.univ.filter (fun w : Fin m => H.Adj v w)).card = 2)
    (hnoC3 : ∀ a b c : Fin m, H.Adj a b → H.Adj b c → ¬ H.Adj a c)
    (hnoC4 : ∀ a b c d : Fin m, a ≠ c → b ≠ d → H.Adj a b → H.Adj b c → H.Adj c d → ¬ H.Adj d a) :
    ∃ π : Fin m ≃ Fin m, ∀ i j : Fin m,
      H.Adj (π i) (π j) ↔ j = i + 1 ∨ i = j + 1 := by
  -- Helper: given a vertex `v` and one neighbor `prev`, there is a UNIQUE other neighbor `next ≠ prev`!
  have hother : ∀ (v prev : Fin m), H.Adj v prev →
      ∃ next : Fin m, H.Adj v next ∧ next ≠ prev ∧
        ∀ w : Fin m, H.Adj v w → w = prev ∨ w = next := by
    intro v prev hvp
    let Nv := Finset.univ.filter (fun w : Fin m => H.Adj v w)
    have hp_mem : prev ∈ Nv := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvp⟩
    have herase1 : (Nv.erase prev).card = 1 := by rw [Finset.card_erase_of_mem hp_mem, hreg v]
    obtain ⟨next, hnext_eq⟩ := Finset.card_eq_one.mp herase1
    have hnext_mem : next ∈ Nv.erase prev := hnext_eq ▸ Finset.mem_singleton_self next
    refine ⟨next, (Finset.mem_filter.mp (Finset.mem_erase.mp hnext_mem).2).2,
      (Finset.mem_erase.mp hnext_mem).1, fun w hvw => ?_⟩
    by_cases hwp : w = prev
    · exact Or.inl hwp
    · right
      have hw_mem : w ∈ Nv.erase prev := Finset.mem_erase.mpr ⟨hwp, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvw⟩⟩
      rw [hnext_eq, Finset.mem_singleton] at hw_mem
      exact hw_mem
  -- Start walking from v0 = 0 and one of its neighbors v1!
  let v0 : Fin m := ⟨0, by omega⟩
  obtain ⟨v1, hv01_mem⟩ := Finset.card_pos.mp (by rw [hreg v0]; omega : 0 < (Finset.univ.filter (fun w : Fin m => H.Adj v0 w)).card)
  have hv01 : H.Adj v0 v1 := (Finset.mem_filter.mp hv01_mem).2
  -- Define a deterministic walk `step : ℕ → Fin m × Fin m` tracking `(prev, curr)` with `H.Adj prev curr`:
  let nextOf : (p : Fin m × Fin m) → H.Adj p.1 p.2 → Fin m := fun p hp =>
    Classical.choose (hother p.2 p.1 hp.symm)
  have hnextOf_spec : ∀ (p : Fin m × Fin m) (hp : H.Adj p.1 p.2),
      H.Adj p.2 (nextOf p hp) ∧ nextOf p hp ≠ p.1 ∧
      ∀ w : Fin m, H.Adj p.2 w → w = p.1 ∨ w = nextOf p hp := fun p hp =>
    Classical.choose_spec (hother p.2 p.1 hp.symm)
  -- Define `walk : ℕ → {p : Fin m × Fin m // H.Adj p.1 p.2}`
  let walk : ℕ → {p : Fin m × Fin m // H.Adj p.1 p.2} :=
    Nat.rec ⟨(v0, v1), hv01⟩ (fun _ cur => ⟨(cur.1.2, nextOf cur.1 cur.2), (hnextOf_spec cur.1 cur.2).1⟩)
  let seq : ℕ → Fin m := fun k => (walk k).1.1
  have hseq0 : seq 0 = v0 := rfl
  have hseq1 : seq 1 = v1 := rfl
  have hseq_adj : ∀ k : ℕ, H.Adj (seq k) (seq (k + 1)) := fun k => (walk k).2
  have hseq_next : ∀ k : ℕ, seq (k + 2) = nextOf (walk k).1 (walk k).2 := fun _ => rfl
  have hseq_ne2 : ∀ k : ℕ, seq (k + 2) ≠ seq k := fun k => (hnextOf_spec (walk k).1 (walk k).2).2.1
  have hseq_nbrs : ∀ k : ℕ, ∀ w : Fin m, H.Adj (seq (k + 1)) w → w = seq k ∨ w = seq (k + 2) :=
    fun k => (hnextOf_spec (walk k).1 (walk k).2).2.2
  -- First, `seq` must repeat within `0..m` by Pigeonhole!
  have hrep : ∃ j : ℕ, 0 < j ∧ j ≤ m ∧ ∃ i : ℕ, i < j ∧ seq i = seq j := by
    by_contra hno; push Not at hno
    let f : Fin (m + 1) → Fin m := fun k => seq k.val
    have hinj : Function.Injective f := by
      intro a b hab; by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
      · exact hno b.val (by omega) (by have := b.isLt; omega) a.val h hab
      · exact hno a.val (by omega) (by have := a.isLt; omega) b.val h hab.symm
    have hle := Fintype.card_le_of_injective f hinj
    simp at hle
  -- Choose the smallest `j > 0` such that `∃ i < j, seq i = seq j`!
  have hex_j : ∃ j : ℕ, 0 < j ∧ ∃ i : ℕ, i < j ∧ seq i = seq j := by
    obtain ⟨j, hj0, _, i, hij, heq⟩ := hrep; exact ⟨j, hj0, i, hij, heq⟩
  let j := @Nat.find _ (Classical.decPred _) hex_j
  have hj_spec : 0 < j ∧ ∃ i : ℕ, i < j ∧ seq i = seq j := @Nat.find_spec _ (Classical.decPred _) hex_j
  obtain ⟨hj0, i, hij, hseq_ij⟩ := hj_spec
  have hj_le_m : j ≤ m := by
    obtain ⟨j', hj'0, hj'm, i', hi'j', heq'⟩ := hrep
    have hle : j ≤ j' := @Nat.find_min' _ (Classical.decPred _) hex_j j' ⟨hj'0, i', hi'j', heq'⟩
    omega
  have hj_min : ∀ a b : ℕ, a < b → b < j → seq a ≠ seq b := by
    intro a b hab hbj heq
    exact @Nat.find_min _ (Classical.decPred _) hex_j b hbj ⟨by omega, a, hab, heq⟩
  -- Show `i = 0`! (If `i ≥ 1`, then `seq i = seq j` has 3 distinct neighbors or repeats earlier!)
  have hi0 : i = 0 := by
    by_contra hi_pos
    -- `seq i = seq j` (`1 ≤ i < j`). Its neighbors include `seq (i - 1)`, `seq (i + 1)`, and `seq (j - 1)`.
    -- By `hseq_nbrs (i - 1)`, `seq (j - 1)` must equal `seq (i - 1)` or `seq (i + 1)`!
    have hadj_ji : H.Adj (seq i) (seq (j - 1)) := by
      rw [hseq_ij]
      have h1 : j - 1 + 1 = j := by omega
      exact (h1 ▸ hseq_adj (j - 1)).symm
    have h1 : i - 1 + 1 = i := by omega
    have h2 : i - 1 + 2 = i + 1 := by omega
    have hnbr := hseq_nbrs (i - 1) (seq (j - 1)) (h1.symm ▸ hadj_ji)
    rw [h2] at hnbr
    rcases hnbr with hprev | hnext
    · -- `seq (j - 1) = seq (i - 1)`, contradicting minimality of `j` (since `i - 1 < j - 1 < j`)!
      exact hj_min (i - 1) (j - 1) (by omega) (by omega) hprev.symm
    · -- `seq (j - 1) = seq (i + 1)`: either `j - 1 = i + 1` (contradicts `hseq_ne2`) or `i + 1 < j - 1 < j` (contradicts `hj_min`)!
      by_cases heq_idx : i + 1 = j - 1
      · have : j = i + 2 := by omega
        rw [this] at hseq_ij; exact hseq_ne2 i hseq_ij.symm
      · by_cases hlt : i + 1 < j - 1
        · exact hj_min (i + 1) (j - 1) hlt (by omega) hnext.symm
        · -- `j - 1 = i`, impossible since `H.Adj (seq (j - 1)) (seq j)` and `seq i = seq j`!
          have : j = i + 1 := by omega
          rw [this] at hseq_ij; exact (hseq_adj i).ne hseq_ij
  subst hi0
  -- So `seq 0, seq 1, ..., seq (j - 1)` is a simple cycle of length `j` (`j ≤ m`)!
  -- Show `5 ≤ j` (using no loops, no 2-cycles, no C_3, no C_4)!
  have hj5 : 5 ≤ j := by
    by_contra hlt
    have hcases : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
    rcases hcases with h1 | h2 | h3 | h4
    · rw [h1] at hseq_ij; exact (hseq_adj 0).ne hseq_ij
    · rw [h2] at hseq_ij; exact hseq_ne2 0 hseq_ij.symm
    · rw [h3] at hseq_ij; exact hnoC3 (seq 0) (seq 1) (seq 2) (hseq_adj 0) (hseq_adj 1) (hseq_ij.symm ▸ (hseq_adj 2).symm)
    · rw [h4] at hseq_ij
      exact hnoC4 (seq 0) (seq 1) (seq 2) (seq 3) (hj_min 0 2 (by omega) (by omega))
        (hj_min 1 3 (by omega) (by omega)) (hseq_adj 0) (hseq_adj 1) (hseq_adj 2) (hseq_ij ▸ hseq_adj 3)
  -- Show `j = m`! (If `j < m`, the remaining `m - j ≤ 4` vertices form a 2-regular girth ≥ 5 graph, impossible!)
  have hjm : j = m := by
    by_contra hne
    have hj_lt : j < m := by omega
    -- Let `C = {seq 0, ..., seq (j - 1)}` (`|C| = j`). Every vertex in `C` ALREADY has 2 neighbors in `C`!
    let C : Finset (Fin m) := (Finset.range j).image seq
    have hC_card : C.card = j := by
      have hinj : Set.InjOn seq (Finset.range j : Set ℕ) := by
        intro a ha b hb hab; by_contra hne_ab
        have ha' : a < j := Finset.mem_range.mp ha
        have hb' : b < j := Finset.mem_range.mp hb
        rcases lt_or_gt_of_ne hne_ab with h | h
        · exact hj_min a b h hb' hab
        · exact hj_min b a h ha' hab.symm
      rw [Finset.card_image_of_injOn hinj, Finset.card_range]
    -- Every vertex of `Cᶜ` has NO neighbor in `C` (since every `v ∈ C` already has 2 distinct neighbors in `C`)!
    have hC_closed : ∀ v ∈ C, ∀ w : Fin m, H.Adj v w → w ∈ C := by
      intro v hv w hvw
      rcases Finset.mem_image.mp hv with ⟨t, ht, rfl⟩
      have ht_lt : t < j := Finset.mem_range.mp ht
      by_cases ht0 : t = 0
      · subst ht0
        -- Neighbors of `seq 0` are `seq 1` and `seq (j - 1)` (both in `C`!)
        have h1 : seq 1 ∈ C := Finset.mem_image.mpr ⟨1, Finset.mem_range.mpr (by omega), rfl⟩
        have h2 : seq (j - 1) ∈ C := Finset.mem_image.mpr ⟨j - 1, Finset.mem_range.mpr (by omega), rfl⟩
        have hne12 : seq 1 ≠ seq (j - 1) := hj_min 1 (j - 1) (by omega) (by omega)
        have hadj1 : H.Adj (seq 0) (seq 1) := hseq_adj 0
        have hadj2 : H.Adj (seq 0) (seq (j - 1)) := by
          rw [hseq_ij]; have hjeq : j - 1 + 1 = j := by omega
          have := (hseq_adj (j - 1)).symm; rwa [hjeq] at this
        obtain ⟨next, _, _, hall⟩ := hother (seq 0) (seq 1) hadj1
        have hnext_eq : next = seq (j - 1) := (hall (seq (j - 1)) hadj2).resolve_left hne12.symm |>.symm
        rcases hall w hvw with rfl | rfl
        · exact h1
        · rw [hnext_eq]; exact h2
      · have ht1 : t - 1 + 1 = t := by omega
        have ht2 : t - 1 + 2 = t + 1 := by omega
        have hnbr := hseq_nbrs (t - 1) w (ht1.symm ▸ hvw)
        rw [ht2] at hnbr
        rcases hnbr with rfl | rfl
        · exact Finset.mem_image.mpr ⟨t - 1, Finset.mem_range.mpr (by omega), rfl⟩
        · by_cases htj : t + 1 = j
          · rw [htj, ← hseq_ij]; exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩
          · exact Finset.mem_image.mpr ⟨t + 1, Finset.mem_range.mpr (by omega), rfl⟩
    -- Pick a vertex `x ∈ Cᶜ` (`|Cᶜ| = m - j ≤ 4`). Since `x` has 2 neighbors `y, z ∈ Cᶜ`, and `y` has
    -- a second neighbor `w ∈ Cᶜ \ {x, y}`, `w ≠ z` (no C_3), so `{x, y, z, w} ⊆ Cᶜ` (`|Cᶜ| = 4`),
    -- and `z`'s second neighbor in `Cᶜ` must be `w`, forming a `C_4 = x - y - w - z - x`!!
    have hCc_card : Cᶜ.card = m - j := by rw [Finset.card_compl, Fintype.card_fin, hC_card]
    obtain ⟨x, hxCc⟩ := Finset.card_pos.mp (by omega : 0 < Cᶜ.card)
    have hNx_sub : Finset.univ.filter (fun w : Fin m => H.Adj x w) ⊆ Cᶜ := by
      intro w hw; rw [Finset.mem_compl]; intro hwC
      exact (Finset.mem_compl.mp hxCc) (hC_closed w hwC x (Finset.mem_filter.mp hw).2.symm)
    obtain ⟨y, hy_mem⟩ := Finset.card_pos.mp (by rw [hreg x]; omega : 0 < (Finset.univ.filter (fun w : Fin m => H.Adj x w)).card)
    have hxy : H.Adj x y := (Finset.mem_filter.mp hy_mem).2
    obtain ⟨z, hxz, hzy, _⟩ := hother x y hxy
    have hyCc : y ∈ Cᶜ := hNx_sub hy_mem
    have hzCc : z ∈ Cᶜ := hNx_sub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxz⟩)
    obtain ⟨w, hyw, hwx, _⟩ := hother y x hxy.symm
    have hwCc : w ∈ Cᶜ := by
      rw [Finset.mem_compl]; intro hwC; exact (Finset.mem_compl.mp hyCc) (hC_closed w hwC y hyw.symm)
    have hwz : w ≠ z := fun h => hnoC3 x y z hxy (h ▸ hyw) hxz
    -- `{x, y, z, w} ⊆ Cᶜ` are 4 distinct vertices, so `Cᶜ = {x, y, z, w}`!
    have h4sub : ({x, y, z, w} : Finset (Fin m)) ⊆ Cᶜ := by
      intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl <;> assumption
    have h4card : ({x, y, z, w} : Finset (Fin m)).card = 4 := by
      simp [hxy.ne, hxz.ne, hwx.symm, hzy.symm, hyw.ne, hwz.symm]
    have hCc_eq : Cᶜ = {x, y, z, w} := (Finset.eq_of_subset_of_card_le h4sub (by omega)).symm
    -- Now `z` has a second neighbor `u ≠ x` in `Cᶜ = {x, y, z, w}`; `u ≠ z` (loopless), `u ≠ y` (no C_3), so `u = w` ⇒ `C_4`!
    obtain ⟨u, hzu, hux, _⟩ := hother z x hxz.symm
    have huCc : u ∈ Cᶜ := by
      rw [Finset.mem_compl]; intro huC; exact (Finset.mem_compl.mp hzCc) (hC_closed u huC z hzu.symm)
    rw [hCc_eq] at huCc
    simp only [Finset.mem_insert, Finset.mem_singleton] at huCc
    rcases huCc with hu | hu | hu | hu
    · exact hux hu
    · exact hnoC3 x y z hxy (hu ▸ hzu.symm) hxz
    · exact hzu.ne hu.symm
    · exact hnoC4 x y w z hwx.symm hzy.symm hxy hyw (hu ▸ hzu.symm) hxz.symm
  -- Now `j = m`, so `k ↦ seq k.val` is a bijection `Fin m ≃ Fin m`!
  have hfn_inj : Function.Injective (fun k : Fin m => seq k.val) := by
    intro a b hab; by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
    · exact hj_min a.val b.val h (by have := b.isLt; omega) hab
    · exact hj_min b.val a.val h (by have := a.isLt; omega) hab.symm
  let π : Fin m ≃ Fin m := Equiv.ofBijective (fun k : Fin m => seq k.val)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hfn_inj, rfl⟩)
  refine ⟨π, fun a b => ?_⟩
  -- Helper: `H.Adj (π a) (π (a + 1))` for all `a : Fin m`!
  have h1val : (1 : Fin m).val = 1 := by change 1 % m = 1; exact Nat.mod_eq_of_lt (by omega)
  have hstep_adj : ∀ t : Fin m, H.Adj (π t) (π (t + 1)) := by
    intro t
    change H.Adj (seq t.val) (seq (t + 1).val)
    by_cases hlast : t.val + 1 = m
    · have hval : (t + 1).val = 0 := by rw [Fin.val_add, h1val, hlast, Nat.mod_self]
      rw [hval, hseq_ij, hjm]
      have hadj := hseq_adj t.val
      rwa [hlast] at hadj
    · have hval : (t + 1).val = t.val + 1 := by
        rw [Fin.val_add, h1val, Nat.mod_eq_of_lt (by have := t.isLt; omega)]
      rw [hval]; exact hseq_adj t.val
  constructor
  · intro hab
    have h1 : H.Adj (π a) (π (a + 1)) := hstep_adj a
    have h2 : H.Adj (π a) (π (a - 1)) := by
      have htmp := hstep_adj (a - 1)
      rw [sub_add_cancel] at htmp
      exact htmp.symm
    have hne12 : π (a + 1) ≠ π (a - 1) := by
      intro h; have heq := π.injective h
      have h0 : (1 : Fin m) + 1 = 0 := by
        have := congrArg (fun z => z - a + 1) heq
        simpa [add_sub_cancel_left, sub_add_cancel] using this
      have hv := congrArg Fin.val h0
      rw [Fin.val_add, h1val, Fin.val_zero, Nat.mod_eq_of_lt (by omega)] at hv; omega
    obtain ⟨next, _, _, hall⟩ := hother (π a) (π (a + 1)) h1
    have hnext_eq : next = π (a - 1) := (hall (π (a - 1)) h2).resolve_left hne12.symm |>.symm
    rcases hall (π b) hab with h | h
    · left; exact π.injective h
    · right; rw [hnext_eq] at h
      have hba : b = a - 1 := π.injective h
      rw [hba, sub_add_cancel]
  · rintro (rfl | rfl)
    · exact hstep_adj a
    · exact (hstep_adj b).symm

end Erdos628TwoRegularGirth5Cycle
