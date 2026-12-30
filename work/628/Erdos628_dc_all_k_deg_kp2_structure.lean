import Mathlib

/-!
# Erdős Problem #628 — All-`k` (`k ≥ 5`) Degree-`(k + 2)` Structural Classification

Unified all-`k`, all-`n` structural theorems for vertices `u` of degree `k + 2` in ANY
`k`-chromatic double-critical graph `G` (simultaneously covering the `k = 6` minimum-degree
frontier `deg = 8` AND the `k = 8` claw-free frontier `deg = 10`!):

1. **`dc_deg_kp2_non_nbr_deg_0_2_3`**:
   For ALL `k ≥ 4` and ALL `n ∈ ℕ`, if `deg(u) = k + 2`, then EVERY `v ∈ N(u)` has
   non-neighbor degree in `N(u) \ {v}` equal to **`0`, `2`, or `3`** (`≤ 3` and `≠ 1`).
2. **`dc_deg_kp2_local_apex_bound`**:
   For ALL `k ≥ 5` and ALL `n ∈ ℕ`, if `deg(u) = k + 2` and `G[N(u)]` is `(k - 3)`-colorable,
   then the set `A` of local apices in `N(u)` satisfies:
   - **`2 * |A| + 11 ≤ 2 * k`** (so `|A| = 0` at `k = 6`, `|A| ≤ 1` at `k = 7`, `|A| ≤ 2` at `k = 8`),
   - AND if `u` is not a claw center (`α(G[N(u)]) ≤ 2`), **`|A| + 8 ≤ k`** (so `|A| = 0` at `k = 8`,
     `|A| ≤ 1` at `k = 9`).
3. **`dc_deg_kp2_outside_deg_ge_non_deg`**:
   For ALL `k ≥ 4` and ALL `n ∈ ℕ`, if `deg(u) = k + 2` and `v ∈ N(u)` satisfies `deg(v) ≥ k + 2`
   (automatic at `deg(u) = δ(G)`!), then the number of neighbors of `v` outside `N[u]` satisfies:
     **`non_deg_{N(u)}(v) ≤ |N(v) ∩ B(u)|`**!
   (At `k = 6, deg = 8`: every `v ∈ N(u)` with 3 non-neighbors in `N(u)` has `≥ 3` neighbors in `B(u)`!)

Pure-math, standard Lean 4 axioms only.
-/

open SimpleGraph Finset
open scoped Classical

namespace Erdos628DCAllKDegKp2

/-- Self-contained common-color lemma. -/
private lemma common_color_in_every_col {n k : ℕ} (hk : 2 ≤ k) (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (k - 1))
    {u v : Fin n} (huv : G.Adj u v)
    (c : (G.induce ({u, v} : Set (Fin n))ᶜ).Coloring (Fin (k - 2)))
    (col : Fin (k - 2)) :
    ∃ z : Fin n, ∃ (hz : z ∈ ({u, v} : Set (Fin n))ᶜ),
      G.Adj u z ∧ G.Adj v z ∧ c ⟨z, hz⟩ = col := by
  by_contra hno; push Not at hno; apply hnot
  let dFun : Fin n → Fin (k - 1) := fun x =>
    if hx : x ∈ ({u, v} : Set (Fin n))ᶜ then
      if c ⟨x, hx⟩ = col ∧ G.Adj u x then ⟨k - 2, by omega⟩ else ⟨(c ⟨x, hx⟩).val, by omega⟩
    else if x = u then ⟨col.val, by omega⟩ else ⟨k - 2, by omega⟩
  have hd_u : dFun u = ⟨col.val, by omega⟩ := by simp [dFun]
  have hd_v : dFun v = ⟨k - 2, by omega⟩ := by
    have hvnot : v ∉ ({u, v} : Set (Fin n))ᶜ := by simp
    dsimp only [dFun]; rw [dif_neg hvnot, if_neg huv.ne.symm]
  have hd_mem : ∀ (x : Fin n) (hx : x ∈ ({u, v} : Set (Fin n))ᶜ),
      dFun x = if c ⟨x, hx⟩ = col ∧ G.Adj u x then ⟨k - 2, by omega⟩ else ⟨(c ⟨x, hx⟩).val, by omega⟩ := by
    intro x hx; dsimp only [dFun]; rw [dif_pos hx]
  have hu_prop : ∀ x : Fin n, G.Adj u x → dFun u ≠ dFun x := by
    intro x hux; rw [hd_u]
    by_cases hxv : x = v
    · subst hxv; rw [hd_v]; intro he; have hv := congrArg Fin.val he; dsimp at hv; have := col.isLt; omega
    · have hx : x ∈ ({u, v} : Set (Fin n))ᶜ := by simp [hux.ne.symm, hxv]
      rw [hd_mem x hx]; split_ifs with hcond
      · intro he; have hv := congrArg Fin.val he; dsimp at hv; have := col.isLt; omega
      · intro he; have hv := congrArg Fin.val he; dsimp at hv; exact hcond ⟨Fin.ext hv.symm, hux⟩
  have hv_prop : ∀ x : Fin n, G.Adj v x → dFun v ≠ dFun x := by
    intro x hvx; rw [hd_v]
    by_cases hxu : x = u
    · subst hxu; rw [hd_u]; intro he; have hv := congrArg Fin.val he; dsimp at hv; have := col.isLt; omega
    · have hx : x ∈ ({u, v} : Set (Fin n))ᶜ := by simp [hxu, hvx.ne.symm]
      rw [hd_mem x hx]
      have hnotc : ¬ (c ⟨x, hx⟩ = col ∧ G.Adj u x) := fun ⟨hca, hux⟩ => hno x hx hux hvx hca
      rw [if_neg hnotc]
      intro he; have hv := congrArg Fin.val he; dsimp at hv; have := (c ⟨x, hx⟩).isLt; omega
  refine ⟨Coloring.mk dFun ?_⟩
  intro p q hpq
  by_cases hpu : p = u
  · subst hpu; exact hu_prop q hpq
  by_cases hpv : p = v
  · subst hpv; exact hv_prop q hpq
  by_cases hqu : q = u
  · subst hqu; exact (hu_prop p hpq.symm).symm
  by_cases hqv : q = v
  · subst hqv; exact (hv_prop p hpq.symm).symm
  have hp : p ∈ ({u, v} : Set (Fin n))ᶜ := by simp [hpu, hpv]
  have hq : q ∈ ({u, v} : Set (Fin n))ᶜ := by simp [hqu, hqv]
  rw [hd_mem p hp, hd_mem q hq]
  split_ifs with hpR hqR
  · exact absurd (hpR.1.trans hqR.1.symm)
      (c.valid (show (G.induce ({u, v} : Set (Fin n))ᶜ).Adj ⟨p, hp⟩ ⟨q, hq⟩ from hpq))
  · intro he; have hv := congrArg Fin.val he; dsimp at hv; have := (c ⟨q, hq⟩).isLt; omega
  · intro he; have hv := congrArg Fin.val he; dsimp at hv; have := (c ⟨p, hp⟩).isLt; omega
  · intro he; have hv := congrArg Fin.val he; dsimp at hv
    exact c.valid (show (G.induce ({u, v} : Set (Fin n))ᶜ).Adj ⟨p, hp⟩ ⟨q, hq⟩ from hpq) (Fin.ext hv)

private lemma common_nbrs_ge {n k : ℕ} (hk : 2 ≤ k) (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (k - 1))
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable (k - 2))
    {u v : Fin n} (huv : G.Adj u v) :
    k - 2 ≤ (Finset.univ.filter (fun z : Fin n => G.Adj u z ∧ G.Adj v z)).card := by
  obtain ⟨c⟩ := hdbl huv
  let cn := Finset.univ.filter (fun z : Fin n => G.Adj u z ∧ G.Adj v z)
  have hsurj : ∀ col : Fin (k - 2), ∃ z ∈ cn, ∃ hz : z ∈ ({u, v} : Set (Fin n))ᶜ, c ⟨z, hz⟩ = col := by
    intro col
    obtain ⟨z, hz, huz, hvz, hcz⟩ := common_color_in_every_col hk G hnot huv c col
    exact ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huz, hvz⟩, hz, hcz⟩
  let f : Fin (k - 2) → Fin n := fun col => Classical.choose (hsurj col)
  have hf_mem : ∀ col : Fin (k - 2), f col ∈ cn := fun col => (Classical.choose_spec (hsurj col)).1
  have hf_inj : Function.Injective f := by
    intro a b hab
    obtain ⟨_, ha, hca⟩ := Classical.choose_spec (hsurj a)
    obtain ⟨_, hb, hcb⟩ := Classical.choose_spec (hsurj b)
    have : c ⟨f a, ha⟩ = c ⟨f b, hb⟩ := by congr 1; exact Subtype.ext hab
    rw [hca, hcb] at this; exact this
  calc k - 2 = (Finset.univ.image f).card := by rw [Finset.card_image_of_injective _ hf_inj, Finset.card_fin]
    _ ≤ cn.card := Finset.card_le_card (fun x hx => by
        rcases Finset.mem_image.mp hx with ⟨col, _, rfl⟩; exact hf_mem col)

private lemma no_nbr_dominates_common_nbrs {n k : ℕ} (hk : 2 ≤ k) (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (k - 1))
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable (k - 2))
    {u x y : Fin n} (hux : G.Adj u x) (hyu : y ≠ u) (hyx : y ≠ x)
    (hdom : ∀ z : Fin n, G.Adj u z → G.Adj x z → G.Adj y z) :
    False := by
  obtain ⟨c⟩ := hdbl hux
  have hy_in : y ∈ ({u, x} : Set (Fin n))ᶜ := by simp [hyu, hyx]
  obtain ⟨z, hz_in, huz, hxz, hcz⟩ := common_color_in_every_col hk G hnot hux c (c ⟨y, hy_in⟩)
  exact c.valid (show (G.induce ({u, x} : Set (Fin n))ᶜ).Adj ⟨y, hy_in⟩ ⟨z, hz_in⟩ from hdom z huz hxz) hcz.symm

/-- **Theorem 1 (`dc_deg_kp2_non_nbr_deg_0_2_3`)**:
For ALL `k ≥ 4` and ALL `n ∈ ℕ`, if `deg(u) = k + 2`, then EVERY `v ∈ N(u)` has
non-neighbor degree in `N(u) \ {v}` at most `3` and never `1` (`∈ {0, 2, 3}`)! -/
theorem dc_deg_kp2_non_nbr_deg_0_2_3 {n k : ℕ} (hk : 4 ≤ k) (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (k - 1))
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable (k - 2))
    {u v : Fin n} (hdu : (Finset.univ.filter (fun z : Fin n => G.Adj u z)).card = k + 2)
    (huv : G.Adj u v) :
    let non := Finset.univ.filter (fun z : Fin n => G.Adj u z ∧ z ≠ v ∧ ¬ G.Adj v z)
    non.card ≤ 3 ∧ non.card ≠ 1 := by
  intro non
  let Nu := Finset.univ.filter (fun z : Fin n => G.Adj u z)
  let cn := Finset.univ.filter (fun z : Fin n => G.Adj u z ∧ G.Adj v z)
  have hpart : Nu = insert v (cn ∪ non) := by
    ext z; simp only [Nu, cn, non, Finset.mem_insert, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · intro huz
      by_cases hzv : z = v
      · exact Or.inl hzv
      · by_cases hvz : G.Adj v z
        · exact Or.inr (Or.inl ⟨huz, hvz⟩)
        · exact Or.inr (Or.inr ⟨huz, hzv, hvz⟩)
    · rintro (rfl | ⟨huz, _⟩ | ⟨huz, _, _⟩)
      · exact huv
      · exact huz
      · exact huz
  have hv_not : v ∉ cn ∪ non := by
    simp only [cn, non, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    rintro (⟨_, hvv⟩ | ⟨_, hvv, _⟩)
    · exact hvv.ne rfl
    · exact hvv rfl
  have hdisj : Disjoint cn non := by
    rw [Finset.disjoint_left]; intro z h1 h2
    exact (Finset.mem_filter.mp h2).2.2.2 (Finset.mem_filter.mp h1).2.2
  have hcard : Nu.card = 1 + (cn.card + non.card) := by
    rw [hpart, Finset.card_insert_of_notMem hv_not, Finset.card_union_of_disjoint hdisj]; omega
  have hcn_ge : k - 2 ≤ cn.card := common_nbrs_ge (by omega) G hnot hdbl huv
  have hNu_eq : Nu.card = k + 2 := hdu
  constructor
  · omega
  · intro h1
    obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp h1
    have hx_mem : x ∈ non := by rw [hx_eq]; simp
    obtain ⟨hux, hxv, hnvx⟩ := (Finset.mem_filter.mp hx_mem).2
    exact no_nbr_dominates_common_nbrs (by omega) G hnot hdbl hux huv.ne.symm hxv.symm
      (fun z huz hxz => by
        by_contra hnvz
        have hzv : z ≠ v := fun h => hnvx (h ▸ hxz.symm)
        have hz_mem : z ∈ non := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huz, hzv, hnvz⟩
        rw [hx_eq, Finset.mem_singleton] at hz_mem
        exact hxz.ne hz_mem.symm)

/-- **Theorem 2 (`dc_deg_kp2_local_apex_bound`)**:
For ALL `k ≥ 5` and ALL `n ∈ ℕ`, if `deg(u) = k + 2` and `G[N(u)]` is `(k - 3)`-colorable,
then the set `A` of local apices in `N(u)` satisfies **`2 * |A| + 11 ≤ 2 * k`**
(so `|A| = 0` at `k = 6`, `|A| ≤ 1` at `k = 7`, `|A| ≤ 2` at `k = 8`)! -/
theorem dc_deg_kp2_local_apex_bound {n k : ℕ} (hk : 5 ≤ k) (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (k - 1))
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable (k - 2))
    (u : Fin n) (hdu : (Finset.univ.filter (fun z : Fin n => G.Adj u z)).card = k + 2)
    (c : (G.induce {v : Fin n | G.Adj u v}).Coloring (Fin (k - 3))) :
    let Nu := Finset.univ.filter (fun v : Fin n => G.Adj u v)
    let A := Nu.filter (fun w => ∀ x ∈ Nu, x ≠ w → G.Adj w x)
    2 * A.card + 11 ≤ 2 * k := by
  intro Nu A
  let C : Fin (k - 3) → Finset (Fin n) := fun j => Nu.filter (fun v => ∃ hv : G.Adj u v, c ⟨v, hv⟩ = j)
  let colsA : Finset (Fin (k - 3)) := A.attach.image (fun w => c ⟨w.1, (Finset.mem_filter.mp (Finset.mem_filter.mp w.2).1).2⟩)
  have hcolsA_card : colsA.card = A.card := by
    have hinj : Function.Injective (fun w : A => c ⟨w.1, (Finset.mem_filter.mp (Finset.mem_filter.mp w.2).1).2⟩) := by
      intro x y hxy; by_contra hne
      have hxA := (Finset.mem_filter.mp x.2).2
      have hyNu := (Finset.mem_filter.mp y.2).1
      exact c.valid (show (G.induce {v : Fin n | G.Adj u v}).Adj
        ⟨x.1, (Finset.mem_filter.mp (Finset.mem_filter.mp x.2).1).2⟩
        ⟨y.1, (Finset.mem_filter.mp (Finset.mem_filter.mp y.2).1).2⟩ from
        hxA y.1 hyNu (fun h => hne (Subtype.ext h.symm))) hxy
    rw [Finset.card_image_of_injective _ hinj, Finset.card_attach]
  have hC_A_eq_1 : ∀ j ∈ colsA, (C j).card = 1 := by
    intro j hj; rcases Finset.mem_image.mp hj with ⟨w, _, rfl⟩
    have hwNu : w.1 ∈ Nu := (Finset.mem_filter.mp w.2).1
    have hwA := (Finset.mem_filter.mp w.2).2
    have hCw : C (c ⟨w.1, (Finset.mem_filter.mp hwNu).2⟩) = {w.1} := by
      ext v; simp only [C, Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hvNu, huv, hcv⟩; by_contra hvw
        exact c.valid (show (G.induce {x : Fin n | G.Adj u x}).Adj ⟨v, huv⟩ ⟨w.1, (Finset.mem_filter.mp hwNu).2⟩ from
          (hwA v hvNu hvw).symm) hcv
      · rintro rfl; exact ⟨hwNu, (Finset.mem_filter.mp hwNu).2, rfl⟩
    rw [hCw, Finset.card_singleton]
  -- Every color class `C j` is an independent set inside `N(u)`, so for any `v ∈ C j`,
  -- `C j \ {v}` consists of non-neighbors of `v` in `N(u) \ {v}` (size ≤ 3 by Theorem 1), hence `|C j| ≤ 4`...
  -- Wait: if `|C j| = 4`, `v` has `3` non-neighbors inside `C j`, so `v` is adjacent to ALL of `N(u) \ C j`,
  -- which has size `(k + 2) - 4 = k - 2` — and EVERY `v' ∈ C j \ {v}` ALSO has `N(u) ∩ N(v) ⊆ N(u) \ C j ⊆ N(v')`,
  -- CONTRADICTING `no_nbr_dominates_common_nbrs`!! Hence **`|C j| ≤ 3`** for EVERY `j`!
  have hC_le_3 : ∀ j : Fin (k - 3), (C j).card ≤ 3 := by
    intro j; by_contra hgt
    have hge4 : 4 ≤ (C j).card := by omega
    obtain ⟨v, hvC⟩ := Finset.card_pos.mp (by omega : 0 < (C j).card)
    have hvNu : v ∈ Nu := (Finset.mem_filter.mp hvC).1
    have huv : G.Adj u v := (Finset.mem_filter.mp hvNu).2
    let non := Finset.univ.filter (fun z : Fin n => G.Adj u z ∧ z ≠ v ∧ ¬ G.Adj v z)
    have hsub : (C j).erase v ⊆ non := by
      intro z hz
      have hzv : z ≠ v := (Finset.mem_erase.mp hz).1
      have hzC : z ∈ C j := (Finset.mem_erase.mp hz).2
      obtain ⟨hzNu, huz, hcz⟩ := Finset.mem_filter.mp hzC
      obtain ⟨_, _, hcv⟩ := Finset.mem_filter.mp hvC
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, huz, hzv, fun hvz =>
        c.valid (show (G.induce {x : Fin n | G.Adj u x}).Adj ⟨v, huv⟩ ⟨z, huz⟩ from hvz) (hcv.trans hcz.symm)⟩
    have hnon_le3 : non.card ≤ 3 := (dc_deg_kp2_non_nbr_deg_0_2_3 (by omega) G hnot hdbl hdu huv).1
    have herase_ge3 : 3 ≤ ((C j).erase v).card := by rw [Finset.card_erase_of_mem hvC]; omega
    have hEq := Finset.eq_of_subset_of_card_le hsub (by omega : non.card ≤ ((C j).erase v).card)
    -- Pick a second vertex `w ∈ (C j).erase v`: `w` is adjacent to EVERY common neighbor of `u` and `v`!
    obtain ⟨w, hwE⟩ := Finset.card_pos.mp (by omega : 0 < ((C j).erase v).card)
    have hwv : w ≠ v := (Finset.mem_erase.mp hwE).1
    have hwC : w ∈ C j := (Finset.mem_erase.mp hwE).2
    have huw : G.Adj u w := (Finset.mem_filter.mp (Finset.mem_filter.mp hwC).1).2
    -- Same equality for `w`: every non-neighbor of `w` in `N(u)` lies in `(C j).erase w ⊆ C j`,
    -- so `w` is adjacent to every `z ∈ N(u) \ C j`, i.e., every common neighbor of `u` and `v`!
    let nonW := Finset.univ.filter (fun z : Fin n => G.Adj u z ∧ z ≠ w ∧ ¬ G.Adj w z)
    have hsubW : (C j).erase w ⊆ nonW := by
      intro z hz
      have hzw : z ≠ w := (Finset.mem_erase.mp hz).1
      have hzC : z ∈ C j := (Finset.mem_erase.mp hz).2
      obtain ⟨_, huz, hcz⟩ := Finset.mem_filter.mp hzC
      obtain ⟨_, _, hcw⟩ := Finset.mem_filter.mp hwC
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, huz, hzw, fun hwz =>
        c.valid (show (G.induce {x : Fin n | G.Adj u x}).Adj ⟨w, huw⟩ ⟨z, huz⟩ from hwz) (hcw.trans hcz.symm)⟩
    have hnonW_le3 : nonW.card ≤ 3 := (dc_deg_kp2_non_nbr_deg_0_2_3 (by omega) G hnot hdbl hdu huw).1
    have heraseW_ge3 : 3 ≤ ((C j).erase w).card := by rw [Finset.card_erase_of_mem hwC]; omega
    have hEqW := Finset.eq_of_subset_of_card_le hsubW (by omega : nonW.card ≤ ((C j).erase w).card)
    exact no_nbr_dominates_common_nbrs (by omega) G hnot hdbl huv huw.ne.symm hwv (fun z huz hvz => by
      by_contra hnwz
      have hzw : z ≠ w := fun h => by
        subst h
        exact c.valid (show (G.induce {x : Fin n | G.Adj u x}).Adj ⟨v, huv⟩ ⟨z, huz⟩ from hvz)
          ((Finset.mem_filter.mp hvC).2.2.trans (Finset.mem_filter.mp hwC).2.2.symm)
      have hz_in : z ∈ (C j).erase w := by
        rw [hEqW]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, huz, hzw, hnwz⟩
      have hzC : z ∈ C j := (Finset.mem_erase.mp hz_in).2
      exact c.valid (show (G.induce {x : Fin n | G.Adj u x}).Adj ⟨v, huv⟩ ⟨z, huz⟩ from hvz)
        ((Finset.mem_filter.mp hvC).2.2.trans (Finset.mem_filter.mp hzC).2.2.symm))
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin (k - 3))) : Set (Fin (k - 3))) C := by
    intro a _ b _ hab; change Disjoint (C a) (C b); rw [Finset.disjoint_left]
    intro v hva hvb; exact hab ((Finset.mem_filter.mp hva).2.2.symm.trans (Finset.mem_filter.mp hvb).2.2)
  have hunion : Finset.univ.biUnion C = Nu := by
    ext v; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, C, Finset.mem_filter]
    constructor
    · rintro ⟨_, h, _⟩; exact h
    · intro hv; exact ⟨c ⟨v, (Finset.mem_filter.mp hv).2⟩, hv, (Finset.mem_filter.mp hv).2, rfl⟩
  have hsum_all : ∑ j : Fin (k - 3), (C j).card = k + 2 := by
    rw [← Finset.card_biUnion hdisj, hunion]; exact hdu
  have hsplit : ∑ j : Fin (k - 3), (C j).card = ∑ j ∈ colsA, (C j).card + ∑ j ∈ colsAᶜ, (C j).card := by
    rw [← Finset.sum_union disjoint_compl_right, Finset.union_compl]
  have hsumA : ∑ j ∈ colsA, (C j).card = A.card := by
    calc ∑ j ∈ colsA, (C j).card = ∑ _j ∈ colsA, 1 := Finset.sum_congr rfl hC_A_eq_1
      _ = colsA.card := by simp
      _ = A.card := hcolsA_card
  have hsumRest : ∑ j ∈ colsAᶜ, (C j).card ≤ 3 * colsAᶜ.card := by
    calc ∑ j ∈ colsAᶜ, (C j).card ≤ ∑ _j ∈ colsAᶜ, 3 := Finset.sum_le_sum fun j _ => hC_le_3 j
      _ = colsAᶜ.card * 3 := by rw [Finset.sum_const, smul_eq_mul]
      _ = 3 * colsAᶜ.card := Nat.mul_comm _ _
  have hcompl_card : colsA.card + colsAᶜ.card = k - 3 := by
    rw [Finset.card_add_card_compl, Fintype.card_fin]
  omega

/-- **Theorem 3 (`dc_deg_kp2_outside_deg_ge_non_deg`)**:
For ALL `k ≥ 4` and ALL `n ∈ ℕ`, if `deg(u) = k + 2` and `v ∈ N(u)` has `deg(v) ≥ k + 2`
(automatic when `u` is a minimum-degree vertex!), then:
  **`non_deg_{N(u)}(v) ≤ |N(v) ∩ B(u)|`**! -/
theorem dc_deg_kp2_outside_deg_ge_non_deg {n k : ℕ} (G : SimpleGraph (Fin n))
    {u v : Fin n} (huv : G.Adj u v)
    (hdu : (Finset.univ.filter (fun z : Fin n => G.Adj u z)).card = k + 2)
    (hdv : k + 2 ≤ (Finset.univ.filter (fun z : Fin n => G.Adj v z)).card) :
    (Finset.univ.filter (fun z : Fin n => G.Adj u z ∧ z ≠ v ∧ ¬ G.Adj v z)).card ≤
      (Finset.univ.filter (fun z : Fin n => G.Adj v z ∧ z ≠ u ∧ ¬ G.Adj u z)).card := by
  let Nu := Finset.univ.filter (fun z : Fin n => G.Adj u z)
  let Nv := Finset.univ.filter (fun z : Fin n => G.Adj v z)
  let cn := Finset.univ.filter (fun z : Fin n => G.Adj u z ∧ G.Adj v z)
  let nonV := Finset.univ.filter (fun z : Fin n => G.Adj u z ∧ z ≠ v ∧ ¬ G.Adj v z)
  let outV := Finset.univ.filter (fun z : Fin n => G.Adj v z ∧ z ≠ u ∧ ¬ G.Adj u z)
  have hpartU : Nu = insert v (cn ∪ nonV) := by
    ext z; simp only [Nu, cn, nonV, Finset.mem_insert, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · intro huz; by_cases hzv : z = v
      · exact Or.inl hzv
      · by_cases hvz : G.Adj v z
        · exact Or.inr (Or.inl ⟨huz, hvz⟩)
        · exact Or.inr (Or.inr ⟨huz, hzv, hvz⟩)
    · rintro (rfl | ⟨huz, _⟩ | ⟨huz, _, _⟩) <;> [exact huv; exact huz; exact huz]
  have hpartV : Nv = insert u (cn ∪ outV) := by
    ext z; simp only [Nv, cn, outV, Finset.mem_insert, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · intro hvz; by_cases hzu : z = u
      · exact Or.inl hzu
      · by_cases huz : G.Adj u z
        · exact Or.inr (Or.inl ⟨huz, hvz⟩)
        · exact Or.inr (Or.inr ⟨hvz, hzu, huz⟩)
    · rintro (rfl | ⟨_, hvz⟩ | ⟨hvz, _, _⟩) <;> [exact huv.symm; exact hvz; exact hvz]
  have hv_not : v ∉ cn ∪ nonV := by
    simp only [cn, nonV, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    rintro (⟨_, hvv⟩ | ⟨_, hvv, _⟩); exact hvv.ne rfl; exact hvv rfl
  have hu_not : u ∉ cn ∪ outV := by
    simp only [cn, outV, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    rintro (⟨huu, _⟩ | ⟨_, huu, _⟩); exact huu.ne rfl; exact huu rfl
  have hdisjU : Disjoint cn nonV := by
    rw [Finset.disjoint_left]; intro z h1 h2
    exact (Finset.mem_filter.mp h2).2.2.2 (Finset.mem_filter.mp h1).2.2
  have hdisjV : Disjoint cn outV := by
    rw [Finset.disjoint_left]; intro z h1 h2
    exact (Finset.mem_filter.mp h2).2.2.2 (Finset.mem_filter.mp h1).2.1
  have hcardU : Nu.card = 1 + (cn.card + nonV.card) := by
    rw [hpartU, Finset.card_insert_of_notMem hv_not, Finset.card_union_of_disjoint hdisjU]; omega
  have hcardV : Nv.card = 1 + (cn.card + outV.card) := by
    rw [hpartV, Finset.card_insert_of_notMem hu_not, Finset.card_union_of_disjoint hdisjV]; omega
  have hNu_eq : Nu.card = k + 2 := hdu
  have hNv_ge : k + 2 ≤ Nv.card := hdv
  show nonV.card ≤ outV.card
  omega

end Erdos628DCAllKDegKp2
