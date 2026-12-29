import Mathlib

-- General-k structural theorem for ALL k ≥ 5 and ALL n ∈ ℕ (Erdős Problem #628):
-- Generalizes `Erdos628_unique_3col_outside.lean` from `k = 6` to ALL `k ≥ 5`!
--
-- Whenever `u` is a vertex in a `k`-chromatic double-critical graph `G` whose neighborhood
-- `H = G[N(u)]` is uniquely `(k - 3)`-colorable with partition `part : N(u) → Fin (k - 3)`:
--   1. (forced_colors_from_unique_col): Every `(k - 2)`-coloring of `G - {x, y}` (for any edge `xy`
--      in `B = V \ N[u]`) freezes `H` up to color permutation avoiding `c(u)`.
--   2. (rainbow_outside_is_independent): If `δ(G[B]) ≥ 3`, the rainbow outside set `S` is an
--      **independent set** in `G`.
--   3. (Bi_edge_common_nbr_misses_same_part): Every edge `b₁ b₂` in `B` where `b₁` misses `P_i`
--      has a common neighbor `z ∈ B` that also misses `P_i`.
--   4. (no_triangle_in_Bi_of_edge_outside): If `B \ {b₁, b₂, b₃}` contains an edge, then
--      `{b₁, b₂, b₃}` cannot form a triangle inside `B_i`.
--   5. (O_nonempty_of_unique_col): If `δ(G[B]) ≥ 3` and `|B| ≥ 5`, then there MUST exist a vertex
--      `o ∈ B` missing at least **two** color classes of `H` (`O ≠ ∅`, else `G` is `(k - 2)`-colorable!).

namespace Erdos628UniqueColOutsideGeneralK

open SimpleGraph
open scoped Classical

/-- General-`k` common-color lemma. -/
theorem common_color_in_every_col {n k : ℕ} (hk : 2 ≤ k) (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (k - 1))
    {u v : Fin n} (huv : G.Adj u v)
    (c : (G.induce ({u, v} : Set (Fin n))ᶜ).Coloring (Fin (k - 2)))
    (col : Fin (k - 2)) :
    ∃ z : Fin n, ∃ (hz : z ∈ ({u, v} : Set (Fin n))ᶜ),
      G.Adj u z ∧ G.Adj v z ∧ c ⟨z, hz⟩ = col := by
  by_contra hno
  push Not at hno
  apply hnot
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
    intro x hux
    rw [hd_u]
    by_cases hxv : x = v
    · subst hxv; rw [hd_v]; intro he; have hv := congrArg Fin.val he; dsimp at hv; have := col.isLt; omega
    · have hx : x ∈ ({u, v} : Set (Fin n))ᶜ := by simp [hux.ne.symm, hxv]
      rw [hd_mem x hx]
      split_ifs with hcond
      · intro he; have hv := congrArg Fin.val he; dsimp at hv; have := col.isLt; omega
      · intro he; have hv := congrArg Fin.val he; dsimp at hv
        exact hcond ⟨Fin.ext hv.symm, hux⟩
  have hv_prop : ∀ x : Fin n, G.Adj v x → dFun v ≠ dFun x := by
    intro x hvx
    rw [hd_v]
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

/-- Uniquely `m`-colorable neighborhood of `u`. -/
def UniqueNbrColorable {n m : ℕ} (G : SimpleGraph (Fin n)) (u : Fin n)
    (part : {z : Fin n // G.Adj u z} → Fin m) : Prop :=
  ∀ c : (G.induce {z : Fin n | G.Adj u z}).Coloring (Fin m),
    ∃ π : Fin m → Fin m, Function.Injective π ∧ ∀ z, c z = π (part z)

private def dropColorKm3 {k : ℕ} (hk : 5 ≤ k) (a x : Fin (k - 2)) (h : x ≠ a) : Fin (k - 3) :=
  if hlt : x.val < a.val then ⟨x.val, by omega⟩
  else ⟨x.val - 1, by
    have hne : x.val ≠ a.val := fun he => h (Fin.ext he)
    omega⟩

private lemma dropColorKm3_ne {k : ℕ} (hk : 5 ≤ k) {a x y : Fin (k - 2)}
    (hx : x ≠ a) (hy : y ≠ a) (hxy : x ≠ y) :
    dropColorKm3 hk a x hx ≠ dropColorKm3 hk a y hy := by
  have hvxy : x.val ≠ y.val := fun h => hxy (Fin.ext h)
  have hvxa : x.val ≠ a.val := fun h => hx (Fin.ext h)
  have hvya : y.val ≠ a.val := fun h => hy (Fin.ext h)
  intro he
  have hval := congrArg Fin.val he
  by_cases hxlt : x.val < a.val <;> by_cases hylt : y.val < a.val <;>
    simp [dropColorKm3, hxlt, hylt] at hval <;> omega

/-- **Theorem 1 (`forced_colors_from_unique_col`)**:
For any edge `xy` in `B = V \ N[u]` and any `(k - 2)`-coloring `c` of `G - {x, y}`, there exists
an injective `σ : Fin (k - 3) → Fin (k - 2)` avoiding `c(u)` such that `c(z) = σ (part z)` for all `z ∈ N(u)`. -/
theorem forced_colors_from_unique_col {n k : ℕ} (hk : 5 ≤ k) (G : SimpleGraph (Fin n))
    {u x y : Fin n}
    {part : {z : Fin n // G.Adj u z} → Fin (k - 3)}
    (huniq : UniqueNbrColorable G u part)
    (hxu : x ≠ u) (hyu : y ≠ u) (hnux : ¬ G.Adj u x) (hnuy : ¬ G.Adj u y)
    (c : (G.induce ({x, y} : Set (Fin n))ᶜ).Coloring (Fin (k - 2))) :
    ∃ (cu : Fin (k - 2)) (σ : Fin (k - 3) → Fin (k - 2)),
      Function.Injective σ ∧
      (∀ i : Fin (k - 3), σ i ≠ cu) ∧
      c ⟨u, by simp [hxu.symm, hyu.symm]⟩ = cu ∧
      ∀ (z : Fin n) (huz : G.Adj u z),
        c ⟨z, by
          intro hzx
          rcases hzx with rfl | rfl
          · exact hnux huz
          · exact hnuy huz⟩ = σ (part ⟨z, huz⟩) := by
  have hu_in : u ∈ ({x, y} : Set (Fin n))ᶜ := by simp [hxu.symm, hyu.symm]
  have hz_in : ∀ (z : Fin n), G.Adj u z → z ∈ ({x, y} : Set (Fin n))ᶜ := by
    intro z huz hzx
    rcases hzx with rfl | rfl
    · exact hnux huz
    · exact hnuy huz
  let cu : Fin (k - 2) := c ⟨u, hu_in⟩
  let c3 : (G.induce {z : Fin n | G.Adj u z}).Coloring (Fin (k - 3)) :=
    Coloring.mk (fun z =>
      dropColorKm3 hk cu (c ⟨z.1, hz_in z.1 z.2⟩)
        (fun he => c.valid (show (G.induce ({x, y} : Set (Fin n))ᶜ).Adj ⟨u, hu_in⟩ ⟨z.1, hz_in z.1 z.2⟩
          from z.2) he.symm))
      (fun hzw => dropColorKm3_ne hk _ _ (c.valid hzw))
  obtain ⟨π, hπ_inj, hπ_eq⟩ := huniq c3
  let lift : Fin (k - 3) → Fin (k - 2) := fun t =>
    if t.val < cu.val then ⟨t.val, by omega⟩ else ⟨t.val + 1, by omega⟩
  have hlift_ne : ∀ t : Fin (k - 3), lift t ≠ cu := by
    intro t he
    have hval := congrArg Fin.val he
    by_cases ht : t.val < cu.val <;> simp [lift, ht] at hval <;> omega
  have hlift_inj : Function.Injective lift := by
    intro a b he
    have hval := congrArg Fin.val he
    apply Fin.ext
    by_cases ha : a.val < cu.val <;> by_cases hb : b.val < cu.val <;>
      simp [lift, ha, hb] at hval <;> omega
  have hlift_drop : ∀ (a : Fin (k - 2)) (ha : a ≠ cu), lift (dropColorKm3 hk cu a ha) = a := by
    intro a ha
    have hane : a.val ≠ cu.val := fun h => ha (Fin.ext h)
    have ha_lt : a.val < k - 2 := a.isLt
    have hcu_lt : cu.val < k - 2 := cu.isLt
    apply Fin.ext
    by_cases hlt : a.val < cu.val
    · simp only [lift, dropColorKm3, dif_pos hlt, if_pos hlt]
    · have hgt : cu.val < a.val := by omega
      have hnotlt : ¬ (a.val - 1 < cu.val) := by omega
      simp only [lift, dropColorKm3, dif_neg hlt, if_neg hnotlt]
      omega
  refine ⟨cu, lift ∘ π, hlift_inj.comp hπ_inj, fun i => hlift_ne (π i), rfl, ?_⟩
  intro z huz
  have h : dropColorKm3 hk cu (c ⟨z, hz_in z huz⟩)
      (fun he => c.valid (show (G.induce ({x, y} : Set (Fin n))ᶜ).Adj ⟨u, hu_in⟩ ⟨z, hz_in z huz⟩ from huz) he.symm)
      = π (part ⟨z, huz⟩) := hπ_eq ⟨z, huz⟩
  exact (hlift_drop _ _).symm.trans (congrArg lift h)

private lemma image_sigma_eq_erase {k : ℕ} (hk : 5 ≤ k)
    (cu : Fin (k - 2)) (σ : Fin (k - 3) → Fin (k - 2))
    (hσ_inj : Function.Injective σ) (hσ_ne : ∀ i, σ i ≠ cu) :
    Finset.univ.image σ = Finset.univ.erase cu := by
  apply Finset.eq_of_subset_of_card_le
  · intro w hw
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw
    exact Finset.mem_erase.mpr ⟨hσ_ne i, Finset.mem_univ _⟩
  · rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_image_of_injective _ hσ_inj,
        Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
    omega

/-- **Theorem 2 (`rainbow_outside_is_independent`)**:
For ALL `k ≥ 5`, if `H = G[N(u)]` is uniquely `(k - 3)`-colorable and `δ(G[B]) ≥ 3`,
then `S` (vertices in `B` hitting all `k - 3` color classes of `H`) is an **independent set**! -/
theorem rainbow_outside_is_independent {n k : ℕ} (hk : 5 ≤ k) (G : SimpleGraph (Fin n))
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable (k - 2))
    {u : Fin n}
    {part : {z : Fin n // G.Adj u z} → Fin (k - 3)}
    (huniq : UniqueNbrColorable G u part)
    (hdegB : ∀ a : Fin n, a ≠ u → ¬ G.Adj u a →
      3 ≤ (Finset.univ.filter (fun b : Fin n => b ≠ u ∧ ¬ G.Adj u b ∧ G.Adj a b)).card)
    {s₁ s₂ : Fin n}
    (hs₁u : s₁ ≠ u) (hs₂u : s₂ ≠ u) (hnus₁ : ¬ G.Adj u s₁) (hnus₂ : ¬ G.Adj u s₂)
    (hrb₁ : ∀ i : Fin (k - 3), ∃ z : Fin n, ∃ huz : G.Adj u z, part ⟨z, huz⟩ = i ∧ G.Adj s₁ z)
    (hrb₂ : ∀ i : Fin (k - 3), ∃ z : Fin n, ∃ huz : G.Adj u z, part ⟨z, huz⟩ = i ∧ G.Adj s₂ z) :
    ¬ G.Adj s₁ s₂ := by
  intro hs12
  have hB_minus_edge : ∃ x y : Fin n,
      x ≠ u ∧ ¬ G.Adj u x ∧ x ≠ s₁ ∧ x ≠ s₂ ∧
      y ≠ u ∧ ¬ G.Adj u y ∧ y ≠ s₁ ∧ y ≠ s₂ ∧ G.Adj x y := by
    let B : Finset (Fin n) := Finset.univ.filter (fun b : Fin n => b ≠ u ∧ ¬ G.Adj u b)
    have hs₁B : s₁ ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs₁u, hnus₁⟩
    have hcard_B : 4 ≤ B.card := by
      have h3 := hdegB s₁ hs₁u hnus₁
      have hsub : insert s₁ (Finset.univ.filter (fun b : Fin n => b ≠ u ∧ ¬ G.Adj u b ∧ G.Adj s₁ b)) ⊆ B := by
        intro w hw
        simp only [Finset.mem_insert] at hw
        rcases hw with rfl | hw
        · exact hs₁B
        · have h := (Finset.mem_filter.mp hw).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1, h.2.1⟩
      have hns : s₁ ∉ Finset.univ.filter (fun b : Fin n => b ≠ u ∧ ¬ G.Adj u b ∧ G.Adj s₁ b) := by simp
      have hle := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hns] at hle
      omega
    have hR_non : (B \ {s₁, s₂}).Nonempty := by
      have hpair : ({s₁, s₂} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
      have hsub : ({s₁, s₂} : Finset (Fin n)) ⊆ B := by
        intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact hs₁B
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs₂u, hnus₂⟩
      have hc : 2 ≤ (B \ {s₁, s₂}).card := by
        rw [Finset.card_sdiff_of_subset hsub]; omega
      exact Finset.card_pos.mp (by omega)
    obtain ⟨x, hxR⟩ := hR_non
    have hxB : x ∈ B := (Finset.mem_sdiff.mp hxR).1
    have hxnot : x ∉ ({s₁, s₂} : Finset (Fin n)) := (Finset.mem_sdiff.mp hxR).2
    have hxu : x ≠ u := (Finset.mem_filter.mp hxB).2.1
    have hnux : ¬ G.Adj u x := (Finset.mem_filter.mp hxB).2.2
    have hx1 : x ≠ s₁ := fun h => hxnot (by simp [h])
    have hx2 : x ≠ s₂ := fun h => hxnot (by simp [h])
    let Nx := Finset.univ.filter (fun b : Fin n => b ≠ u ∧ ¬ G.Adj u b ∧ G.Adj x b)
    have hNx3 : 3 ≤ Nx.card := hdegB x hxu hnux
    have hdiff_non : (Nx \ {s₁, s₂}).Nonempty := by
      have hc : 1 ≤ (Nx \ {s₁, s₂}).card := by
        have hle := Finset.card_sdiff_add_card_inter Nx ({s₁, s₂} : Finset (Fin n))
        have hint : (Nx ∩ {s₁, s₂}).card ≤ 2 :=
          (Finset.card_le_card Finset.inter_subset_right).trans Finset.card_le_two
        omega
      exact Finset.card_pos.mp (by omega)
    obtain ⟨y, hy⟩ := hdiff_non
    have hyNx := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hy).1).2
    have hynot := (Finset.mem_sdiff.mp hy).2
    exact ⟨x, y, hxu, hnux, hx1, hx2, hyNx.1, hyNx.2.1,
      fun h => hynot (by simp [h]), fun h => hynot (by simp [h]), hyNx.2.2⟩
  obtain ⟨x, y, hxu, hnux, hx1, hx2, hyu, hnuy, hy1, hy2, hxy⟩ := hB_minus_edge
  obtain ⟨c⟩ := hdbl hxy
  obtain ⟨cu, σ, hσ_inj, hσ_ne, _, hc_part⟩ :=
    forced_colors_from_unique_col hk G huniq hxu hyu hnux hnuy c
  have hrange := image_sigma_eq_erase hk cu σ hσ_inj hσ_ne
  have hs₁_in : s₁ ∈ ({x, y} : Set (Fin n))ᶜ := by simp [hx1.symm, hy1.symm]
  have hs₂_in : s₂ ∈ ({x, y} : Set (Fin n))ᶜ := by simp [hx2.symm, hy2.symm]
  have hforce : ∀ (s : Fin n) (hs_in : s ∈ ({x, y} : Set (Fin n))ᶜ),
      (∀ i : Fin (k - 3), ∃ z : Fin n, ∃ huz : G.Adj u z, part ⟨z, huz⟩ = i ∧ G.Adj s z) →
      c ⟨s, hs_in⟩ = cu := by
    intro s hs_in hrb
    by_contra hne
    have hmem : c ⟨s, hs_in⟩ ∈ Finset.univ.image σ := by
      rw [hrange]; exact Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
    obtain ⟨z, huz, hpz, hsz⟩ := hrb i
    have hcz := hc_part z huz
    rw [hpz, hi] at hcz
    exact c.valid (show (G.induce ({x, y} : Set (Fin n))ᶜ).Adj ⟨s, hs_in⟩ ⟨z, by
      intro hzx; rcases hzx with rfl | rfl; exact hnux huz; exact hnuy huz⟩ from hsz) hcz.symm
  exact c.valid (show (G.induce ({x, y} : Set (Fin n))ᶜ).Adj ⟨s₁, hs₁_in⟩ ⟨s₂, hs₂_in⟩ from hs12)
    ((hforce s₁ hs₁_in hrb₁).trans (hforce s₂ hs₂_in hrb₂).symm)

/-- **Theorem 3 (`Bi_edge_common_nbr_misses_same_part`)**:
For ALL `k ≥ 5`, every edge `b₁ b₂` in `B` where `b₁` misses `P_i` has a common neighbor `z ∈ B`
that also misses `P_i`. -/
theorem Bi_edge_common_nbr_misses_same_part {n k : ℕ} (hk : 5 ≤ k) (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (k - 1))
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable (k - 2))
    {u b₁ b₂ : Fin n}
    {part : {z : Fin n // G.Adj u z} → Fin (k - 3)}
    (huniq : UniqueNbrColorable G u part)
    (hb₁u : b₁ ≠ u) (hb₂u : b₂ ≠ u) (hnub₁ : ¬ G.Adj u b₁) (hnub₂ : ¬ G.Adj u b₂)
    (hb12 : G.Adj b₁ b₂)
    (i : Fin (k - 3))
    (hmiss₁ : ∀ z : Fin n, ∀ huz : G.Adj u z, part ⟨z, huz⟩ = i → ¬ G.Adj b₁ z) :
    ∃ z : Fin n, z ≠ u ∧ ¬ G.Adj u z ∧ G.Adj b₁ z ∧ G.Adj b₂ z ∧
      ∀ w : Fin n, ∀ huw : G.Adj u w, part ⟨w, huw⟩ = i → ¬ G.Adj z w := by
  obtain ⟨c⟩ := hdbl hb12
  obtain ⟨_, σ, hσ_inj, _, _, hc_part⟩ :=
    forced_colors_from_unique_col hk G huniq hb₁u hb₂u hnub₁ hnub₂ c
  obtain ⟨z, hz_in, hb1z, hb2z, hcz⟩ := common_color_in_every_col (by omega) G hnot hb12 c (σ i)
  have hzu : z ≠ u := by rintro rfl; exact hnub₁ hb1z.symm
  have hnuz : ¬ G.Adj u z := by
    intro huz
    have hcz' := hc_part z huz
    have hpi : part ⟨z, huz⟩ = i := hσ_inj (hcz'.symm.trans hcz)
    exact hmiss₁ z huz hpi hb1z
  refine ⟨z, hzu, hnuz, hb1z, hb2z, fun w huw hpw hzw => ?_⟩
  have hcw := hc_part w huw
  rw [hpw] at hcw
  exact c.valid (show (G.induce ({b₁, b₂} : Set (Fin n))ᶜ).Adj ⟨z, hz_in⟩ ⟨w, by
    intro hwx; rcases hwx with rfl | rfl; exact hnub₁ huw; exact hnub₂ huw⟩ from hzw)
    (hcz.trans hcw.symm)

/-- **Theorem 4 (`no_triangle_in_Bi_of_edge_outside`)**:
For ALL `k ≥ 5`, if `B \ {b₁, b₂, b₃}` contains an edge `xy`, then `{b₁, b₂, b₃}` cannot form
a triangle inside `B_i`. -/
theorem no_triangle_in_Bi_of_edge_outside {n k : ℕ} (hk : 5 ≤ k) (G : SimpleGraph (Fin n))
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable (k - 2))
    {u b₁ b₂ b₃ x y : Fin n}
    {part : {z : Fin n // G.Adj u z} → Fin (k - 3)}
    (huniq : UniqueNbrColorable G u part)
    (hxu : x ≠ u) (hyu : y ≠ u) (hnux : ¬ G.Adj u x) (hnuy : ¬ G.Adj u y) (hxy : G.Adj x y)
    (hb₁_out : b₁ ∈ ({x, y} : Set (Fin n))ᶜ)
    (hb₂_out : b₂ ∈ ({x, y} : Set (Fin n))ᶜ)
    (hb₃_out : b₃ ∈ ({x, y} : Set (Fin n))ᶜ)
    (i : Fin (k - 3))
    (htouch : ∀ b ∈ ({b₁, b₂, b₃} : Finset (Fin n)), ∀ j : Fin (k - 3), j ≠ i →
      ∃ w : Fin n, ∃ huw : G.Adj u w, part ⟨w, huw⟩ = j ∧ G.Adj b w)
    (h12 : G.Adj b₁ b₂) (h13 : G.Adj b₁ b₃) (h23 : G.Adj b₂ b₃) :
    False := by
  obtain ⟨c⟩ := hdbl hxy
  obtain ⟨cu, σ, hσ_inj, hσ_ne, _, hc_part⟩ :=
    forced_colors_from_unique_col hk G huniq hxu hyu hnux hnuy c
  have hrange := image_sigma_eq_erase hk cu σ hσ_inj hσ_ne
  have htwo : ∀ (b : Fin n) (hb : b ∈ ({x, y} : Set (Fin n))ᶜ), b ∈ ({b₁, b₂, b₃} : Finset (Fin n)) →
      c ⟨b, hb⟩ = cu ∨ c ⟨b, hb⟩ = σ i := by
    intro b hb hmem
    by_contra hneither
    push Not at hneither
    have hmem_im : c ⟨b, hb⟩ ∈ Finset.univ.image σ := by
      rw [hrange]; exact Finset.mem_erase.mpr ⟨hneither.1, Finset.mem_univ _⟩
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem_im
    have hji : j ≠ i := fun h => hneither.2 (hj.symm.trans (congrArg σ h))
    obtain ⟨w, huw, hpw, hbw⟩ := htouch b hmem j hji
    have hcw := hc_part w huw
    rw [hpw, hj] at hcw
    exact c.valid (show (G.induce ({x, y} : Set (Fin n))ᶜ).Adj ⟨b, hb⟩ ⟨w, by
      intro hwx; rcases hwx with rfl | rfl; exact hnux huw; exact hnuy huw⟩ from hbw) hcw.symm
  have c12 : c ⟨b₁, hb₁_out⟩ ≠ c ⟨b₂, hb₂_out⟩ :=
    c.valid (show (G.induce ({x, y} : Set (Fin n))ᶜ).Adj ⟨b₁, hb₁_out⟩ ⟨b₂, hb₂_out⟩ from h12)
  have c13 : c ⟨b₁, hb₁_out⟩ ≠ c ⟨b₃, hb₃_out⟩ :=
    c.valid (show (G.induce ({x, y} : Set (Fin n))ᶜ).Adj ⟨b₁, hb₁_out⟩ ⟨b₃, hb₃_out⟩ from h13)
  have c23 : c ⟨b₂, hb₂_out⟩ ≠ c ⟨b₃, hb₃_out⟩ :=
    c.valid (show (G.induce ({x, y} : Set (Fin n))ᶜ).Adj ⟨b₂, hb₂_out⟩ ⟨b₃, hb₃_out⟩ from h23)
  rcases htwo b₁ hb₁_out (by simp) with h1 | h1 <;>
  rcases htwo b₂ hb₂_out (by simp) with h2 | h2 <;>
  rcases htwo b₃ hb₃_out (by simp) with h3 | h3 <;>
  exact absurd (by simp_all) (by tauto)

/-- **Theorem 5 (`O_nonempty_of_unique_col`)**:
For ALL `k ≥ 5` and ALL `n ∈ ℕ`, if `G` is a `k`-chromatic double-critical graph (`¬ G.Colorable (k - 1)`),
`u` has uniquely `(k - 3)`-colorable neighborhood `H = G[N(u)]` with partition `part`, and `B = V \ N[u]`
satisfies `δ(G[B]) ≥ 3` and `|B| ≥ 5`, then there MUST exist a vertex `o ∈ B` missing at least **two**
color classes of `H` (`O ≠ ∅`)! -/
theorem O_nonempty_of_unique_col {n k : ℕ} (hk : 5 ≤ k) (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (k - 1))
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable (k - 2))
    {u : Fin n}
    {part : {z : Fin n // G.Adj u z} → Fin (k - 3)}
    (hpart_prop : ∀ x y : {z : Fin n // G.Adj u z}, G.Adj x.1 y.1 → part x ≠ part y)
    (huniq : UniqueNbrColorable G u part)
    (hdegB : ∀ a : Fin n, a ≠ u → ¬ G.Adj u a →
      3 ≤ (Finset.univ.filter (fun b : Fin n => b ≠ u ∧ ¬ G.Adj u b ∧ G.Adj a b)).card)
    (hcardB : 5 ≤ (Finset.univ.filter (fun b : Fin n => b ≠ u ∧ ¬ G.Adj u b)).card) :
    ∃ o : Fin n, o ≠ u ∧ ¬ G.Adj u o ∧
      ∃ i j : Fin (k - 3), i ≠ j ∧
        (∀ w : Fin n, ∀ huw : G.Adj u w, part ⟨w, huw⟩ = i → ¬ G.Adj o w) ∧
        (∀ w : Fin n, ∀ huw : G.Adj u w, part ⟨w, huw⟩ = j → ¬ G.Adj o w) := by
  by_contra hnoO
  push Not at hnoO
  have hhit_other : ∀ (b : Fin n), b ≠ u → ¬ G.Adj u b → ∀ (i j : Fin (k - 3)), j ≠ i →
      (∀ w : Fin n, ∀ huw : G.Adj u w, part ⟨w, huw⟩ = i → ¬ G.Adj b w) →
      ∃ w : Fin n, ∃ huw : G.Adj u w, part ⟨w, huw⟩ = j ∧ G.Adj b w :=
    fun b hbu hnub i j hji hmissi => hnoO b hbu hnub i j hji.symm hmissi
  -- Step 1: Every `B_i` is an independent set!
  have hBi_ind : ∀ (i : Fin (k - 3)) (b₁ b₂ : Fin n),
      b₁ ≠ u → ¬ G.Adj u b₁ → b₂ ≠ u → ¬ G.Adj u b₂ →
      (∀ w : Fin n, ∀ huw : G.Adj u w, part ⟨w, huw⟩ = i → ¬ G.Adj b₁ w) →
      (∀ w : Fin n, ∀ huw : G.Adj u w, part ⟨w, huw⟩ = i → ¬ G.Adj b₂ w) →
      ¬ G.Adj b₁ b₂ := by
    intro i b₁ b₂ hb₁u hnub₁ hb₂u hnub₂ hmiss₁ hmiss₂ hb12
    obtain ⟨b₃, hb₃u, hnub₃, hb13, hb23, hmiss₃⟩ :=
      Bi_edge_common_nbr_misses_same_part hk G hnot hdbl huniq hb₁u hb₂u hnub₁ hnub₂ hb12 i hmiss₁
    by_cases hedge : ∃ x y : Fin n,
        x ≠ u ∧ ¬ G.Adj u x ∧ x ≠ b₁ ∧ x ≠ b₂ ∧ x ≠ b₃ ∧
        y ≠ u ∧ ¬ G.Adj u y ∧ y ≠ b₁ ∧ y ≠ b₂ ∧ y ≠ b₃ ∧ G.Adj x y
    · obtain ⟨x, y, hxu, hnux, hx1, hx2, hx3, hyu, hnuy, hy1, hy2, hy3, hxy⟩ := hedge
      have htouch : ∀ b ∈ ({b₁, b₂, b₃} : Finset (Fin n)), ∀ j : Fin (k - 3), j ≠ i →
          ∃ w : Fin n, ∃ huw : G.Adj u w, part ⟨w, huw⟩ = j ∧ G.Adj b w := by
        intro b hb j hji
        simp only [Finset.mem_insert, Finset.mem_singleton] at hb
        rcases hb with hb | hb | hb
        · rw [hb]; exact hhit_other b₁ hb₁u hnub₁ i j hji hmiss₁
        · rw [hb]; exact hhit_other b₂ hb₂u hnub₂ i j hji hmiss₂
        · rw [hb]; exact hhit_other b₃ hb₃u hnub₃ i j hji hmiss₃
      exact no_triangle_in_Bi_of_edge_outside hk G hdbl huniq hxu hyu hnux hnuy hxy
        (by simp [hx1.symm, hy1.symm]) (by simp [hx2.symm, hy2.symm]) (by simp [hx3.symm, hy3.symm])
        i htouch hb12 hb13 hb23
    · push Not at hedge
      let B : Finset (Fin n) := Finset.univ.filter (fun b : Fin n => b ≠ u ∧ ¬ G.Adj u b)
      let T : Finset (Fin n) := {b₁, b₂, b₃}
      let R : Finset (Fin n) := B \ T
      have hcardR : 2 ≤ R.card := by
        have hB5 : 5 ≤ B.card := hcardB
        have hT : T.card ≤ 3 := by
          calc T.card = (insert b₁ ({b₂, b₃} : Finset (Fin n))).card := rfl
            _ ≤ ({b₂, b₃} : Finset (Fin n)).card + 1 := Finset.card_insert_le _ _
            _ ≤ 2 + 1 := Nat.add_le_add_right Finset.card_le_two 1
            _ = 3 := rfl
        have hle := Finset.card_sdiff_add_card_inter B T
        have hR_eq : R.card = (B \ T).card := rfl
        have hint : (B ∩ T).card ≤ T.card := Finset.card_le_card Finset.inter_subset_right
        omega
      have hR_adj_all : ∀ w ∈ R, G.Adj w b₁ ∧ G.Adj w b₂ ∧ G.Adj w b₃ := by
        intro w hwR
        have hwB := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hwR).1).2
        have hwT := (Finset.mem_sdiff.mp hwR).2
        have hw1 : w ≠ b₁ := fun h => hwT (by simp [T, h])
        have hw2 : w ≠ b₂ := fun h => hwT (by simp [T, h])
        have hw3 : w ≠ b₃ := fun h => hwT (by simp [T, h])
        let Nw := Finset.univ.filter (fun b : Fin n => b ≠ u ∧ ¬ G.Adj u b ∧ G.Adj w b)
        have hsub : Nw ⊆ T := by
          intro z hz
          have hz' := (Finset.mem_filter.mp hz).2
          by_contra hzT
          have hz1 : z ≠ b₁ := fun h => hzT (by simp [T, h])
          have hz2 : z ≠ b₂ := fun h => hzT (by simp [T, h])
          have hz3 : z ≠ b₃ := fun h => hzT (by simp [T, h])
          exact hedge w z hwB.1 hwB.2 hw1 hw2 hw3 hz'.1 hz'.2.1 hz1 hz2 hz3 hz'.2.2
        have hcard_Nw : 3 ≤ Nw.card := hdegB w hwB.1 hwB.2
        have hT_card : T.card ≤ 3 := by
          calc T.card = (insert b₁ ({b₂, b₃} : Finset (Fin n))).card := rfl
            _ ≤ ({b₂, b₃} : Finset (Fin n)).card + 1 := Finset.card_insert_le _ _
            _ ≤ 2 + 1 := Nat.add_le_add_right Finset.card_le_two 1
            _ = 3 := rfl
        have heq : Nw = T := Finset.eq_of_subset_of_card_le hsub (by omega)
        have h1 : b₁ ∈ Nw := by rw [heq]; simp [T]
        have h2 : b₂ ∈ Nw := by rw [heq]; simp [T]
        have h3 : b₃ ∈ Nw := by rw [heq]; simp [T]
        exact ⟨(Finset.mem_filter.mp h1).2.2.2, (Finset.mem_filter.mp h2).2.2.2, (Finset.mem_filter.mp h3).2.2.2⟩
      have hR_miss : ∀ w ∈ R, ∃ j : Fin (k - 3), j ≠ i ∧
          ∀ z : Fin n, ∀ huz : G.Adj u z, part ⟨z, huz⟩ = j → ¬ G.Adj w z := by
        intro w hwR
        have hother_non : (R.erase w).Nonempty := by
          have hc : 1 ≤ (R.erase w).card := by rw [Finset.card_erase_of_mem hwR]; omega
          exact Finset.card_pos.mp (by omega)
        obtain ⟨w', hw'er⟩ := hother_non
        have hw'ne : w' ≠ w := (Finset.mem_erase.mp hw'er).1
        have hw'R : w' ∈ R := (Finset.mem_erase.mp hw'er).2
        have hw'B := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hw'R).1).2
        have hw'T := (Finset.mem_sdiff.mp hw'R).2
        have hwT := (Finset.mem_sdiff.mp hwR).2
        have hw'b1 : G.Adj w' b₁ := (hR_adj_all w' hw'R).1
        obtain ⟨c⟩ := hdbl hw'b1
        obtain ⟨cu, σ, hσ_inj, hσ_ne, _, hc_part⟩ :=
          forced_colors_from_unique_col hk G huniq hw'B.1 hb₁u hw'B.2 hnub₁ c
        have hrange := image_sigma_eq_erase hk cu σ hσ_inj hσ_ne
        have hb₂_in : b₂ ∈ ({w', b₁} : Set (Fin n))ᶜ := by
          simp [show b₂ ≠ w' from fun h => hw'T (by simp [T, h]), hb12.ne.symm]
        have hb₃_in : b₃ ∈ ({w', b₁} : Set (Fin n))ᶜ := by
          simp [show b₃ ≠ w' from fun h => hw'T (by simp [T, h]), hb13.ne.symm]
        have hw_in : w ∈ ({w', b₁} : Set (Fin n))ᶜ := by
          simp [hw'ne.symm, show w ≠ b₁ from fun h => hwT (by simp [T, h])]
        have htwo_b : ∀ (b : Fin n) (hb : b ∈ ({w', b₁} : Set (Fin n))ᶜ),
            b ≠ u → ¬ G.Adj u b →
            (∀ z : Fin n, ∀ huz : G.Adj u z, part ⟨z, huz⟩ = i → ¬ G.Adj b z) →
            c ⟨b, hb⟩ = cu ∨ c ⟨b, hb⟩ = σ i := by
          intro b hb hbu hnub hmissb
          by_contra hneither
          push Not at hneither
          have hmem : c ⟨b, hb⟩ ∈ Finset.univ.image σ := by
            rw [hrange]; exact Finset.mem_erase.mpr ⟨hneither.1, Finset.mem_univ _⟩
          obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem
          have hji : j ≠ i := fun h => hneither.2 (hj.symm.trans (congrArg σ h))
          obtain ⟨z, huz, hpz, hbz⟩ := hhit_other b hbu hnub i j hji hmissb
          have hcz := hc_part z huz
          rw [hpz, hj] at hcz
          exact c.valid (show (G.induce ({w', b₁} : Set (Fin n))ᶜ).Adj ⟨b, hb⟩ ⟨z, by
            intro hzx; rcases hzx with rfl | rfl; exact hw'B.2 huz; exact hnub₁ huz⟩ from hbz) hcz.symm
        have h2c := htwo_b b₂ hb₂_in hb₂u hnub₂ hmiss₂
        have h3c := htwo_b b₃ hb₃_in hb₃u hnub₃ hmiss₃
        have hc23 : c ⟨b₂, hb₂_in⟩ ≠ c ⟨b₃, hb₃_in⟩ :=
          c.valid (show (G.induce ({w', b₁} : Set (Fin n))ᶜ).Adj ⟨b₂, hb₂_in⟩ ⟨b₃, hb₃_in⟩ from hb23)
        have hcw2 : c ⟨w, hw_in⟩ ≠ c ⟨b₂, hb₂_in⟩ :=
          c.valid (show (G.induce ({w', b₁} : Set (Fin n))ᶜ).Adj ⟨w, hw_in⟩ ⟨b₂, hb₂_in⟩ from (hR_adj_all w hwR).2.1)
        have hcw3 : c ⟨w, hw_in⟩ ≠ c ⟨b₃, hb₃_in⟩ :=
          c.valid (show (G.induce ({w', b₁} : Set (Fin n))ᶜ).Adj ⟨w, hw_in⟩ ⟨b₃, hb₃_in⟩ from (hR_adj_all w hwR).2.2)
        have hcw_ne_cu : c ⟨w, hw_in⟩ ≠ cu := by
          rcases h2c with h2 | h2 <;> rcases h3c with h3 | h3
          · exact absurd (h2.trans h3.symm) hc23
          · exact fun h => hcw2 (h.trans h2.symm)
          · exact fun h => hcw3 (h.trans h3.symm)
          · exact absurd (h2.trans h3.symm) hc23
        have hcw_ne_si : c ⟨w, hw_in⟩ ≠ σ i := by
          rcases h2c with h2 | h2 <;> rcases h3c with h3 | h3
          · exact absurd (h2.trans h3.symm) hc23
          · exact fun h => hcw3 (h.trans h3.symm)
          · exact fun h => hcw2 (h.trans h2.symm)
          · exact absurd (h2.trans h3.symm) hc23
        have hmem_w : c ⟨w, hw_in⟩ ∈ Finset.univ.image σ := by
          rw [hrange]; exact Finset.mem_erase.mpr ⟨hcw_ne_cu, Finset.mem_univ _⟩
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hmem_w
        have hji : j ≠ i := fun h => hcw_ne_si (hj.symm.trans (congrArg σ h))
        refine ⟨j, hji, fun z huz hpz hwz => ?_⟩
        have hcz := hc_part z huz
        rw [hpz, hj] at hcz
        exact c.valid (show (G.induce ({w', b₁} : Set (Fin n))ᶜ).Adj ⟨w, hw_in⟩ ⟨z, by
          intro hzx; rcases hzx with rfl | rfl; exact hw'B.2 huz; exact hnub₁ huz⟩ from hwz) hcz.symm
      -- Construct a proper `(k - 1)`-coloring of `G`!
      apply hnot
      let d : Fin n → Fin (k - 1) := fun v =>
        if hv : G.Adj u v then ⟨(part ⟨v, hv⟩).val, by omega⟩
        else if v = u then ⟨k - 3, by omega⟩
        else if v = b₁ then ⟨i.val, by omega⟩
        else if v = b₂ then ⟨k - 3, by omega⟩
        else if v = b₃ then ⟨k - 2, by omega⟩
        else if hvR : v ∈ R then ⟨(Classical.choose (hR_miss v hvR)).val, by omega⟩
        else ⟨k - 2, by omega⟩
      have hnot_else : ∀ v : Fin n, ¬ G.Adj u v → v ≠ u → v ≠ b₁ → v ≠ b₂ → v ≠ b₃ → v ∈ R := by
        intro v hnuv hvu hv1 hv2 hv3
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvu, hnuv⟩,
          by simp [T, hv1, hv2, hv3]⟩
      refine ⟨Coloring.mk d ?_⟩
      intro p q hpq
      by_cases hpu : G.Adj u p
      · by_cases hqu : G.Adj u q
        · dsimp only [d]; rw [dif_pos hpu, dif_pos hqu]
          intro he; have hv := congrArg Fin.val he; dsimp at hv
          exact hpart_prop ⟨p, hpu⟩ ⟨q, hqu⟩ hpq (Fin.ext hv)
        · by_cases hqeq : q = u
          · dsimp only [d]; rw [dif_pos hpu, dif_neg hqu, if_pos hqeq]
            intro he; have := congrArg Fin.val he; dsimp at this; have := (part ⟨p, hpu⟩).isLt; omega
          · by_cases hq1 : q = b₁
            · subst hq1; dsimp only [d]; rw [dif_pos hpu, dif_neg hqu, if_neg hqeq, if_pos rfl]
              intro he; have hv := congrArg Fin.val he; dsimp at hv
              exact hmiss₁ p hpu (Fin.ext hv) hpq.symm
            · by_cases hq2 : q = b₂
              · dsimp only [d]; rw [dif_pos hpu, dif_neg hqu, if_neg hqeq, if_neg hq1, if_pos hq2]
                intro he; have := congrArg Fin.val he; dsimp at this; have := (part ⟨p, hpu⟩).isLt; omega
              · by_cases hq3 : q = b₃
                · dsimp only [d]; rw [dif_pos hpu, dif_neg hqu, if_neg hqeq, if_neg hq1, if_neg hq2, if_pos hq3]
                  intro he; have := congrArg Fin.val he; dsimp at this; have := (part ⟨p, hpu⟩).isLt; omega
                · have hqR := hnot_else q hqu hqeq hq1 hq2 hq3
                  dsimp only [d]
                  rw [dif_pos hpu, dif_neg hqu, if_neg hqeq, if_neg hq1, if_neg hq2, if_neg hq3, dif_pos hqR]
                  intro he; have hv := congrArg Fin.val he; dsimp at hv
                  exact (Classical.choose_spec (hR_miss q hqR)).2 p hpu (Fin.ext hv) hpq.symm
      · by_cases hpeq : p = u
        · subst hpeq
          dsimp only [d]; rw [dif_neg hpu, if_pos rfl, dif_pos hpq]
          intro he; have := congrArg Fin.val he; dsimp at this; have := (part ⟨q, hpq⟩).isLt; omega
        · by_cases hqu : G.Adj u q
          · by_cases hp1 : p = b₁
            · subst hp1; dsimp only [d]; rw [dif_neg hpu, if_neg hpeq, if_pos rfl, dif_pos hqu]
              intro he; have hv := congrArg Fin.val he; dsimp at hv
              exact hmiss₁ q hqu (Fin.ext hv).symm hpq
            · by_cases hp2 : p = b₂
              · dsimp only [d]; rw [dif_neg hpu, if_neg hpeq, if_neg hp1, if_pos hp2, dif_pos hqu]
                intro he; have := congrArg Fin.val he; dsimp at this; have := (part ⟨q, hqu⟩).isLt; omega
              · by_cases hp3 : p = b₃
                · dsimp only [d]; rw [dif_neg hpu, if_neg hpeq, if_neg hp1, if_neg hp2, if_pos hp3, dif_pos hqu]
                  intro he; have := congrArg Fin.val he; dsimp at this; have := (part ⟨q, hqu⟩).isLt; omega
                · have hpR := hnot_else p hpu hpeq hp1 hp2 hp3
                  dsimp only [d]
                  rw [dif_neg hpu, if_neg hpeq, if_neg hp1, if_neg hp2, if_neg hp3, dif_pos hpR, dif_pos hqu]
                  intro he; have hv := congrArg Fin.val he; dsimp at hv
                  exact (Classical.choose_spec (hR_miss p hpR)).2 q hqu (Fin.ext hv).symm hpq
          · by_cases hqeq : q = u
            · subst hqeq; exact absurd hpq.symm hpu
            · by_cases hp1 : p = b₁
              · by_cases hq1 : q = b₁
                · exact absurd (hp1.trans hq1.symm) hpq.ne
                · by_cases hq2 : q = b₂
                  · dsimp only [d]; rw [dif_neg hpu, if_neg hpeq, if_pos hp1, dif_neg hqu, if_neg hqeq, if_neg hq1, if_pos hq2]
                    intro he; have := congrArg Fin.val he; dsimp at this; have := i.isLt; omega
                  · by_cases hq3 : q = b₃
                    · dsimp only [d]; rw [dif_neg hpu, if_neg hpeq, if_pos hp1, dif_neg hqu, if_neg hqeq, if_neg hq1, if_neg hq2, if_pos hq3]
                      intro he; have := congrArg Fin.val he; dsimp at this; have := i.isLt; omega
                    · have hqR := hnot_else q hqu hqeq hq1 hq2 hq3
                      dsimp only [d]
                      rw [dif_neg hpu, if_neg hpeq, if_pos hp1, dif_neg hqu, if_neg hqeq, if_neg hq1, if_neg hq2, if_neg hq3, dif_pos hqR]
                      intro he; have hv := congrArg Fin.val he; dsimp at hv
                      exact (Classical.choose_spec (hR_miss q hqR)).1 (Fin.ext hv).symm
              · by_cases hp2 : p = b₂
                · by_cases hq1 : q = b₁
                  · dsimp only [d]; rw [dif_neg hpu, if_neg hpeq, if_neg hp1, if_pos hp2, dif_neg hqu, if_neg hqeq, if_pos hq1]
                    intro he; have := congrArg Fin.val he; dsimp at this; have := i.isLt; omega
                  · by_cases hq2 : q = b₂
                    · exact absurd (hp2.trans hq2.symm) hpq.ne
                    · by_cases hq3 : q = b₃
                      · dsimp only [d]; rw [dif_neg hpu, if_neg hpeq, if_neg hp1, if_pos hp2, dif_neg hqu, if_neg hqeq, if_neg hq1, if_neg hq2, if_pos hq3]
                        intro he; have := congrArg Fin.val he; dsimp at this; omega
                      · have hqR := hnot_else q hqu hqeq hq1 hq2 hq3
                        dsimp only [d]
                        rw [dif_neg hpu, if_neg hpeq, if_neg hp1, if_pos hp2, dif_neg hqu, if_neg hqeq, if_neg hq1, if_neg hq2, if_neg hq3, dif_pos hqR]
                        intro he; have := congrArg Fin.val he; dsimp at this
                        have := (Classical.choose (hR_miss q hqR)).isLt; omega
                · by_cases hp3 : p = b₃
                  · by_cases hq1 : q = b₁
                    · dsimp only [d]; rw [dif_neg hpu, if_neg hpeq, if_neg hp1, if_neg hp2, if_pos hp3, dif_neg hqu, if_neg hqeq, if_pos hq1]
                      intro he; have := congrArg Fin.val he; dsimp at this; have := i.isLt; omega
                    · by_cases hq2 : q = b₂
                      · dsimp only [d]; rw [dif_neg hpu, if_neg hpeq, if_neg hp1, if_neg hp2, if_pos hp3, dif_neg hqu, if_neg hqeq, if_neg hq1, if_pos hq2]
                        intro he; have := congrArg Fin.val he; dsimp at this; omega
                      · by_cases hq3 : q = b₃
                        · exact absurd (hp3.trans hq3.symm) hpq.ne
                        · have hqR := hnot_else q hqu hqeq hq1 hq2 hq3
                          dsimp only [d]
                          rw [dif_neg hpu, if_neg hpeq, if_neg hp1, if_neg hp2, if_pos hp3, dif_neg hqu, if_neg hqeq, if_neg hq1, if_neg hq2, if_neg hq3, dif_pos hqR]
                          intro he; have := congrArg Fin.val he; dsimp at this
                          have := (Classical.choose (hR_miss q hqR)).isLt; omega
                  · have hpR := hnot_else p hpu hpeq hp1 hp2 hp3
                    by_cases hq1 : q = b₁
                    · dsimp only [d]
                      rw [dif_neg hpu, if_neg hpeq, if_neg hp1, if_neg hp2, if_neg hp3, dif_pos hpR, dif_neg hqu, if_neg hqeq, if_pos hq1]
                      intro he; have hv := congrArg Fin.val he; dsimp at hv
                      exact (Classical.choose_spec (hR_miss p hpR)).1 (Fin.ext hv)
                    · by_cases hq2 : q = b₂
                      · dsimp only [d]
                        rw [dif_neg hpu, if_neg hpeq, if_neg hp1, if_neg hp2, if_neg hp3, dif_pos hpR, dif_neg hqu, if_neg hqeq, if_neg hq1, if_pos hq2]
                        intro he; have := congrArg Fin.val he; dsimp at this
                        have := (Classical.choose (hR_miss p hpR)).isLt; omega
                      · by_cases hq3 : q = b₃
                        · dsimp only [d]
                          rw [dif_neg hpu, if_neg hpeq, if_neg hp1, if_neg hp2, if_neg hp3, dif_pos hpR, dif_neg hqu, if_neg hqeq, if_neg hq1, if_neg hq2, if_pos hq3]
                          intro he; have := congrArg Fin.val he; dsimp at this
                          have := (Classical.choose (hR_miss p hpR)).isLt; omega
                        · exact absurd hpq (hedge p q hpeq hpu hp1 hp2 hp3 hqeq hqu hq1 hq2 hq3)
  -- Step 2: Every `B_i` and `S` is an independent set, giving a `(k - 2)`-coloring (hence `(k - 1)`-coloring)!
  apply hnot
  let d : Fin n → Fin (k - 1) := fun v =>
    if hv : G.Adj u v then ⟨(part ⟨v, hv⟩).val, by omega⟩
    else if v = u then ⟨k - 3, by omega⟩
    else if hm : ∃ i : Fin (k - 3), ∀ w : Fin n, ∀ huw : G.Adj u w, part ⟨w, huw⟩ = i → ¬ G.Adj v w then
      ⟨(Classical.choose hm).val, by omega⟩
    else ⟨k - 3, by omega⟩
  refine ⟨Coloring.mk d ?_⟩
  intro p q hpq
  by_cases hpu : G.Adj u p
  · by_cases hqu : G.Adj u q
    · dsimp only [d]; rw [dif_pos hpu, dif_pos hqu]
      intro he; have hv := congrArg Fin.val he; dsimp at hv
      exact hpart_prop ⟨p, hpu⟩ ⟨q, hqu⟩ hpq (Fin.ext hv)
    · by_cases hqeq : q = u
      · dsimp only [d]; rw [dif_pos hpu, dif_neg hqu, if_pos hqeq]
        intro he; have := congrArg Fin.val he; dsimp at this; have := (part ⟨p, hpu⟩).isLt; omega
      · by_cases hqm : ∃ i : Fin (k - 3), ∀ w : Fin n, ∀ huw : G.Adj u w, part ⟨w, huw⟩ = i → ¬ G.Adj q w
        · dsimp only [d]; rw [dif_pos hpu, dif_neg hqu, if_neg hqeq, dif_pos hqm]
          intro he; have hv := congrArg Fin.val he; dsimp at hv
          exact Classical.choose_spec hqm p hpu (Fin.ext hv) hpq.symm
        · dsimp only [d]; rw [dif_pos hpu, dif_neg hqu, if_neg hqeq, dif_neg hqm]
          intro he; have := congrArg Fin.val he; dsimp at this; have := (part ⟨p, hpu⟩).isLt; omega
  · by_cases hpeq : p = u
    · subst hpeq
      dsimp only [d]; rw [dif_neg hpu, if_pos rfl, dif_pos hpq]
      intro he; have := congrArg Fin.val he; dsimp at this; have := (part ⟨q, hpq⟩).isLt; omega
    · by_cases hqu : G.Adj u q
      · by_cases hpm : ∃ i : Fin (k - 3), ∀ w : Fin n, ∀ huw : G.Adj u w, part ⟨w, huw⟩ = i → ¬ G.Adj p w
        · dsimp only [d]; rw [dif_neg hpu, if_neg hpeq, dif_pos hpm, dif_pos hqu]
          intro he; have hv := congrArg Fin.val he; dsimp at hv
          exact Classical.choose_spec hpm q hqu (Fin.ext hv).symm hpq
        · dsimp only [d]; rw [dif_neg hpu, if_neg hpeq, dif_neg hpm, dif_pos hqu]
          intro he; have := congrArg Fin.val he; dsimp at this; have := (part ⟨q, hqu⟩).isLt; omega
      · by_cases hqeq : q = u
        · subst hqeq; exact absurd hpq.symm hpu
        · by_cases hpm : ∃ i : Fin (k - 3), ∀ w : Fin n, ∀ huw : G.Adj u w, part ⟨w, huw⟩ = i → ¬ G.Adj p w
          · by_cases hqm : ∃ i : Fin (k - 3), ∀ w : Fin n, ∀ huw : G.Adj u w, part ⟨w, huw⟩ = i → ¬ G.Adj q w
            · dsimp only [d]; rw [dif_neg hpu, if_neg hpeq, dif_pos hpm, dif_neg hqu, if_neg hqeq, dif_pos hqm]
              intro he; have hv := congrArg Fin.val he; dsimp at hv
              have hi_eq : Classical.choose hpm = Classical.choose hqm := Fin.ext hv
              have hq_miss := Classical.choose_spec hqm
              rw [← hi_eq] at hq_miss
              exact hBi_ind (Classical.choose hpm) p q hpeq hpu hqeq hqu (Classical.choose_spec hpm) hq_miss hpq
            · dsimp only [d]; rw [dif_neg hpu, if_neg hpeq, dif_pos hpm, dif_neg hqu, if_neg hqeq, dif_neg hqm]
              intro he; have := congrArg Fin.val he; dsimp at this; have := (Classical.choose hpm).isLt; omega
          · by_cases hqm : ∃ i : Fin (k - 3), ∀ w : Fin n, ∀ huw : G.Adj u w, part ⟨w, huw⟩ = i → ¬ G.Adj q w
            · dsimp only [d]; rw [dif_neg hpu, if_neg hpeq, dif_neg hpm, dif_neg hqu, if_neg hqeq, dif_pos hqm]
              intro he; have := congrArg Fin.val he; dsimp at this; have := (Classical.choose hqm).isLt; omega
            · push Not at hpm hqm
              exact absurd hpq (rainbow_outside_is_independent hk G hdbl huniq hdegB hpeq hqeq hpu hqu hpm hqm)

end Erdos628UniqueColOutsideGeneralK
