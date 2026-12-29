import Mathlib

-- Standalone structural theorem for non-apex k = 6 double-critical graphs:
-- Whenever u is a vertex whose neighborhood H = G[N(u)] has a UNIQUE 3-coloring (P_0, P_1, P_2)
-- up to color permutation — true for BOTH surviving deg(u) = 8 graphs (m = 1, m = 2) and for
-- 57 of 67 unique deg(u) = 9 graphs! — every 4-coloring of G - {x, y} (for any edge xy inside
-- B = V \ N[u]) completely freezes the colors on B:
--   1. Every vertex in S = {b ∈ B : N_H(b) meets all three parts} receives the color of u (say 3).
--   2. Every vertex in B_i = {b ∈ B : N_H(b) misses only P_i} receives a color in {i, 3}.
--   3. Consequently, if δ(B) ≥ 3, S is an INDEPENDENT SET in G!
--   4. Every edge b₁b₂ inside B_i has a common neighbor z ∈ B \ (S ∪ B_j ∪ B_k) = B_i ∪ O!
--   5. If B \ {t₁, t₂, t₃} contains an edge, then {t₁, t₂, t₃} cannot be a triangle inside B_i
--      (so when combined with (4), edges inside B_i force common neighbors in O = {deg_H ≤ 3})!

namespace Erdos628Unique3ColOutside

open SimpleGraph
open scoped Classical

/-- Common color property for `k = 6` (`4`-colorings of `G - u - v`). -/
theorem common_color_in_every_4col {n : ℕ} (G : SimpleGraph (Fin n))
    (hnot5 : ¬ G.Colorable 5)
    {u v : Fin n} (huv : G.Adj u v)
    (c : (G.induce ({u, v} : Set (Fin n))ᶜ).Coloring (Fin 4))
    (col : Fin 4) :
    ∃ z : Fin n, ∃ (hz : z ∈ ({u, v} : Set (Fin n))ᶜ),
      G.Adj u z ∧ G.Adj v z ∧ c ⟨z, hz⟩ = col := by
  by_contra hno
  push Not at hno
  apply hnot5
  let dFun : Fin n → Fin 5 := fun x =>
    if hx : x ∈ ({u, v} : Set (Fin n))ᶜ then
      if c ⟨x, hx⟩ = col ∧ G.Adj u x then ⟨4, by omega⟩ else ⟨(c ⟨x, hx⟩).val, by omega⟩
    else if x = u then ⟨col.val, by omega⟩ else ⟨4, by omega⟩
  have hd_u : dFun u = ⟨col.val, by omega⟩ := by simp [dFun]
  have hd_v : dFun v = ⟨4, by omega⟩ := by
    have hvnot : v ∉ ({u, v} : Set (Fin n))ᶜ := by simp
    dsimp only [dFun]; rw [dif_neg hvnot, if_neg huv.ne.symm]
  have hd_mem : ∀ (x : Fin n) (hx : x ∈ ({u, v} : Set (Fin n))ᶜ),
      dFun x = if c ⟨x, hx⟩ = col ∧ G.Adj u x then ⟨4, by omega⟩ else ⟨(c ⟨x, hx⟩).val, by omega⟩ := by
    intro x hx; dsimp only [dFun]; rw [dif_pos hx]
  have hu_prop : ∀ x : Fin n, G.Adj u x → dFun u ≠ dFun x := by
    intro x hux
    rw [hd_u]
    by_cases hxv : x = v
    · subst hxv; rw [hd_v]; intro he; have := congrArg Fin.val he; dsimp at this; omega
    · have hx : x ∈ ({u, v} : Set (Fin n))ᶜ := by simp [hux.ne.symm, hxv]
      rw [hd_mem x hx]
      split_ifs with hcond
      · intro he; have := congrArg Fin.val he; dsimp at this; omega
      · intro he; have := congrArg Fin.val he; dsimp at this
        exact hcond ⟨Fin.ext this.symm, hux⟩
  have hv_prop : ∀ x : Fin n, G.Adj v x → dFun v ≠ dFun x := by
    intro x hvx
    rw [hd_v]
    by_cases hxu : x = u
    · subst hxu; rw [hd_u]; intro he; have := congrArg Fin.val he; dsimp at this; omega
    · have hx : x ∈ ({u, v} : Set (Fin n))ᶜ := by simp [hxu, hvx.ne.symm]
      rw [hd_mem x hx]
      have hnotc : ¬ (c ⟨x, hx⟩ = col ∧ G.Adj u x) := fun ⟨hca, hux⟩ => hno x hx hux hvx hca
      rw [if_neg hnotc]
      intro he; have := congrArg Fin.val he; dsimp at this; omega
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
  · exact absurd (hpR.1.trans hqR.1.symm) (c.valid (show (G.induce ({u, v} : Set (Fin n))ᶜ).Adj ⟨p, hp⟩ ⟨q, hq⟩ from hpq))
  · intro he; have := congrArg Fin.val he; dsimp at this; omega
  · intro he; have := congrArg Fin.val he; dsimp at this; omega
  · intro he; have := congrArg Fin.val he; dsimp at this
    exact c.valid (show (G.induce ({u, v} : Set (Fin n))ᶜ).Adj ⟨p, hp⟩ ⟨q, hq⟩ from hpq) (Fin.ext this)

/-- A vertex `u` whose neighborhood `G[N(u)]` is uniquely `3`-colorable with color classes
`part : {z : Fin n // G.Adj u z} → Fin 3`: every proper `3`-coloring of `G[N(u)]` factors
through `part` via a permutation (in fact, injective map) `π : Fin 3 → Fin 3`. -/
def UniqueThreeColorable {n : ℕ} (G : SimpleGraph (Fin n)) (u : Fin n)
    (part : {z : Fin n // G.Adj u z} → Fin 3) : Prop :=
  ∀ c : (G.induce {z : Fin n | G.Adj u z}).Coloring (Fin 3),
    ∃ π : Fin 3 → Fin 3, Function.Injective π ∧ ∀ z, c z = π (part z)

/-- Helper: drop one forbidden color from `Fin 4` to obtain `Fin 3`. -/
private def dropColor3 (a x : Fin 4) (h : x ≠ a) : Fin 3 :=
  if hlt : x.val < a.val then ⟨x.val, by omega⟩
  else ⟨x.val - 1, by
    have hne : x.val ≠ a.val := fun he => h (Fin.ext he)
    omega⟩

private lemma dropColor3_ne {a x y : Fin 4} (hx : x ≠ a) (hy : y ≠ a) (hxy : x ≠ y) :
    dropColor3 a x hx ≠ dropColor3 a y hy := by
  have hvxy : x.val ≠ y.val := fun h => hxy (Fin.ext h)
  have hvxa : x.val ≠ a.val := fun h => hx (Fin.ext h)
  have hvya : y.val ≠ a.val := fun h => hy (Fin.ext h)
  intro he
  have hval := congrArg Fin.val he
  by_cases hxlt : x.val < a.val <;> by_cases hylt : y.val < a.val <;>
    simp [dropColor3, hxlt, hylt] at hval <;> omega

/-- Given any edge `xy` in `B = V \ N[u]` and any `4`-coloring `c` of `G - {x, y}`, there exists
a bijection `σ : Fin 3 ↪ Fin 4` avoiding `c(u)` such that every neighbor `z` of `u` has color
`σ (part z)`. -/
theorem forced_colors_from_unique_3col {n : ℕ} (G : SimpleGraph (Fin n))
    {u x y : Fin n}
    {part : {z : Fin n // G.Adj u z} → Fin 3}
    (huniq : UniqueThreeColorable G u part)
    (hxu : x ≠ u) (hyu : y ≠ u) (hnux : ¬ G.Adj u x) (hnuy : ¬ G.Adj u y)
    (c : (G.induce ({x, y} : Set (Fin n))ᶜ).Coloring (Fin 4)) :
    ∃ (cu : Fin 4) (σ : Fin 3 → Fin 4),
      Function.Injective σ ∧
      (∀ i : Fin 3, σ i ≠ cu) ∧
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
  let cu : Fin 4 := c ⟨u, hu_in⟩
  let c3 : (G.induce {z : Fin n | G.Adj u z}).Coloring (Fin 3) :=
    Coloring.mk (fun z =>
      dropColor3 cu (c ⟨z.1, hz_in z.1 z.2⟩)
        (fun he => c.valid (show (G.induce ({x, y} : Set (Fin n))ᶜ).Adj ⟨u, hu_in⟩ ⟨z.1, hz_in z.1 z.2⟩
          from z.2) he.symm))
      (fun hzw => dropColor3_ne _ _ (c.valid hzw))
  obtain ⟨π, hπ_inj, hπ_eq⟩ := huniq c3
  -- Lift `π : Fin 3 → Fin 3` back to `Fin 4` avoiding `cu`.
  let lift : Fin 3 → Fin 4 := fun t =>
    if t.val < cu.val then ⟨t.val, by omega⟩ else ⟨t.val + 1, by omega⟩
  have hlift_ne : ∀ t : Fin 3, lift t ≠ cu := by
    intro t he
    have hval := congrArg Fin.val he
    by_cases ht : t.val < cu.val <;> simp [lift, ht] at hval <;> omega
  have hlift_inj : Function.Injective lift := by
    intro a b he
    have hval := congrArg Fin.val he
    apply Fin.ext
    by_cases ha : a.val < cu.val <;> by_cases hb : b.val < cu.val <;>
      simp [lift, ha, hb] at hval <;> omega
  have hlift_drop : ∀ (a : Fin 4) (ha : a ≠ cu), lift (dropColor3 cu a ha) = a := by
    intro a ha
    have hane : a.val ≠ cu.val := fun h => ha (Fin.ext h)
    have ha4 : a.val < 4 := a.isLt
    have hcu4 : cu.val < 4 := cu.isLt
    apply Fin.ext
    by_cases hlt : a.val < cu.val
    · simp only [lift, dropColor3, dif_pos hlt, if_pos hlt]
    · have hgt : cu.val < a.val := by omega
      have hnotlt : ¬ (a.val - 1 < cu.val) := by omega
      simp only [lift, dropColor3, dif_neg hlt, if_neg hnotlt]
      omega
  refine ⟨cu, lift ∘ π, hlift_inj.comp hπ_inj, fun i => hlift_ne (π i), rfl, ?_⟩
  intro z huz
  have h : dropColor3 cu (c ⟨z, hz_in z huz⟩)
      (fun he => c.valid (show (G.induce ({x, y} : Set (Fin n))ᶜ).Adj ⟨u, hu_in⟩ ⟨z, hz_in z huz⟩ from huz) he.symm)
      = π (part ⟨z, huz⟩) := hπ_eq ⟨z, huz⟩
  exact (hlift_drop _ _).symm.trans (congrArg lift h)

/-- **Main Theorem 1 (`rainbow_outside_is_independent`)**:
If `H = G[N(u)]` is uniquely `3`-colorable with partition `part`, and `B = V \ N[u]` has minimum
degree at least `3` inside `G[B]`, then the set `S` of vertices in `B` adjacent to all three color
classes of `part` is an **independent set** in `G`! -/
theorem rainbow_outside_is_independent {n : ℕ} (G : SimpleGraph (Fin n))
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable 4)
    {u : Fin n}
    {part : {z : Fin n // G.Adj u z} → Fin 3}
    (huniq : UniqueThreeColorable G u part)
    (hdegB : ∀ a : Fin n, a ≠ u → ¬ G.Adj u a →
      3 ≤ (Finset.univ.filter (fun b : Fin n => b ≠ u ∧ ¬ G.Adj u b ∧ G.Adj a b)).card)
    {s₁ s₂ : Fin n}
    (hs₁u : s₁ ≠ u) (hs₂u : s₂ ≠ u) (hnus₁ : ¬ G.Adj u s₁) (hnus₂ : ¬ G.Adj u s₂)
    (hrb₁ : ∀ i : Fin 3, ∃ z : Fin n, ∃ huz : G.Adj u z, part ⟨z, huz⟩ = i ∧ G.Adj s₁ z)
    (hrb₂ : ∀ i : Fin 3, ∃ z : Fin n, ∃ huz : G.Adj u z, part ⟨z, huz⟩ = i ∧ G.Adj s₂ z) :
    ¬ G.Adj s₁ s₂ := by
  intro hs12
  -- First, `B \ {s₁, s₂}` must contain an edge `xy` (else every vertex there has `deg_B ≤ 2`).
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
        rw [Finset.card_sdiff_of_subset hsub]
        omega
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
    forced_colors_from_unique_3col G huniq hxu hyu hnux hnuy c
  have hs₁_in : s₁ ∈ ({x, y} : Set (Fin n))ᶜ := by simp [hx1.symm, hy1.symm]
  have hs₂_in : s₂ ∈ ({x, y} : Set (Fin n))ᶜ := by simp [hx2.symm, hy2.symm]
  -- Both `s₁` and `s₂` are forced to take color `cu` (the unique color not in `range σ`).
  have hforce : ∀ (s : Fin n) (hs_in : s ∈ ({x, y} : Set (Fin n))ᶜ),
      (∀ i : Fin 3, ∃ z : Fin n, ∃ huz : G.Adj u z, part ⟨z, huz⟩ = i ∧ G.Adj s z) →
      c ⟨s, hs_in⟩ = cu := by
    intro s hs_in hrb
    by_contra hne
    -- Since `range σ` has cardinality 3 in `Fin 4` and avoids `cu`, `c s ∈ range σ`.
    have hmem : c ⟨s, hs_in⟩ ∈ Finset.univ.image σ := by
      have hsub : Finset.univ.image σ ⊆ Finset.univ.erase cu := by
        intro w hw
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw
        exact Finset.mem_erase.mpr ⟨hσ_ne i, Finset.mem_univ _⟩
      have heq : Finset.univ.image σ = Finset.univ.erase cu := by
        apply Finset.eq_of_subset_of_card_le hsub
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_image_of_injective _ hσ_inj]
        simp
      rw [heq]
      exact Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hmem
    obtain ⟨z, huz, hpz, hsz⟩ := hrb i
    have hcz := hc_part z huz
    rw [hpz, hi] at hcz
    exact c.valid (show (G.induce ({x, y} : Set (Fin n))ᶜ).Adj ⟨s, hs_in⟩ ⟨z, by
      intro hzx; rcases hzx with rfl | rfl; exact hnux huz; exact hnuy huz⟩ from hsz) hcz.symm
  exact c.valid (show (G.induce ({x, y} : Set (Fin n))ᶜ).Adj ⟨s₁, hs₁_in⟩ ⟨s₂, hs₂_in⟩ from hs12)
    ((hforce s₁ hs₁_in hrb₁).trans (hforce s₂ hs₂_in hrb₂).symm)

/-- **Main Theorem 2 (`Bi_edge_common_nbr_misses_same_part`)**:
If `H = G[N(u)]` is uniquely `3`-colorable with partition `part`, and `b₁, b₂ ∈ B` are adjacent
vertices where `b₁` has no neighbors in `P_i` (for some `i : Fin 3`), then `b₁` and `b₂` share a
common neighbor `z ∈ B` that also has no neighbors in `P_i` (hence `z ∈ B_i ∪ O`, never in `S` or
`B_j` for `j ≠ i`)! -/
theorem Bi_edge_common_nbr_misses_same_part {n : ℕ} (G : SimpleGraph (Fin n))
    (hnot5 : ¬ G.Colorable 5)
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable 4)
    {u b₁ b₂ : Fin n}
    {part : {z : Fin n // G.Adj u z} → Fin 3}
    (huniq : UniqueThreeColorable G u part)
    (hb₁u : b₁ ≠ u) (hb₂u : b₂ ≠ u) (hnub₁ : ¬ G.Adj u b₁) (hnub₂ : ¬ G.Adj u b₂)
    (hb12 : G.Adj b₁ b₂)
    (i : Fin 3)
    (hmiss₁ : ∀ z : Fin n, ∀ huz : G.Adj u z, part ⟨z, huz⟩ = i → ¬ G.Adj b₁ z) :
    ∃ z : Fin n, z ≠ u ∧ ¬ G.Adj u z ∧ G.Adj b₁ z ∧ G.Adj b₂ z ∧
      ∀ w : Fin n, ∀ huw : G.Adj u w, part ⟨w, huw⟩ = i → ¬ G.Adj z w := by
  obtain ⟨c⟩ := hdbl hb12
  obtain ⟨_, σ, hσ_inj, _, _, hc_part⟩ :=
    forced_colors_from_unique_3col G huniq hb₁u hb₂u hnub₁ hnub₂ c
  obtain ⟨z, hz_in, hb1z, hb2z, hcz⟩ := common_color_in_every_4col G hnot5 hb12 c (σ i)
  have hzu : z ≠ u := by
    rintro rfl
    exact hnub₁ hb1z.symm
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

/-- **Main Theorem 3 (`no_triangle_in_Bi_of_edge_outside`)**:
If `H = G[N(u)]` is uniquely `3`-colorable with partition `part`, `b₁, b₂, b₃ ∈ B` all have no
neighbors in `P_i`, and `B \ {b₁, b₂, b₃}` contains an edge `xy`, then `{b₁, b₂, b₃}` cannot form
a triangle (since all three must receive colors in `{σ i, cu}`, size `2`)! -/
theorem no_triangle_in_Bi_of_edge_outside {n : ℕ} (G : SimpleGraph (Fin n))
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable 4)
    {u b₁ b₂ b₃ x y : Fin n}
    {part : {z : Fin n // G.Adj u z} → Fin 3}
    (huniq : UniqueThreeColorable G u part)
    (hpart_non : ∀ j : Fin 3, ∃ w : Fin n, ∃ huw : G.Adj u w, part ⟨w, huw⟩ = j)
    (hxu : x ≠ u) (hyu : y ≠ u) (hnux : ¬ G.Adj u x) (hnuy : ¬ G.Adj u y) (hxy : G.Adj x y)
    (hb₁_out : b₁ ∈ ({x, y} : Set (Fin n))ᶜ)
    (hb₂_out : b₂ ∈ ({x, y} : Set (Fin n))ᶜ)
    (hb₃_out : b₃ ∈ ({x, y} : Set (Fin n))ᶜ)
    (i : Fin 3)
    (htouch : ∀ b ∈ ({b₁, b₂, b₃} : Finset (Fin n)), ∀ j : Fin 3, j ≠ i →
      ∃ w : Fin n, ∃ huw : G.Adj u w, part ⟨w, huw⟩ = j ∧ G.Adj b w)
    (h12 : G.Adj b₁ b₂) (h13 : G.Adj b₁ b₃) (h23 : G.Adj b₂ b₃) :
    False := by
  have _ := hpart_non
  obtain ⟨c⟩ := hdbl hxy
  obtain ⟨cu, σ, hσ_inj, hσ_ne, _, hc_part⟩ :=
    forced_colors_from_unique_3col G huniq hxu hyu hnux hnuy c
  have htwo : ∀ (b : Fin n) (hb : b ∈ ({x, y} : Set (Fin n))ᶜ), b ∈ ({b₁, b₂, b₃} : Finset (Fin n)) →
      c ⟨b, hb⟩ = cu ∨ c ⟨b, hb⟩ = σ i := by
    intro b hb hmem
    by_contra hneither
    push Not at hneither
    have hmem_im : c ⟨b, hb⟩ ∈ Finset.univ.image σ := by
      have hsub : Finset.univ.image σ ⊆ Finset.univ.erase cu := by
        intro w hw
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hw
        exact Finset.mem_erase.mpr ⟨hσ_ne k, Finset.mem_univ _⟩
      have heq : Finset.univ.image σ = Finset.univ.erase cu := by
        apply Finset.eq_of_subset_of_card_le hsub
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_image_of_injective _ hσ_inj]
        simp
      rw [heq]
      exact Finset.mem_erase.mpr ⟨hneither.1, Finset.mem_univ _⟩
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

end Erdos628Unique3ColOutside
