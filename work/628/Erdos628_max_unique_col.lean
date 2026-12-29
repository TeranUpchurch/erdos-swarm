import Mathlib

-- General-k structural theorem for ALL k ≥ 5 and ALL n ∈ ℕ (Erdős Problem #628):
-- Generalizes Stiebitz's maximal uniquely 3-colorable subgraph decomposition (k = 5)
-- to maximal uniquely (k - 2)-colorable induced subgraphs H of ANY k-chromatic
-- double-critical graph G!
--
-- Let H ⊆ V(G) be a uniquely (k - 2)-colorable induced subgraph with color map `colH : H → Fin (k - 2)`
-- that is MAXIMAL with respect to absorbing vertices missing only 1 color class (i.e. every
-- vertex x ∉ H either hits ALL k - 2 color classes of H [set S], or misses ≥ 2 color classes [set O]).
-- Then unconditionally for ALL k ≥ 5 and ALL n ∈ ℕ:
--   1. (S_subset_every_outside_edge): Every edge xy in G - H satisfies S ⊆ {x, y}.
--   2. (exists_outside_edge): G - H contains at least one edge (else G is (k - 1)-colorable).
--   3. (S_card_le_two): |S| ≤ 2.
--   4. (S_card_ne_one): |S| ≠ 1 (else O is independent, yielding a (k - 1)-coloring of G!).
--   5. (S_card_eq_two_unique_edge): If |S| = 2 (S = {s₁, s₂}), then s₁ s₂ is the UNIQUE edge
--      in G - H, and O = V \ (H ∪ {s₁, s₂}) is an independent set with NO edges to {s₁, s₂}!

namespace Erdos628MaxUniqueCol

open SimpleGraph
open scoped Classical

/-- A subset `H : Finset (Fin n)` is uniquely `m`-colorable with canonical coloring `colH : H → Fin m`
if `colH` is proper on `H` and every proper `m`-coloring of `G[H]` factors through `colH` via an
injective map `π : Fin m → Fin m`. -/
def UniqueMColorable {n m : ℕ} (G : SimpleGraph (Fin n)) (H : Finset (Fin n))
    (colH : H → Fin m) : Prop :=
  (∀ x y : H, G.Adj x.1 y.1 → colH x ≠ colH y) ∧
  ∀ c : (G.induce (H : Set (Fin n))).Coloring (Fin m),
    ∃ π : Fin m → Fin m, Function.Injective π ∧ ∀ x : H, c x = π (colH x)

/-- The set `S` of vertices outside `H` adjacent to all `m` color classes of `H`. -/
noncomputable def rainbowOutside {n m : ℕ} (G : SimpleGraph (Fin n)) (H : Finset (Fin n))
    (colH : H → Fin m) : Finset (Fin n) :=
  Finset.univ.filter (fun x => x ∉ H ∧ ∀ i : Fin m, ∃ h : H, colH h = i ∧ G.Adj x h.1)

/-- **Theorem 1 (`S_subset_every_outside_edge`)**:
For any edge `xy` disjoint from `H`, every vertex in `S = rainbowOutside G H colH` must be
either `x` or `y`! -/
theorem S_subset_every_outside_edge {n k : ℕ} (G : SimpleGraph (Fin n))
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable (k - 2))
    {H : Finset (Fin n)} {colH : H → Fin (k - 2)}
    (huniq : UniqueMColorable G H colH)
    {x y : Fin n} (hxH : x ∉ H) (hyH : y ∉ H) (hxy : G.Adj x y) :
    rainbowOutside G H colH ⊆ {x, y} := by
  intro s hs
  have hs_spec := (Finset.mem_filter.mp hs).2
  by_contra hnot
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
  obtain ⟨c⟩ := hdbl hxy
  have hH_in : ∀ h : H, h.1 ∈ ({x, y} : Set (Fin n))ᶜ := by
    intro h hmem
    rcases hmem with rfl | rfl
    · exact hxH h.2
    · exact hyH h.2
  have hs_in : s ∈ ({x, y} : Set (Fin n))ᶜ := by simp [hnot.1, hnot.2]
  let cH : (G.induce (H : Set (Fin n))).Coloring (Fin (k - 2)) :=
    Coloring.mk (fun h => c ⟨h.1, hH_in h⟩)
      (fun {a b} hab => c.valid (show (G.induce ({x, y} : Set (Fin n))ᶜ).Adj ⟨a.1, hH_in a⟩ ⟨b.1, hH_in b⟩ from hab))
  obtain ⟨π, hπ_inj, hπ_eq⟩ := huniq.2 cH
  have hπ_surj : Function.Surjective π := Finite.injective_iff_surjective.mp hπ_inj
  obtain ⟨i, hi⟩ := hπ_surj (c ⟨s, hs_in⟩)
  obtain ⟨h, hcol, hsadj⟩ := hs_spec.2 i
  have hch : c ⟨h.1, hH_in h⟩ = c ⟨s, hs_in⟩ := by
    have h1 : c ⟨h.1, hH_in h⟩ = π (colH h) := hπ_eq h
    rw [h1, hcol, hi]
  exact c.valid (show (G.induce ({x, y} : Set (Fin n))ᶜ).Adj ⟨s, hs_in⟩ ⟨h.1, hH_in h⟩ from hsadj) hch.symm

/-- **Theorem 2 (`exists_outside_edge`)**:
If `G` is not `(k - 1)`-colorable (`k ≥ 2`) and `H` is `(k - 2)`-colorable, then `V \ H`
must contain at least one edge! -/
theorem exists_outside_edge {n k : ℕ} (hk : 2 ≤ k) (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (k - 1))
    {H : Finset (Fin n)} {colH : H → Fin (k - 2)}
    (hprop : ∀ x y : H, G.Adj x.1 y.1 → colH x ≠ colH y) :
    ∃ x y : Fin n, x ∉ H ∧ y ∉ H ∧ G.Adj x y := by
  by_contra hno
  push Not at hno
  apply hnot
  let d : Fin n → Fin (k - 1) := fun v =>
    if hv : v ∈ H then ⟨(colH ⟨v, hv⟩).val, by omega⟩ else ⟨k - 2, by omega⟩
  refine ⟨Coloring.mk d ?_⟩
  intro p q hpq
  by_cases hp : p ∈ H
  · by_cases hq : q ∈ H
    · dsimp only [d]; rw [dif_pos hp, dif_pos hq]
      intro he; have hv := congrArg Fin.val he; dsimp at hv
      exact hprop ⟨p, hp⟩ ⟨q, hq⟩ hpq (Fin.ext hv)
    · dsimp only [d]; rw [dif_pos hp, dif_neg hq]
      intro he; have := congrArg Fin.val he; dsimp at this; have := (colH ⟨p, hp⟩).isLt; omega
  · by_cases hq : q ∈ H
    · dsimp only [d]; rw [dif_neg hp, dif_pos hq]
      intro he; have := congrArg Fin.val he; dsimp at this; have := (colH ⟨q, hq⟩).isLt; omega
    · exact absurd hpq (hno p q hp hq)

/-- **Theorem 3 (`S_card_le_two`)**:
Unconditionally for all `k ≥ 2`, `|S| ≤ 2`. -/
theorem S_card_le_two {n k : ℕ} (hk : 2 ≤ k) (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (k - 1))
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable (k - 2))
    {H : Finset (Fin n)} {colH : H → Fin (k - 2)}
    (huniq : UniqueMColorable G H colH) :
    (rainbowOutside G H colH).card ≤ 2 := by
  obtain ⟨x, y, hxH, hyH, hxy⟩ := exists_outside_edge hk G hnot huniq.1
  exact (Finset.card_le_card (S_subset_every_outside_edge G hdbl huniq hxH hyH hxy)).trans Finset.card_le_two

/-- **Theorem 4 (`S_card_ne_one`)**:
Unconditionally for all `k ≥ 2`, if `H` is uniquely `(k - 2)`-colorable, then `|S| ≠ 1`!
(If `S = {s}`, every outside edge hits `s`, so `V \ (H ∪ {s})` is an independent set where every
vertex misses some color in `H`; coloring it with missed colors in `Fin (k - 2)` and `s` with
the extra color `k - 2` gives a proper `(k - 1)`-coloring of `G`!) -/
theorem S_card_ne_one {n k : ℕ} (hk : 2 ≤ k) (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (k - 1))
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable (k - 2))
    {H : Finset (Fin n)} {colH : H → Fin (k - 2)}
    (huniq : UniqueMColorable G H colH) :
    (rainbowOutside G H colH).card ≠ 1 := by
  intro hcard1
  obtain ⟨s, hs_eq⟩ := Finset.card_eq_one.mp hcard1
  have hs_mem : s ∈ rainbowOutside G H colH := by rw [hs_eq]; simp
  have hs_notH : s ∉ H := (Finset.mem_filter.mp hs_mem).2.1
  -- Every vertex `v ∉ H ∪ {s}` misses some color `i : Fin (k - 2)` in `H`.
  have hmiss : ∀ v : Fin n, v ∉ H → v ≠ s →
      ∃ i : Fin (k - 2), ∀ h : H, colH h = i → ¬ G.Adj v h.1 := by
    intro v hvH hvs
    by_contra hall
    push Not at hall
    have hvS : v ∈ rainbowOutside G H colH := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvH, hall⟩
    rw [hs_eq, Finset.mem_singleton] at hvS
    exact hvs hvS
  -- `V \ (H ∪ {s})` is an independent set (every outside edge must contain `s`!).
  have hind : ∀ p q : Fin n, p ∉ H → p ≠ s → q ∉ H → q ≠ s → ¬ G.Adj p q := by
    intro p q hpH hps hqH hqs hpq
    have hsub := S_subset_every_outside_edge G hdbl huniq hpH hqH hpq
    have hs_pq : s ∈ ({p, q} : Finset (Fin n)) := hsub hs_mem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs_pq
    rcases hs_pq with rfl | rfl
    · exact hps rfl
    · exact hqs rfl
  -- Color `H` by `colH`, each `v ∉ H ∪ {s}` by its missed color in `Fin (k - 2)`, and `s` by `k - 2`.
  let d : Fin n → Fin (k - 1) := fun v =>
    if hvH : v ∈ H then ⟨(colH ⟨v, hvH⟩).val, by omega⟩
    else if hvs : v = s then ⟨k - 2, by omega⟩
    else ⟨(Classical.choose (hmiss v hvH hvs)).val, by omega⟩
  apply hnot
  refine ⟨Coloring.mk d ?_⟩
  intro p q hpq
  by_cases hpH : p ∈ H
  · by_cases hqH : q ∈ H
    · dsimp only [d]; rw [dif_pos hpH, dif_pos hqH]
      intro he; have hv := congrArg Fin.val he; dsimp at hv
      exact huniq.1 ⟨p, hpH⟩ ⟨q, hqH⟩ hpq (Fin.ext hv)
    · by_cases hqs : q = s
      · dsimp only [d]; rw [dif_pos hpH, dif_neg hqH, dif_pos hqs]
        intro he; have := congrArg Fin.val he; dsimp at this; have := (colH ⟨p, hpH⟩).isLt; omega
      · dsimp only [d]; rw [dif_pos hpH, dif_neg hqH, dif_neg hqs]
        intro he; have hv := congrArg Fin.val he; dsimp at hv
        have hcol_eq : colH ⟨p, hpH⟩ = Classical.choose (hmiss q hqH hqs) := Fin.ext hv
        exact Classical.choose_spec (hmiss q hqH hqs) ⟨p, hpH⟩ hcol_eq hpq.symm
  · by_cases hps : p = s
    · by_cases hqH : q ∈ H
      · dsimp only [d]; rw [dif_neg hpH, dif_pos hps, dif_pos hqH]
        intro he; have := congrArg Fin.val he; dsimp at this; have := (colH ⟨q, hqH⟩).isLt; omega
      · by_cases hqs : q = s
        · exact absurd (hps.trans hqs.symm) hpq.ne
        · dsimp only [d]; rw [dif_neg hpH, dif_pos hps, dif_neg hqH, dif_neg hqs]
          intro he; have := congrArg Fin.val he; dsimp at this
          have := (Classical.choose (hmiss q hqH hqs)).isLt; omega
    · by_cases hqH : q ∈ H
      · dsimp only [d]; rw [dif_neg hpH, dif_neg hps, dif_pos hqH]
        intro he; have hv := congrArg Fin.val he; dsimp at hv
        have hcol_eq : colH ⟨q, hqH⟩ = Classical.choose (hmiss p hpH hps) :=
          (Fin.ext hv).symm
        exact Classical.choose_spec (hmiss p hpH hps) ⟨q, hqH⟩ hcol_eq hpq
      · by_cases hqs : q = s
        · dsimp only [d]; rw [dif_neg hpH, dif_neg hps, dif_neg hqH, dif_pos hqs]
          intro he; have := congrArg Fin.val he; dsimp at this
          have := (Classical.choose (hmiss p hpH hps)).isLt; omega
        · exact absurd hpq (hind p q hpH hps hqH hqs)

/-- **Theorem 5 (`S_card_eq_two_unique_edge`)**:
If `|S| = 2`, say `S = {s₁, s₂}` with `s₁ ≠ s₂`, then `G.Adj s₁ s₂`, and EVERY edge outside `H`
must be `{s₁, s₂}` (so `V \ (H ∪ {s₁, s₂})` is an independent set with NO edges to `{s₁, s₂}`)! -/
theorem S_card_eq_two_unique_edge {n k : ℕ} (hk : 2 ≤ k) (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (k - 1))
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable (k - 2))
    {H : Finset (Fin n)} {colH : H → Fin (k - 2)}
    (huniq : UniqueMColorable G H colH)
    {s₁ s₂ : Fin n} (hne : s₁ ≠ s₂)
    (hS : rainbowOutside G H colH = {s₁, s₂}) :
    G.Adj s₁ s₂ ∧
    ∀ x y : Fin n, x ∉ H → y ∉ H → G.Adj x y → (x = s₁ ∧ y = s₂) ∨ (x = s₂ ∧ y = s₁) := by
  have hall : ∀ x y : Fin n, x ∉ H → y ∉ H → G.Adj x y →
      (x = s₁ ∧ y = s₂) ∨ (x = s₂ ∧ y = s₁) := by
    intro x y hxH hyH hxy
    have hsub := S_subset_every_outside_edge G hdbl huniq hxH hyH hxy
    rw [hS] at hsub
    have h1 : s₁ ∈ ({x, y} : Finset (Fin n)) := hsub (by simp)
    have h2 : s₂ ∈ ({x, y} : Finset (Fin n)) := hsub (by simp)
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
    · exact absurd rfl hne
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact absurd rfl hne
  obtain ⟨x, y, hxH, hyH, hxy⟩ := exists_outside_edge hk G hnot huniq.1
  rcases hall x y hxH hyH hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨hxy, hall⟩
  · exact ⟨hxy.symm, hall⟩

/-- General-`k` common-color lemma: in any `(k - 2)`-coloring of `G - {u, v}` for a `k`-chromatic
graph (`¬ G.Colorable (k - 1)`), every color `col : Fin (k - 2)` appears on a common neighbor of
`u` and `v`. -/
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

/-- **Theorem 6 (`S_card_eq_two_common_nbr_every_color`)**:
If `S = {s₁, s₂}` (`s₁ ≠ s₂`), then `s₁` and `s₂` share a common neighbor inside `H` in **every**
color class `i : Fin (k - 2)`! -/
theorem S_card_eq_two_common_nbr_every_color {n k : ℕ} (hk : 2 ≤ k) (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (k - 1))
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable (k - 2))
    {H : Finset (Fin n)} {colH : H → Fin (k - 2)}
    (huniq : UniqueMColorable G H colH)
    {s₁ s₂ : Fin n} (hne : s₁ ≠ s₂)
    (hS : rainbowOutside G H colH = {s₁, s₂})
    (i : Fin (k - 2)) :
    ∃ h : H, colH h = i ∧ G.Adj s₁ h.1 ∧ G.Adj s₂ h.1 := by
  have ⟨hs12, hall⟩ := S_card_eq_two_unique_edge hk G hnot hdbl huniq hne hS
  have hs₁H : s₁ ∉ H := (Finset.mem_filter.mp (by rw [hS]; simp : s₁ ∈ rainbowOutside G H colH)).2.1
  have hs₂H : s₂ ∉ H := (Finset.mem_filter.mp (by rw [hS]; simp : s₂ ∈ rainbowOutside G H colH)).2.1
  obtain ⟨c⟩ := hdbl hs12
  have hH_in : ∀ h : H, h.1 ∈ ({s₁, s₂} : Set (Fin n))ᶜ := by
    intro h hmem
    rcases hmem with rfl | rfl
    · exact hs₁H h.2
    · exact hs₂H h.2
  let cH : (G.induce (H : Set (Fin n))).Coloring (Fin (k - 2)) :=
    Coloring.mk (fun h => c ⟨h.1, hH_in h⟩)
      (fun {a b} hab => c.valid (show (G.induce ({s₁, s₂} : Set (Fin n))ᶜ).Adj ⟨a.1, hH_in a⟩ ⟨b.1, hH_in b⟩ from hab))
  obtain ⟨π, hπ_inj, hπ_eq⟩ := huniq.2 cH
  obtain ⟨z, hz_in, hs1z, hs2z, hcz⟩ := common_color_in_every_col hk G hnot hs12 c (π i)
  have hzH : z ∈ H := by
    by_contra hznot
    rcases hall s₁ z hs₁H hznot hs1z with ⟨_, rfl⟩ | ⟨rfl, _⟩
    · exact hz_in (by simp)
    · exact hne rfl
  have h1 : c ⟨z, hH_in ⟨z, hzH⟩⟩ = π (colH ⟨z, hzH⟩) := hπ_eq ⟨z, hzH⟩
  have hcol : colH ⟨z, hzH⟩ = i := hπ_inj (h1.symm.trans hcz)
  exact ⟨⟨z, hzH⟩, hcol, hs1z, hs2z⟩

/-- **Theorem 7 (`exists_maximal_unique_col`)**:
Starting from ANY uniquely `m`-colorable induced subgraph `H₀` (e.g., any `K_{k-2}` clique!),
there exists a maximal uniquely `m`-colorable induced subgraph `H ⊇ H₀` such that EVERY vertex
outside `H` either hits all `m` color classes of `H` (`S`) OR misses at least `2` color classes (`O`)! -/
theorem exists_maximal_unique_col {n m : ℕ} (G : SimpleGraph (Fin n))
    (H₀ : Finset (Fin n)) (col₀ : H₀ → Fin m) (huniq₀ : UniqueMColorable G H₀ col₀) :
    ∃ (H : Finset (Fin n)) (colH : H → Fin m),
      H₀ ⊆ H ∧ UniqueMColorable G H colH ∧
      ∀ v : Fin n, v ∉ H →
        (∀ i : Fin m, ∃ h : H, colH h = i ∧ G.Adj v h.1) ∨
        (∃ i j : Fin m, i ≠ j ∧
          (∀ h : H, colH h = i → ¬ G.Adj v h.1) ∧
          (∀ h : H, colH h = j → ¬ G.Adj v h.1)) := by
  -- Strong induction on `n - H₀.card`.
  suffices h : ∀ d : ℕ, ∀ (H₀ : Finset (Fin n)) (col₀ : H₀ → Fin m),
      n - H₀.card ≤ d → UniqueMColorable G H₀ col₀ →
      ∃ (H : Finset (Fin n)) (colH : H → Fin m),
        H₀ ⊆ H ∧ UniqueMColorable G H colH ∧
        ∀ v : Fin n, v ∉ H →
          (∀ i : Fin m, ∃ h : H, colH h = i ∧ G.Adj v h.1) ∨
          (∃ i j : Fin m, i ≠ j ∧
            (∀ h : H, colH h = i → ¬ G.Adj v h.1) ∧
            (∀ h : H, colH h = j → ¬ G.Adj v h.1)) by
    exact h (n - H₀.card) H₀ col₀ le_rfl huniq₀
  intro d
  induction d with
  | zero =>
    intro H₀ col₀ hle huniq₀
    have hcard : H₀.card = n := by
      have : H₀.card ≤ n := by simpa using Finset.card_le_univ H₀
      omega
    have huniv : H₀ = Finset.univ := Finset.eq_univ_of_card H₀ (by simpa using hcard)
    refine ⟨H₀, col₀, subset_rfl, huniq₀, fun v hv => absurd (by rw [huniv]; exact Finset.mem_univ v) hv⟩
  | succ d ih =>
    intro H₀ col₀ hle huniq₀
    by_cases hdone : ∀ v : Fin n, v ∉ H₀ →
        (∀ i : Fin m, ∃ h : H₀, col₀ h = i ∧ G.Adj v h.1) ∨
        (∃ i j : Fin m, i ≠ j ∧
          (∀ h : H₀, col₀ h = i → ¬ G.Adj v h.1) ∧
          (∀ h : H₀, col₀ h = j → ¬ G.Adj v h.1))
    · exact ⟨H₀, col₀, subset_rfl, huniq₀, hdone⟩
    · push Not at hdone
      obtain ⟨v, hvnot, ⟨i, hi_miss⟩, hno_two⟩ := hdone
      -- `v` misses color `i` and hits every color `j ≠ i`.
      have hv_hits_other : ∀ j : Fin m, j ≠ i → ∃ h : H₀, col₀ h = j ∧ G.Adj v h.1 :=
        fun j hji => hno_two i j hji.symm hi_miss
      let H₁ : Finset (Fin n) := insert v H₀
      let col₁ : H₁ → Fin m := fun x =>
        if hx : x.1 ∈ H₀ then col₀ ⟨x.1, hx⟩ else i
      have huniq₁ : UniqueMColorable G H₁ col₁ := by
        refine ⟨?_, ?_⟩
        · intro x y hxy
          by_cases hx : x.1 ∈ H₀ <;> by_cases hy : y.1 ∈ H₀
          · dsimp only [col₁]; rw [dif_pos hx, dif_pos hy]
            exact huniq₀.1 ⟨x.1, hx⟩ ⟨y.1, hy⟩ hxy
          · dsimp only [col₁]; rw [dif_pos hx, dif_neg hy]
            have hyv : y.1 = v := by
              have := Finset.mem_insert.mp y.2
              exact this.resolve_right hy
            intro he; exact hi_miss ⟨x.1, hx⟩ he (hyv ▸ hxy.symm)
          · dsimp only [col₁]; rw [dif_neg hx, dif_pos hy]
            have hxv : x.1 = v := by
              have := Finset.mem_insert.mp x.2
              exact this.resolve_right hx
            intro he; exact hi_miss ⟨y.1, hy⟩ he.symm (hxv ▸ hxy)
          · have hxv : x.1 = v := (Finset.mem_insert.mp x.2).resolve_right hx
            have hyv : y.1 = v := (Finset.mem_insert.mp y.2).resolve_right hy
            exact absurd (hxv.trans hyv.symm) hxy.ne
        · intro c
          let c₀ : (G.induce (H₀ : Set (Fin n))).Coloring (Fin m) :=
            Coloring.mk (fun h => c ⟨h.1, Finset.mem_insert_of_mem h.2⟩)
              (fun {a b} hab => c.valid (show (G.induce (H₁ : Set (Fin n))).Adj
                ⟨a.1, Finset.mem_insert_of_mem a.2⟩ ⟨b.1, Finset.mem_insert_of_mem b.2⟩ from hab))
          obtain ⟨π, hπ_inj, hπ_eq⟩ := huniq₀.2 c₀
          refine ⟨π, hπ_inj, fun x => ?_⟩
          by_cases hx : x.1 ∈ H₀
          · dsimp only [col₁]; rw [dif_pos hx]
            exact hπ_eq ⟨x.1, hx⟩
          · dsimp only [col₁]; rw [dif_neg hx]
            have hxv : x.1 = v := (Finset.mem_insert.mp x.2).resolve_right hx
            have hπ_surj : Function.Surjective π := Finite.injective_iff_surjective.mp hπ_inj
            obtain ⟨j, hj⟩ := hπ_surj (c x)
            have hji : j = i := by
              by_contra hne
              obtain ⟨h, hcol, hvh⟩ := hv_hits_other j hne
              have hch : c ⟨h.1, Finset.mem_insert_of_mem h.2⟩ = c x := by
                have h1 : c ⟨h.1, Finset.mem_insert_of_mem h.2⟩ = π (col₀ h) := hπ_eq h
                rw [h1, hcol, hj]
              have hxadj : G.Adj x.1 h.1 := by rw [hxv]; exact hvh
              exact c.valid (show (G.induce (H₁ : Set (Fin n))).Adj x ⟨h.1, Finset.mem_insert_of_mem h.2⟩
                from hxadj) hch.symm
            exact calc c x = π j := hj.symm
              _ = π i := congrArg π hji
      have hcard₁ : H₁.card = H₀.card + 1 := Finset.card_insert_of_notMem hvnot
      have hle₁ : n - H₁.card ≤ d := by
        have : H₁.card ≤ n := by simpa using Finset.card_le_univ H₁
        omega
      obtain ⟨H, colH, hsub, huniqH, hmax⟩ := ih H₁ col₁ hle₁ huniq₁
      exact ⟨H, colH, (Finset.subset_insert v H₀).trans hsub, huniqH, hmax⟩

/-- **Theorem 8 (`S_empty_O_not_bipartite`)**:
For ALL `k ≥ 2` and ALL `n ∈ ℕ`, if `H` is `(k - 2)`-colorable and `S = rainbowOutside G H colH = ∅`
(so every vertex outside `H` misses at least one color class of `H`), then `G - H` is **not**
`2`-colorable (i.e. `χ(G - H) ≥ 3`, so `G - H` must contain an odd cycle)! -/
theorem S_empty_O_not_bipartite {n k : ℕ} (hk : 2 ≤ k) (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (k - 1))
    {H : Finset (Fin n)} {colH : H → Fin (k - 2)}
    (hprop : ∀ x y : H, G.Adj x.1 y.1 → colH x ≠ colH y)
    (hS_empty : rainbowOutside G H colH = ∅) :
    ¬ (G.induce (H : Set (Fin n))ᶜ).Colorable 2 := by
  rintro ⟨cO⟩
  have hmiss : ∀ v : Fin n, v ∉ H → ∃ i : Fin (k - 2), ∀ h : H, colH h = i → ¬ G.Adj v h.1 := by
    intro v hvH
    by_contra hall
    push Not at hall
    have hvS : v ∈ rainbowOutside G H colH := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvH, hall⟩
    rw [hS_empty] at hvS
    exact Finset.notMem_empty v hvS
  apply hnot
  let d : Fin n → Fin (k - 1) := fun v =>
    if hvH : v ∈ H then ⟨(colH ⟨v, hvH⟩).val, by omega⟩
    else if cO ⟨v, hvH⟩ = 0 then ⟨(Classical.choose (hmiss v hvH)).val, by omega⟩
    else ⟨k - 2, by omega⟩
  refine ⟨Coloring.mk d ?_⟩
  intro p q hpq
  by_cases hpH : p ∈ H
  · by_cases hqH : q ∈ H
    · dsimp only [d]; rw [dif_pos hpH, dif_pos hqH]
      intro he; have hv := congrArg Fin.val he; dsimp at hv
      exact hprop ⟨p, hpH⟩ ⟨q, hqH⟩ hpq (Fin.ext hv)
    · by_cases hq0 : cO ⟨q, hqH⟩ = 0
      · dsimp only [d]; rw [dif_pos hpH, dif_neg hqH, if_pos hq0]
        intro he; have hv := congrArg Fin.val he; dsimp at hv
        exact Classical.choose_spec (hmiss q hqH) ⟨p, hpH⟩ (Fin.ext hv) hpq.symm
      · dsimp only [d]; rw [dif_pos hpH, dif_neg hqH, if_neg hq0]
        intro he; have hv := congrArg Fin.val he; dsimp at hv; have := (colH ⟨p, hpH⟩).isLt; omega
  · by_cases hqH : q ∈ H
    · by_cases hp0 : cO ⟨p, hpH⟩ = 0
      · dsimp only [d]; rw [dif_neg hpH, if_pos hp0, dif_pos hqH]
        intro he; have hv := congrArg Fin.val he; dsimp at hv
        exact Classical.choose_spec (hmiss p hpH) ⟨q, hqH⟩ (Fin.ext hv).symm hpq
      · dsimp only [d]; rw [dif_neg hpH, if_neg hp0, dif_pos hqH]
        intro he; have hv := congrArg Fin.val he; dsimp at hv; have := (colH ⟨q, hqH⟩).isLt; omega
    · have hcpq : cO ⟨p, hpH⟩ ≠ cO ⟨q, hqH⟩ :=
        cO.valid (show (G.induce (H : Set (Fin n))ᶜ).Adj ⟨p, hpH⟩ ⟨q, hqH⟩ from hpq)
      by_cases hp0 : cO ⟨p, hpH⟩ = 0
      · have hq0 : cO ⟨q, hqH⟩ ≠ 0 := fun h => hcpq (hp0.trans h.symm)
        dsimp only [d]; rw [dif_neg hpH, if_pos hp0, dif_neg hqH, if_neg hq0]
        intro he; have hv := congrArg Fin.val he; dsimp at hv
        have := (Classical.choose (hmiss p hpH)).isLt; omega
      · have hq0 : cO ⟨q, hqH⟩ = 0 := by
          match h1 : cO ⟨p, hpH⟩, h2 : cO ⟨q, hqH⟩ with
          | ⟨0, _⟩, _ => exact absurd h1 hp0
          | ⟨1, _⟩, ⟨0, _⟩ => rfl
          | ⟨1, _⟩, ⟨1, _⟩ => exact absurd (h1.trans h2.symm) hcpq
        dsimp only [d]; rw [dif_neg hpH, if_neg hp0, dif_neg hqH, if_pos hq0]
        intro he; have hv := congrArg Fin.val he; dsimp at hv
        have := (Classical.choose (hmiss q hqH)).isLt; omega

/-- **Theorem 9 (`outside_edge_common_nbr_misses_same_color`)**:
For ALL `k ≥ 2` and ALL `n ∈ ℕ`, if `H` is uniquely `(k - 2)`-colorable and `o₁ o₂` is an edge
outside `H` where `o₁` misses color `i : Fin (k - 2)` in `H`, then `o₁` and `o₂` share a common
neighbor `z ∉ H` that ALSO misses color `i` in `H` (so every edge in `O` lies in a triangle inside `O`,
one for each missed color of `o₁`)! -/
theorem outside_edge_common_nbr_misses_same_color {n k : ℕ} (hk : 2 ≤ k) (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (k - 1))
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable (k - 2))
    {H : Finset (Fin n)} {colH : H → Fin (k - 2)}
    (huniq : UniqueMColorable G H colH)
    {o₁ o₂ : Fin n} (ho₁H : o₁ ∉ H) (ho₂H : o₂ ∉ H) (ho12 : G.Adj o₁ o₂)
    (i : Fin (k - 2)) (hmiss₁ : ∀ h : H, colH h = i → ¬ G.Adj o₁ h.1) :
    ∃ z : Fin n, z ∉ H ∧ G.Adj o₁ z ∧ G.Adj o₂ z ∧
      ∀ h : H, colH h = i → ¬ G.Adj z h.1 := by
  obtain ⟨c⟩ := hdbl ho12
  have hH_in : ∀ h : H, h.1 ∈ ({o₁, o₂} : Set (Fin n))ᶜ := by
    intro h hmem
    rcases hmem with rfl | rfl
    · exact ho₁H h.2
    · exact ho₂H h.2
  let cH : (G.induce (H : Set (Fin n))).Coloring (Fin (k - 2)) :=
    Coloring.mk (fun h => c ⟨h.1, hH_in h⟩)
      (fun {a b} hab => c.valid (show (G.induce ({o₁, o₂} : Set (Fin n))ᶜ).Adj ⟨a.1, hH_in a⟩ ⟨b.1, hH_in b⟩ from hab))
  obtain ⟨π, hπ_inj, hπ_eq⟩ := huniq.2 cH
  obtain ⟨z, hz_in, ho1z, ho2z, hcz⟩ := common_color_in_every_col hk G hnot ho12 c (π i)
  have hzH : z ∉ H := by
    intro hzmem
    have h1 : c ⟨z, hH_in ⟨z, hzmem⟩⟩ = π (colH ⟨z, hzmem⟩) := hπ_eq ⟨z, hzmem⟩
    have hcol : colH ⟨z, hzmem⟩ = i := hπ_inj (h1.symm.trans hcz)
    exact hmiss₁ ⟨z, hzmem⟩ hcol ho1z
  refine ⟨z, hzH, ho1z, ho2z, fun h hcol hzh => ?_⟩
  have h1 : c ⟨h.1, hH_in h⟩ = π (colH h) := hπ_eq h
  rw [hcol] at h1
  exact c.valid (show (G.induce ({o₁, o₂} : Set (Fin n))ᶜ).Adj ⟨z, hz_in⟩ ⟨h.1, hH_in h⟩ from hzh)
    (hcz.trans h1.symm)

/-- **Theorem 10 (`S_card_eq_two_no_O_nbr_of_removable`)**:
For ALL `k ≥ 2` and ALL `n ∈ ℕ`, if `H` is uniquely `(k - 2)`-colorable with `S = {s₁, s₂}`
(`s₁ ≠ s₂`), and `h ∈ H` is a "removable" vertex (meaning `H.erase h` is STILL uniquely
`(k - 2)`-colorable under `colH`), then `h` CANNOT be adjacent to ANY vertex `o ∈ O`
(`o ∉ H, o ≠ s₁, o ≠ s₂`)!
(Proof: in a `(k - 2)`-coloring of `G - {o, h}`, both `s₁` and `s₂` hit all other `k - 3` color
classes of `H.erase h`, forcing `c(s₁) = π(colH h) = c(s₂)` — contradicting `G.Adj s₁ s₂`!) -/
theorem S_card_eq_two_no_O_nbr_of_removable {n k : ℕ} (hk : 2 ≤ k) (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (k - 1))
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable (k - 2))
    {H : Finset (Fin n)} {colH : H → Fin (k - 2)}
    (huniq : UniqueMColorable G H colH)
    {s₁ s₂ : Fin n} (hne : s₁ ≠ s₂)
    (hS : rainbowOutside G H colH = {s₁, s₂})
    {h : Fin n} (hhH : h ∈ H)
    (hrem : UniqueMColorable G (H.erase h) (fun x => colH ⟨x.1, Finset.mem_of_mem_erase x.2⟩))
    {o : Fin n} (hoH : o ∉ H) (hos₁ : o ≠ s₁) (hos₂ : o ≠ s₂) :
    ¬ G.Adj o h := by
  intro hoh
  have ⟨hs12, _⟩ := S_card_eq_two_unique_edge hk G hnot hdbl huniq hne hS
  have hs₁_spec := (Finset.mem_filter.mp (by rw [hS]; simp : s₁ ∈ rainbowOutside G H colH)).2
  have hs₂_spec := (Finset.mem_filter.mp (by rw [hS]; simp : s₂ ∈ rainbowOutside G H colH)).2
  obtain ⟨c⟩ := hdbl hoh
  have hH'_in : ∀ x : H.erase h, x.1 ∈ ({o, h} : Set (Fin n))ᶜ := by
    intro x hx
    rcases hx with hxo | hxh
    · exact hoH (hxo ▸ Finset.mem_of_mem_erase x.2)
    · exact (Finset.mem_erase.mp x.2).1 hxh
  have hs₁_in : s₁ ∈ ({o, h} : Set (Fin n))ᶜ := by
    simp [hos₁.symm, show s₁ ≠ h from fun heq => hs₁_spec.1 (heq ▸ hhH)]
  have hs₂_in : s₂ ∈ ({o, h} : Set (Fin n))ᶜ := by
    simp [hos₂.symm, show s₂ ≠ h from fun heq => hs₂_spec.1 (heq ▸ hhH)]
  let cH' : (G.induce ((H.erase h : Finset (Fin n)) : Set (Fin n))).Coloring (Fin (k - 2)) :=
    Coloring.mk (fun x => c ⟨x.1, hH'_in x⟩)
      (fun {a b} hab => c.valid (show (G.induce ({o, h} : Set (Fin n))ᶜ).Adj ⟨a.1, hH'_in a⟩ ⟨b.1, hH'_in b⟩ from hab))
  obtain ⟨π, hπ_inj, hπ_eq⟩ := hrem.2 cH'
  have hπ_surj : Function.Surjective π := Finite.injective_iff_surjective.mp hπ_inj
  -- Any `s ∈ {s₁, s₂}` hits all colors `j ≠ colH h` inside `H.erase h`, forcing `c s = π (colH h)`.
  have hforce : ∀ (s : Fin n) (hs_in : s ∈ ({o, h} : Set (Fin n))ᶜ),
      (∀ i : Fin (k - 2), ∃ x : H, colH x = i ∧ G.Adj s x.1) →
      c ⟨s, hs_in⟩ = π (colH ⟨h, hhH⟩) := by
    intro s hs_in hrb
    obtain ⟨j, hj⟩ := hπ_surj (c ⟨s, hs_in⟩)
    have hjeq : j = colH ⟨h, hhH⟩ := by
      by_contra hjne
      obtain ⟨x, hxcol, hsx⟩ := hrb j
      have hxne : x.1 ≠ h := fun heq => hjne (by
        have hx_eq : x = ⟨h, hhH⟩ := Subtype.ext heq
        rw [← hxcol, hx_eq])
      have hx_er : x.1 ∈ H.erase h := Finset.mem_erase.mpr ⟨hxne, x.2⟩
      have h1 : c ⟨x.1, hH'_in ⟨x.1, hx_er⟩⟩ = π (colH x) := hπ_eq ⟨x.1, hx_er⟩
      rw [hxcol, hj] at h1
      exact c.valid (show (G.induce ({o, h} : Set (Fin n))ᶜ).Adj ⟨s, hs_in⟩ ⟨x.1, hH'_in ⟨x.1, hx_er⟩⟩ from hsx) h1.symm
    exact hj.symm.trans (congrArg π hjeq)
  have hc1 := hforce s₁ hs₁_in hs₁_spec.2
  have hc2 := hforce s₂ hs₂_in hs₂_spec.2
  exact c.valid (show (G.induce ({o, h} : Set (Fin n))ᶜ).Adj ⟨s₁, hs₁_in⟩ ⟨s₂, hs₂_in⟩ from hs12)
    (hc1.trans hc2.symm)

/-- **Theorem 11 (`S_card_eq_two_removable_adj_unique_in_class`)**:
For ALL `k ≥ 2` and ALL `n ∈ ℕ`, if `H` is uniquely `(k - 2)`-colorable with `S = {s₁, s₂}`
(`s₁ ≠ s₂`) and `h ∈ H` is removable (`H.erase h` is still uniquely `(k - 2)`-colorable under `colH`),
then if `G.Adj s₁ h`, `h` MUST be the **unique** neighbor of `s₂` in color class `colH h`
(i.e. `G.Adj s₂ h`, and `s₂` has NO other neighbor `x ∈ H \ {h}` of color `colH h`)!
Symmetrically, `G.Adj s₁ h ↔ G.Adj s₂ h`, and at most `k - 2` removable vertices of `H` can be
adjacent to `{s₁, s₂}` (at most one per color class)! -/
theorem S_card_eq_two_removable_adj_unique_in_class {n k : ℕ} (hk : 2 ≤ k) (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (k - 1))
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable (k - 2))
    {H : Finset (Fin n)} {colH : H → Fin (k - 2)}
    (huniq : UniqueMColorable G H colH)
    {s₁ s₂ : Fin n} (hne : s₁ ≠ s₂)
    (hS : rainbowOutside G H colH = {s₁, s₂})
    {h : Fin n} (hhH : h ∈ H)
    (hrem : UniqueMColorable G (H.erase h) (fun x => colH ⟨x.1, Finset.mem_of_mem_erase x.2⟩))
    (hs1h : G.Adj s₁ h) :
    G.Adj s₂ h ∧ ∀ x : H, x.1 ≠ h → colH x = colH ⟨h, hhH⟩ → ¬ G.Adj s₂ x.1 := by
  have hs₁_spec := (Finset.mem_filter.mp (by rw [hS]; simp : s₁ ∈ rainbowOutside G H colH)).2
  have hs₂_spec := (Finset.mem_filter.mp (by rw [hS]; simp : s₂ ∈ rainbowOutside G H colH)).2
  obtain ⟨c⟩ := hdbl hs1h
  have hH'_in : ∀ x : H.erase h, x.1 ∈ ({s₁, h} : Set (Fin n))ᶜ := by
    intro x hx
    rcases hx with hxs | hxh
    · exact hs₁_spec.1 (hxs ▸ Finset.mem_of_mem_erase x.2)
    · exact (Finset.mem_erase.mp x.2).1 hxh
  have hs₂_in : s₂ ∈ ({s₁, h} : Set (Fin n))ᶜ := by
    simp [hne.symm, show s₂ ≠ h from fun heq => hs₂_spec.1 (heq ▸ hhH)]
  let cH' : (G.induce ((H.erase h : Finset (Fin n)) : Set (Fin n))).Coloring (Fin (k - 2)) :=
    Coloring.mk (fun x => c ⟨x.1, hH'_in x⟩)
      (fun {a b} hab => c.valid (show (G.induce ({s₁, h} : Set (Fin n))ᶜ).Adj ⟨a.1, hH'_in a⟩ ⟨b.1, hH'_in b⟩ from hab))
  obtain ⟨π, hπ_inj, hπ_eq⟩ := hrem.2 cH'
  have hπ_surj : Function.Surjective π := Finite.injective_iff_surjective.mp hπ_inj
  -- `s₂` hits every color `j ≠ colH h` inside `H.erase h`, forcing `c s₂ = π (colH h)`.
  have hc2 : c ⟨s₂, hs₂_in⟩ = π (colH ⟨h, hhH⟩) := by
    obtain ⟨j, hj⟩ := hπ_surj (c ⟨s₂, hs₂_in⟩)
    have hjeq : j = colH ⟨h, hhH⟩ := by
      by_contra hjne
      obtain ⟨x, hxcol, hsx⟩ := hs₂_spec.2 j
      have hxne : x.1 ≠ h := fun heq => hjne (by
        have hx_eq : x = ⟨h, hhH⟩ := Subtype.ext heq
        rw [← hxcol, hx_eq])
      have hx_er : x.1 ∈ H.erase h := Finset.mem_erase.mpr ⟨hxne, x.2⟩
      have h1 : c ⟨x.1, hH'_in ⟨x.1, hx_er⟩⟩ = π (colH x) := hπ_eq ⟨x.1, hx_er⟩
      rw [hxcol, hj] at h1
      exact c.valid (show (G.induce ({s₁, h} : Set (Fin n))ᶜ).Adj ⟨s₂, hs₂_in⟩ ⟨x.1, hH'_in ⟨x.1, hx_er⟩⟩ from hsx) h1.symm
    exact hj.symm.trans (congrArg π hjeq)
  -- Therefore `s₂` has NO neighbor `x ∈ H \ {h}` of color `colH h`.
  have hno_other : ∀ x : H, x.1 ≠ h → colH x = colH ⟨h, hhH⟩ → ¬ G.Adj s₂ x.1 := by
    intro x hxne hxcol hsx
    have hx_er : x.1 ∈ H.erase h := Finset.mem_erase.mpr ⟨hxne, x.2⟩
    have h1 : c ⟨x.1, hH'_in ⟨x.1, hx_er⟩⟩ = π (colH x) := hπ_eq ⟨x.1, hx_er⟩
    rw [hxcol] at h1
    exact c.valid (show (G.induce ({s₁, h} : Set (Fin n))ᶜ).Adj ⟨s₂, hs₂_in⟩ ⟨x.1, hH'_in ⟨x.1, hx_er⟩⟩ from hsx)
      (hc2.trans h1.symm)
  -- Since `s₂` hits color `colH h` in `H`, `s₂` MUST be adjacent to `h`!
  refine ⟨?_, hno_other⟩
  obtain ⟨x, hxcol, hsx⟩ := hs₂_spec.2 (colH ⟨h, hhH⟩)
  by_cases hxne : x.1 = h
  · exact hxne ▸ hsx
  · exact absurd hsx (hno_other x hxne hxcol)

/-- **Theorem 12 (`S_card_eq_two_peel_forces_adj_S`)**:
For ALL `k ≥ 2` and ALL `n ∈ ℕ`, if `H` is uniquely `(k - 2)`-colorable with `S(H) = {s₁, s₂}`
(`s₁ ≠ s₂`), and `h₁, h₂ ∈ H` are adjacent vertices (`G.Adj h₁ h₂`) such that `H₁ = H.erase h₁`
and `H₂ = H₁.erase h₂` are BOTH uniquely `(k - 2)`-colorable under `colH` (e.g. consecutive
removable vertices at the end of a Stiebitz chain), then `h₁` MUST be adjacent to BOTH `s₁` and `s₂`! -/
theorem S_card_eq_two_peel_forces_adj_S {n k : ℕ} (hk : 2 ≤ k) (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (k - 1))
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable (k - 2))
    {H : Finset (Fin n)} {colH : H → Fin (k - 2)}
    (huniq : UniqueMColorable G H colH)
    {s₁ s₂ : Fin n} (hne : s₁ ≠ s₂)
    (hS : rainbowOutside G H colH = {s₁, s₂})
    {h₁ h₂ : Fin n} (hh₁ : h₁ ∈ H) (hh₂ : h₂ ∈ H.erase h₁) (h12 : G.Adj h₁ h₂)
    (hrem₁ : UniqueMColorable G (H.erase h₁) (fun x => colH ⟨x.1, Finset.mem_of_mem_erase x.2⟩))
    (hrem₂ : UniqueMColorable G ((H.erase h₁).erase h₂)
      (fun x => colH ⟨x.1, Finset.mem_of_mem_erase (Finset.mem_of_mem_erase x.2)⟩)) :
    G.Adj s₁ h₁ ∧ G.Adj s₂ h₁ := by
  have hs1_adj : G.Adj s₁ h₁ := by
    by_contra hns1
    have hns2 : ¬ G.Adj s₂ h₁ := by
      intro hs2
      have hS_swap : rainbowOutside G H colH = {s₂, s₁} := by rw [hS, Finset.pair_comm]
      exact hns1 (S_card_eq_two_removable_adj_unique_in_class hk G hnot hdbl huniq hne.symm hS_swap hh₁ hrem₁ hs2).1
    let H₁ := H.erase h₁
    let col₁ : H₁ → Fin (k - 2) := fun x => colH ⟨x.1, Finset.mem_of_mem_erase x.2⟩
    have hs₁_spec := (Finset.mem_filter.mp (by rw [hS]; simp : s₁ ∈ rainbowOutside G H colH)).2
    have hs₂_spec := (Finset.mem_filter.mp (by rw [hS]; simp : s₂ ∈ rainbowOutside G H colH)).2
    have hs₁_in_S1 : s₁ ∈ rainbowOutside G H₁ col₁ := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => hs₁_spec.1 (Finset.mem_of_mem_erase h), ?_⟩
      intro i
      obtain ⟨x, hxcol, hsx⟩ := hs₁_spec.2 i
      have hxne : x.1 ≠ h₁ := fun heq => hns1 (heq ▸ hsx)
      exact ⟨⟨x.1, Finset.mem_erase.mpr ⟨hxne, x.2⟩⟩, hxcol, hsx⟩
    have hs₂_in_S1 : s₂ ∈ rainbowOutside G H₁ col₁ := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => hs₂_spec.1 (Finset.mem_of_mem_erase h), ?_⟩
      intro i
      obtain ⟨x, hxcol, hsx⟩ := hs₂_spec.2 i
      have hxne : x.1 ≠ h₁ := fun heq => hns2 (heq ▸ hsx)
      exact ⟨⟨x.1, Finset.mem_erase.mpr ⟨hxne, x.2⟩⟩, hxcol, hsx⟩
    have hsub : ({s₁, s₂} : Finset (Fin n)) ⊆ rainbowOutside G H₁ col₁ := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hs₁_in_S1
      · exact hs₂_in_S1
    have hle2 := S_card_le_two hk G hnot hdbl hrem₁
    have hS1_eq : rainbowOutside G H₁ col₁ = {s₁, s₂} :=
      (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hne]; exact hle2)).symm
    have hh1_ne_s1 : h₁ ≠ s₁ := fun heq => hs₁_spec.1 (heq ▸ hh₁)
    have hh1_ne_s2 : h₁ ≠ s₂ := fun heq => hs₂_spec.1 (heq ▸ hh₁)
    exact S_card_eq_two_no_O_nbr_of_removable hk G hnot hdbl hrem₁ hne hS1_eq hh₂ hrem₂
      (Finset.notMem_erase h₁ H) hh1_ne_s1 hh1_ne_s2 h12
  exact ⟨hs1_adj, (S_card_eq_two_removable_adj_unique_in_class hk G hnot hdbl huniq hne hS hh₁ hrem₁ hs1_adj).1⟩

/-- **Theorem 13 (`S_card_eq_two_isolated_triangle_outside`)**:
For ALL `k ≥ 2` and ALL `n ∈ ℕ`, if `H` is uniquely `(k - 2)`-colorable with `S(H) = {s₁, s₂}`
(`s₁ ≠ s₂`) and `h ∈ H` is removable (`H' = H.erase h` is still uniquely `(k - 2)`-colorable)
with `G.Adj s₁ h`, then peeling `h` yields `H' = H.erase h` such that:
  1. `{h, s₁, s₂}` is a triangle outside `H'` (`G.Adj s₁ s₂ ∧ G.Adj s₁ h ∧ G.Adj s₂ h`),
  2. `rainbowOutside G H' colH' = ∅` (`S(H') = ∅`), and
  3. EVERY edge in `G - H'` lies inside `{h, s₁, s₂}` (so `V \ (H' ∪ {h, s₁, s₂})` is an
     independent set with ZERO edges to `{h, s₁, s₂}`)! -/
theorem S_card_eq_two_isolated_triangle_outside {n k : ℕ} (hk : 2 ≤ k) (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (k - 1))
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable (k - 2))
    {H : Finset (Fin n)} {colH : H → Fin (k - 2)}
    (huniq : UniqueMColorable G H colH)
    {s₁ s₂ : Fin n} (hne : s₁ ≠ s₂)
    (hS : rainbowOutside G H colH = {s₁, s₂})
    {h : Fin n} (hhH : h ∈ H)
    (hrem : UniqueMColorable G (H.erase h) (fun x => colH ⟨x.1, Finset.mem_of_mem_erase x.2⟩))
    (hs1h : G.Adj s₁ h) :
    G.Adj s₁ s₂ ∧ G.Adj s₁ h ∧ G.Adj s₂ h ∧
    rainbowOutside G (H.erase h) (fun x => colH ⟨x.1, Finset.mem_of_mem_erase x.2⟩) = ∅ ∧
    ∀ x y : Fin n, x ∉ H.erase h → y ∉ H.erase h → G.Adj x y →
      x ∈ ({h, s₁, s₂} : Finset (Fin n)) ∧ y ∈ ({h, s₁, s₂} : Finset (Fin n)) := by
  have ⟨hs12, hall⟩ := S_card_eq_two_unique_edge hk G hnot hdbl huniq hne hS
  have ⟨hs2h, _⟩ := S_card_eq_two_removable_adj_unique_in_class hk G hnot hdbl huniq hne hS hhH hrem hs1h
  have hs₁H : s₁ ∉ H := (Finset.mem_filter.mp (by rw [hS]; simp : s₁ ∈ rainbowOutside G H colH)).2.1
  have hs₂H : s₂ ∉ H := (Finset.mem_filter.mp (by rw [hS]; simp : s₂ ∈ rainbowOutside G H colH)).2.1
  have hs₁H' : s₁ ∉ H.erase h := fun hm => hs₁H (Finset.mem_of_mem_erase hm)
  have hs₂H' : s₂ ∉ H.erase h := fun hm => hs₂H (Finset.mem_of_mem_erase hm)
  have hhH' : h ∉ H.erase h := Finset.notMem_erase h H
  have hS'_empty : rainbowOutside G (H.erase h) (fun x => colH ⟨x.1, Finset.mem_of_mem_erase x.2⟩) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro z hz
    have h1 := S_subset_every_outside_edge G hdbl hrem hs₁H' hs₂H' hs12 hz
    have h2 := S_subset_every_outside_edge G hdbl hrem hs₁H' hhH' hs1h hz
    have h3 := S_subset_every_outside_edge G hdbl hrem hs₂H' hhH' hs2h hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2 h3
    rcases h1 with rfl | rfl
    · rcases h3 with h12 | h1h
      · exact hne h12
      · exact hs₁H (h1h ▸ hhH)
    · rcases h2 with h21 | h2h
      · exact hne h21.symm
      · exact hs₂H (h2h ▸ hhH)
  refine ⟨hs12, hs1h, hs2h, hS'_empty, ?_⟩
  intro x y hxH' hyH' hxy
  by_cases hxh : x = h
  · by_cases hyh : y = h
    · exact absurd (hxh.trans hyh.symm) hxy.ne
    · have hyH : y ∉ H := fun hm => hyH' (Finset.mem_erase.mpr ⟨hyh, hm⟩)
      have hy_s : y = s₁ ∨ y = s₂ := by
        by_contra hneither
        push Not at hneither
        exact S_card_eq_two_no_O_nbr_of_removable hk G hnot hdbl huniq hne hS hhH hrem hyH hneither.1 hneither.2 (hxh ▸ hxy).symm
      rcases hy_s with rfl | rfl <;> simp [hxh]
  · have hxH : x ∉ H := fun hm => hxH' (Finset.mem_erase.mpr ⟨hxh, hm⟩)
    by_cases hyh : y = h
    · have hx_s : x = s₁ ∨ x = s₂ := by
        by_contra hneither
        push Not at hneither
        exact S_card_eq_two_no_O_nbr_of_removable hk G hnot hdbl huniq hne hS hhH hrem hxH hneither.1 hneither.2 (hyh ▸ hxy)
      rcases hx_s with rfl | rfl <;> simp [hyh]
    · have hyH : y ∉ H := fun hm => hyH' (Finset.mem_erase.mpr ⟨hyh, hm⟩)
      rcases hall x y hxH hyH hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

/-- **Theorem 14 (`triangle_outside_no_removable_edge_touching_missed`)**:
For ALL `k ≥ 4` and ALL `n ∈ ℕ`, if `H'` is uniquely `(k - 2)`-colorable under `colH'` and
`{t₁, t₂, t₃}` is a triangle outside `H'` whose 3 vertices all hit every color `m ≠ c₀` in `H'`
(the exact output of Theorem 13!), then NO edge `u v` inside `H'` with `colH' u = c₀` can be
removed while keeping `(H'.erase u).erase v` uniquely `(k - 2)`-colorable!
(In `G - {u, v}`, all 3 vertices of the triangle `{t₁, t₂, t₃}` would be squeezed into the 2 colors
`{π c₀, π (colH' v)}`!) -/
theorem triangle_outside_no_removable_edge_touching_missed {n k : ℕ} (hk : 4 ≤ k)
    (G : SimpleGraph (Fin n))
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable (k - 2))
    {H' : Finset (Fin n)} {colH' : H' → Fin (k - 2)} {c₀ : Fin (k - 2)}
    {t₁ t₂ t₃ : Fin n}
    (ht₁ : t₁ ∉ H') (ht₂ : t₂ ∉ H') (ht₃ : t₃ ∉ H')
    (h12 : G.Adj t₁ t₂) (h13 : G.Adj t₁ t₃) (h23 : G.Adj t₂ t₃)
    (hhit₁ : ∀ m : Fin (k - 2), m ≠ c₀ → ∃ x : H', colH' x = m ∧ G.Adj t₁ x.1)
    (hhit₂ : ∀ m : Fin (k - 2), m ≠ c₀ → ∃ x : H', colH' x = m ∧ G.Adj t₂ x.1)
    (hhit₃ : ∀ m : Fin (k - 2), m ≠ c₀ → ∃ x : H', colH' x = m ∧ G.Adj t₃ x.1)
    {u v : Fin n} (hu : u ∈ H') (hv : v ∈ H') (huv : G.Adj u v)
    (hcol_u : colH' ⟨u, hu⟩ = c₀)
    (hrem : UniqueMColorable G ((H'.erase u).erase v)
      (fun x => colH' ⟨x.1, Finset.mem_of_mem_erase (Finset.mem_of_mem_erase x.2)⟩)) :
    False := by
  have _ := hk
  obtain ⟨c⟩ := hdbl huv
  let H'' := (H'.erase u).erase v
  have hH''_in : ∀ x : H'', x.1 ∈ ({u, v} : Set (Fin n))ᶜ := by
    intro x hx
    rcases hx with hxu | hxv
    · exact (Finset.mem_erase.mp (Finset.mem_erase.mp x.2).2).1 hxu
    · exact (Finset.mem_erase.mp x.2).1 hxv
  have ht₁_in : t₁ ∈ ({u, v} : Set (Fin n))ᶜ := by
    intro h; rcases h with rfl | rfl; exact ht₁ hu; exact ht₁ hv
  have ht₂_in : t₂ ∈ ({u, v} : Set (Fin n))ᶜ := by
    intro h; rcases h with rfl | rfl; exact ht₂ hu; exact ht₂ hv
  have ht₃_in : t₃ ∈ ({u, v} : Set (Fin n))ᶜ := by
    intro h; rcases h with rfl | rfl; exact ht₃ hu; exact ht₃ hv
  let cH'' : (G.induce (H'' : Set (Fin n))).Coloring (Fin (k - 2)) :=
    Coloring.mk (fun x => c ⟨x.1, hH''_in x⟩)
      (fun {a b} hab => c.valid (show (G.induce ({u, v} : Set (Fin n))ᶜ).Adj ⟨a.1, hH''_in a⟩ ⟨b.1, hH''_in b⟩ from hab))
  obtain ⟨π, hπ_inj, hπ_eq⟩ := hrem.2 cH''
  have hπ_surj : Function.Surjective π := Finite.injective_iff_surjective.mp hπ_inj
  let c₁ : Fin (k - 2) := colH' ⟨v, hv⟩
  have htwo : ∀ (t : Fin n) (ht_in : t ∈ ({u, v} : Set (Fin n))ᶜ),
      (∀ m : Fin (k - 2), m ≠ c₀ → ∃ x : H', colH' x = m ∧ G.Adj t x.1) →
      c ⟨t, ht_in⟩ = π c₀ ∨ c ⟨t, ht_in⟩ = π c₁ := by
    intro t ht_in hhit
    obtain ⟨m, hm⟩ := hπ_surj (c ⟨t, ht_in⟩)
    by_cases hm0 : m = c₀
    · exact Or.inl (hm.symm.trans (congrArg π hm0))
    · by_cases hm1 : m = c₁
      · exact Or.inr (hm.symm.trans (congrArg π hm1))
      · exfalso
        obtain ⟨x, hxcol, htx⟩ := hhit m hm0
        have hxu : x.1 ≠ u := fun heq => hm0 (by
          have : x = ⟨u, hu⟩ := Subtype.ext heq; rw [← hxcol, this, hcol_u])
        have hxv : x.1 ≠ v := fun heq => hm1 (by
          have : x = ⟨v, hv⟩ := Subtype.ext heq; rw [← hxcol, this])
        have hxH'' : x.1 ∈ H'' := Finset.mem_erase.mpr ⟨hxv, Finset.mem_erase.mpr ⟨hxu, x.2⟩⟩
        have h1 : c ⟨x.1, hH''_in ⟨x.1, hxH''⟩⟩ = π (colH' x) := hπ_eq ⟨x.1, hxH''⟩
        rw [hxcol, hm] at h1
        exact c.valid (show (G.induce ({u, v} : Set (Fin n))ᶜ).Adj ⟨t, ht_in⟩ ⟨x.1, hH''_in ⟨x.1, hxH''⟩⟩ from htx) h1.symm
  have c12 : c ⟨t₁, ht₁_in⟩ ≠ c ⟨t₂, ht₂_in⟩ :=
    c.valid (show (G.induce ({u, v} : Set (Fin n))ᶜ).Adj ⟨t₁, ht₁_in⟩ ⟨t₂, ht₂_in⟩ from h12)
  have c13 : c ⟨t₁, ht₁_in⟩ ≠ c ⟨t₃, ht₃_in⟩ :=
    c.valid (show (G.induce ({u, v} : Set (Fin n))ᶜ).Adj ⟨t₁, ht₁_in⟩ ⟨t₃, ht₃_in⟩ from h13)
  have c23 : c ⟨t₂, ht₂_in⟩ ≠ c ⟨t₃, ht₃_in⟩ :=
    c.valid (show (G.induce ({u, v} : Set (Fin n))ᶜ).Adj ⟨t₂, ht₂_in⟩ ⟨t₃, ht₃_in⟩ from h23)
  rcases htwo t₁ ht₁_in hhit₁ with h1 | h1 <;>
  rcases htwo t₂ ht₂_in hhit₂ with h2 | h2 <;>
  rcases htwo t₃ ht₃_in hhit₃ with h3 | h3 <;>
  exact absurd (by simp_all) (by tauto)

end Erdos628MaxUniqueCol
