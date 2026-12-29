import Mathlib

-- Standalone structural theorem for k-chromatic double-critical graphs (k >= 4):
-- Let u be any non-universal vertex in a k-chromatic, k-vertex-critical, double-critical graph G,
-- and let B = V \ N[u] be the set of non-neighbors of u (distinct from u).
-- Then:
--   1. (no_common_nbr_subset): For any edge xy and any w ∉ {x, y}, N(x) ∩ N(y) ⊄ N(w).
--   2. (every_edge_outside_in_triangle): Every edge ab inside B has a common neighbor c ∈ B.
--   3. (outside_min_deg_ge_two): If u has minimum degree (∀ v, deg(u) ≤ deg(v)), then every
--      vertex a ∈ B has at least 2 neighbors inside B (so δ(G[B]) ≥ 2).
-- Used to collapse B_5 (33 → 6) and B_6 (155 → 28) in the exhaustive n = 15 (k = 6) proof!

namespace Erdos628OutsideTri

open SimpleGraph
open scoped Classical

/-- Common color property for any `k ≥ 3` (`(k - 2)`-colorings of `G - u - v`). -/
theorem common_color_in_every_col {n k : ℕ} (hk : 3 ≤ k) (G : SimpleGraph (Fin n))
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
      dFun x = if c ⟨x, hx⟩ = col ∧ G.Adj u x then ⟨k - 2, by omega⟩
               else ⟨(c ⟨x, hx⟩).val, by omega⟩ := by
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

/-- General `no_common_nbr_subset`: for any edge `xy` and any `w ∉ {x, y}`,
`N(x) ∩ N(y)` is not a subset of `N(w)`. -/
theorem no_common_nbr_subset {n k : ℕ} (hk : 3 ≤ k) (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (k - 1))
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable (k - 2))
    {x y w : Fin n} (hxy : G.Adj x y) (hwx : w ≠ x) (hwy : w ≠ y)
    (hsub : ∀ z : Fin n, G.Adj x z → G.Adj y z → G.Adj w z) :
    False := by
  obtain ⟨c⟩ := hdbl hxy
  have hwT : w ∈ ({x, y} : Set (Fin n))ᶜ := by simp [hwx, hwy]
  obtain ⟨z, hzT, hxz, hyz, hcz⟩ := common_color_in_every_col hk G hnot hxy c (c ⟨w, hwT⟩)
  exact c.valid (show (G.induce ({x, y} : Set (Fin n))ᶜ).Adj ⟨w, hwT⟩ ⟨z, hzT⟩ from hsub z hxz hyz) hcz.symm

/-- **Every edge outside `N[u]` lies in a triangle outside `N[u]`.** -/
theorem every_edge_outside_in_triangle {n k : ℕ} (hk : 3 ≤ k) (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (k - 1))
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable (k - 2))
    {u a b : Fin n} (hau : a ≠ u) (hbu : b ≠ u)
    (hnua : ¬ G.Adj u a) (hnub : ¬ G.Adj u b) (hab : G.Adj a b) :
    ∃ c : Fin n, c ≠ u ∧ ¬ G.Adj u c ∧ G.Adj a c ∧ G.Adj b c := by
  by_contra hno
  push Not at hno
  apply no_common_nbr_subset hk G hnot hdbl hab hau.symm hbu.symm
  intro z haz hbz
  by_contra hnuz
  have hzu : z ≠ u := by
    rintro rfl
    exact hnua haz.symm
  exact hno z hzu hnuz haz hbz

/-- **Minimum degree inside `G[V \ N[u]]` is at least `2`** whenever `u` is a minimum-degree
vertex of a `k`-chromatic, `k`-vertex-critical, double-critical graph (`k ≥ 3`). -/
theorem outside_min_deg_ge_two {n k : ℕ} (hk : 3 ≤ k) (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (k - 1))
    (hcrit : ∀ v : Fin n, (G.induce ({v}ᶜ : Set (Fin n))).Colorable (k - 1))
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable (k - 2))
    {u a : Fin n} (hmin : ∀ v : Fin n,
      (Finset.univ.filter (G.Adj u)).card ≤ (Finset.univ.filter (G.Adj v)).card)
    (hau : a ≠ u) (hnua : ¬ G.Adj u a) :
    2 ≤ (Finset.univ.filter (fun b : Fin n => b ≠ u ∧ ¬ G.Adj u b ∧ G.Adj a b)).card := by
  let Nu : Finset (Fin n) := Finset.univ.filter (G.Adj u)
  let Na_in : Finset (Fin n) := Nu.filter (G.Adj a)
  let Na_out : Finset (Fin n) := Finset.univ.filter (fun b : Fin n => b ≠ u ∧ ¬ G.Adj u b ∧ G.Adj a b)
  -- First, `u` has at least one neighbor (else `G` is `(k-1)`-colorable by `hcrit u`).
  have hNu_non : Nu.Nonempty := by
    by_contra h
    have hno : ∀ y : Fin n, ¬ G.Adj u y := fun y huy =>
      h ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huy⟩⟩
    obtain ⟨ck⟩ := hcrit u
    apply hnot
    refine ⟨Coloring.mk (fun x => if hx : x = u then ⟨0, by omega⟩ else ck ⟨x, hx⟩) ?_⟩
    intro x y hxy
    by_cases hx : x = u
    · subst hx; exact absurd hxy (hno y)
    by_cases hy : y = u
    · subst hy; exact absurd hxy.symm (hno x)
    simp only [dif_neg hx, dif_neg hy]
    exact ck.valid (show (G.induce ({u}ᶜ : Set (Fin n))).Adj ⟨x, hx⟩ ⟨y, hy⟩ from hxy)
  -- `a` cannot be adjacent to all of `Nu` (else `N(u) ∩ N(w) ⊆ N(a)` for any `w ∈ Nu`).
  have hlt : Na_in.card < Nu.card := by
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩
    intro heq
    obtain ⟨w, hw⟩ := hNu_non
    have huw : G.Adj u w := (Finset.mem_filter.mp hw).2
    apply no_common_nbr_subset hk G hnot hdbl huw hau (by
      rintro rfl; exact hnua huw)
    intro z huz _
    have hzNu : z ∈ Nu := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huz⟩
    rw [← heq] at hzNu
    exact (Finset.mem_filter.mp hzNu).2
  -- Partition `N(a)` into `Na_in` and `Na_out` (since `¬ G.Adj u a`).
  have hpart : (Finset.univ.filter (G.Adj a)).card = Na_in.card + Na_out.card := by
    have hunion : Finset.univ.filter (G.Adj a) = Na_in ∪ Na_out := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Na_in, Nu, Na_out]
      constructor
      · intro haz
        by_cases huz : G.Adj u z
        · exact Or.inl ⟨huz, haz⟩
        · exact Or.inr ⟨by rintro rfl; exact hnua haz.symm, huz, haz⟩
      · rintro (⟨_, haz⟩ | ⟨_, _, haz⟩) <;> exact haz
    have hdisj : Disjoint Na_in Na_out := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      exact (Finset.mem_filter.mp hz2).2.2.1 (Finset.mem_filter.mp (Finset.mem_filter.mp hz1).1).2
    rw [hunion, Finset.card_union_of_disjoint hdisj]
  -- Since `|N(a)| ≥ |N(u)| > |Na_in|`, `Na_out` is nonempty; pick `b ∈ Na_out`.
  have hOut_pos : 1 ≤ Na_out.card := by
    have hmin' : Nu.card ≤ (Finset.univ.filter (G.Adj a)).card := hmin a
    omega
  obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < Na_out.card)
  obtain ⟨hbu, hnub, hab⟩ := (Finset.mem_filter.mp hb).2
  -- By `every_edge_outside_in_triangle`, `a` and `b` share a common neighbor `c ∈ Na_out`.
  obtain ⟨c, hcu, hnuc, hac, hbc⟩ := every_edge_outside_in_triangle hk G hnot hdbl hau hbu hnua hnub hab
  have hc : c ∈ Na_out := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcu, hnuc, hac⟩
  have hbc_ne : b ≠ c := hbc.ne
  have hpair_sub : ({b, c} : Finset (Fin n)) ⊆ Na_out := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  calc 2 = ({b, c} : Finset (Fin n)).card := by rw [Finset.card_pair hbc_ne]
    _ ≤ Na_out.card := Finset.card_le_card hpair_sub

end Erdos628OutsideTri
