import Mathlib

-- General-k Domination, Outside-Triangle & Cutset-Edge Theorems for ALL k ≥ 3 (Erdős Problem #628):
--
-- For EVERY k-chromatic double-critical graph G (`¬ G.Colorable (k - 1)`,
-- `∀ ab, (G - {a, b}).Colorable (k - 2)`):
--   1. (no_dominated_vertex): For ALL k ≥ 3 and ALL n ∈ ℕ, no non-isolated vertex `w` can be
--      dominated by another vertex `u ≠ w` (i.e. `N(w) ⊆ N(u)` is impossible!).
--   2. (outside_every_vertex_in_triangle): For ALL k ≥ 3, ALL n ∈ ℕ, and EVERY vertex `u`,
--      EVERY non-isolated vertex `w ∈ B(u) = V \ N[u]` lies in a TRIANGLE `{w, z, x} ⊆ B(u)`!
--   3. (outside_min_deg_ge_two): For ALL k ≥ 3 and ALL n ∈ ℕ, if `δ(G) ≥ 1`, then `δ(G[B(u)]) ≥ 2`!
--   4. (cutset_side_has_edge_of_delta): Whenever `δ(G) ≥ k` and a cutset `T` satisfies `|T| ≤ k - 1`,
--      EVERY nonempty side `A` separated by `T` automatically contains an edge (eliminating the
--      edge-in-side hypothesis from `Erdos628_cutset_structure.lean` for all clique-plus-one cutsets!).

namespace Erdos628UnconditionalConnectivity

open Finset SimpleGraph
open scoped Classical

/-- General-`k` common-color lemma: in any `(k - 2)`-coloring of `G - {u, v}`, every color
appears on a common neighbor of `u` and `v`. -/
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

/-- **Theorem 1 (`no_dominated_vertex`)**:
In ANY `k`-chromatic double-critical graph (`k ≥ 3`), NO non-isolated vertex `w` can satisfy
`N(w) ⊆ N(u)` for another vertex `u ≠ w`. -/
theorem no_dominated_vertex {n k : ℕ} (hk : 3 ≤ k) (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (k - 1))
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable (k - 2))
    {u w : Fin n} (huw : u ≠ w) (hdeg : ∃ v : Fin n, G.Adj w v)
    (hdom : ∀ x : Fin n, G.Adj w x → G.Adj u x) : False := by
  obtain ⟨v, hwv⟩ := hdeg
  obtain ⟨c⟩ := hdbl hwv
  -- Note `u ≠ w` and `u ≠ v` (since `G.Adj w v` ⇒ `G.Adj u v`, so `u ≠ v`).
  have huv : G.Adj u v := hdom v hwv
  have hu_in : u ∈ ({w, v} : Set (Fin n))ᶜ := by
    simp [huw, huv.ne]
  -- Extend `c` to a `(k - 1)`-coloring of `G` by giving `v` color `k - 2` and `w` color `c(u)`!
  apply hnot
  let d : Fin n → Fin (k - 1) := fun x =>
    if hx : x ∈ ({w, v} : Set (Fin n))ᶜ then ⟨(c ⟨x, hx⟩).val, by have := (c ⟨x, hx⟩).isLt; omega⟩
    else if x = v then ⟨k - 2, by omega⟩
    else ⟨(c ⟨u, hu_in⟩).val, by have := (c ⟨u, hu_in⟩).isLt; omega⟩
  have hd_mem : ∀ (x : Fin n) (hx : x ∈ ({w, v} : Set (Fin n))ᶜ),
      d x = ⟨(c ⟨x, hx⟩).val, by have := (c ⟨x, hx⟩).isLt; omega⟩ := by
    intro x hx; dsimp only [d]; rw [dif_pos hx]
  have hd_v : d v = ⟨k - 2, by omega⟩ := by
    have hvnot : v ∉ ({w, v} : Set (Fin n))ᶜ := by simp
    dsimp only [d]; rw [dif_neg hvnot, if_pos rfl]
  have hd_w : d w = ⟨(c ⟨u, hu_in⟩).val, by have := (c ⟨u, hu_in⟩).isLt; omega⟩ := by
    have hwnot : w ∉ ({w, v} : Set (Fin n))ᶜ := by simp
    dsimp only [d]; rw [dif_neg hwnot, if_neg hwv.ne]
  have hw_prop : ∀ x : Fin n, G.Adj w x → d w ≠ d x := by
    intro x hwx
    rw [hd_w]
    by_cases hxv : x = v
    · subst hxv; rw [hd_v]
      intro he; have hv := congrArg Fin.val he; dsimp at hv; have := (c ⟨u, hu_in⟩).isLt; omega
    · have hx_in : x ∈ ({w, v} : Set (Fin n))ᶜ := by simp [hwx.ne.symm, hxv]
      rw [hd_mem x hx_in]
      intro he; have hv := congrArg Fin.val he; dsimp at hv
      have hux : G.Adj u x := hdom x hwx
      exact c.valid (show (G.induce ({w, v} : Set (Fin n))ᶜ).Adj ⟨u, hu_in⟩ ⟨x, hx_in⟩ from hux)
        (Fin.ext hv)
  have hv_prop : ∀ x : Fin n, G.Adj v x → d v ≠ d x := by
    intro x hvx
    rw [hd_v]
    by_cases hxw : x = w
    · subst hxw; rw [hd_w]
      intro he; have hv := congrArg Fin.val he; dsimp at hv; have := (c ⟨u, hu_in⟩).isLt; omega
    · have hx_in : x ∈ ({w, v} : Set (Fin n))ᶜ := by simp [hxw, hvx.ne.symm]
      rw [hd_mem x hx_in]
      intro he; have hv := congrArg Fin.val he; dsimp at hv; have := (c ⟨x, hx_in⟩).isLt; omega
  refine ⟨Coloring.mk d ?_⟩
  intro p q hpq
  by_cases hpw : p = w
  · subst hpw; exact hw_prop q hpq
  by_cases hpv : p = v
  · subst hpv; exact hv_prop q hpq
  by_cases hqw : q = w
  · subst hqw; exact (hw_prop p hpq.symm).symm
  by_cases hqv : q = v
  · subst hqv; exact (hv_prop p hpq.symm).symm
  have hp_in : p ∈ ({w, v} : Set (Fin n))ᶜ := by simp [hpw, hpv]
  have hq_in : q ∈ ({w, v} : Set (Fin n))ᶜ := by simp [hqw, hqv]
  rw [hd_mem p hp_in, hd_mem q hq_in]
  intro he; have hv := congrArg Fin.val he; dsimp at hv
  exact c.valid (show (G.induce ({w, v} : Set (Fin n))ᶜ).Adj ⟨p, hp_in⟩ ⟨q, hq_in⟩ from hpq) (Fin.ext hv)

/-- **Theorem 2 (`outside_every_vertex_in_triangle`)**:
For ALL `k ≥ 3`, ALL `n ∈ ℕ`, and EVERY vertex `u`, EVERY non-isolated vertex
`w ∈ B(u) = {v | v ≠ u ∧ ¬ G.Adj u v}` lies in a TRIANGLE `{w, z, x} ⊆ B(u)`! -/
theorem outside_every_vertex_in_triangle {n k : ℕ} (hk : 3 ≤ k) (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (k - 1))
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable (k - 2))
    (u w : Fin n) (huw : u ≠ w) (hnadj : ¬ G.Adj u w) (hdeg : ∃ v : Fin n, G.Adj w v) :
    ∃ z x : Fin n,
      z ≠ u ∧ ¬ G.Adj u z ∧ x ≠ u ∧ ¬ G.Adj u x ∧
      G.Adj w z ∧ G.Adj w x ∧ G.Adj z x := by
  -- By `no_dominated_vertex`, `w` has a neighbor `z` NOT adjacent to `u`.
  have hex_z : ∃ z : Fin n, G.Adj w z ∧ ¬ G.Adj u z := by
    by_contra hno
    push Not at hno
    exact no_dominated_vertex hk G hnot hdbl huw hdeg hno
  obtain ⟨z, hwz, hnuz⟩ := hex_z
  have hzu : z ≠ u := fun h => hnadj (h ▸ hwz.symm)
  -- In a `(k - 2)`-coloring `c` of `G - {w, z}`, find a common neighbor `x` of `w, z` with `c(x) = c(u)`.
  obtain ⟨c⟩ := hdbl hwz
  have hu_in : u ∈ ({w, z} : Set (Fin n))ᶜ := by simp [huw, hzu.symm]
  obtain ⟨x, hx_in, hwx, hzx, hcx⟩ :=
    common_color_in_every_col (by omega) G hnot hwz c (c ⟨u, hu_in⟩)
  have hxu : x ≠ u := fun h => hnadj (h ▸ hwx.symm)
  have hnux : ¬ G.Adj u x := fun hux =>
    c.valid (show (G.induce ({w, z} : Set (Fin n))ᶜ).Adj ⟨u, hu_in⟩ ⟨x, hx_in⟩ from hux) hcx.symm
  exact ⟨z, x, hzu, hnuz, hxu, hnux, hwz, hwx, hzx⟩

/-- **Corollary 3 (`outside_min_deg_ge_two`)**:
If `δ(G) ≥ 1`, then for EVERY vertex `u` and EVERY `w ∈ B(u) = V \ N[u]`,
`w` has at least `2` neighbors inside `B(u)` (`δ(G[B(u)]) ≥ 2`). -/
theorem outside_min_deg_ge_two {n k : ℕ} (hk : 3 ≤ k) (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (k - 1))
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable (k - 2))
    (u w : Fin n) (huw : u ≠ w) (hnadj : ¬ G.Adj u w) (hdeg : ∃ v : Fin n, G.Adj w v) :
    2 ≤ (Finset.univ.filter (fun v : Fin n => v ≠ u ∧ ¬ G.Adj u v ∧ G.Adj w v)).card := by
  obtain ⟨z, x, hzu, hnuz, hxu, hnux, hwz, hwx, hzx⟩ :=
    outside_every_vertex_in_triangle hk G hnot hdbl u w huw hnadj hdeg
  have hsub : ({z, x} : Finset (Fin n)) ⊆
      Finset.univ.filter (fun v : Fin n => v ≠ u ∧ ¬ G.Adj u v ∧ G.Adj w v) := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzu, hnuz, hwz⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxu, hnux, hwx⟩
  have hle := Finset.card_le_card hsub
  rw [Finset.card_pair hzx.ne] at hle
  exact hle

/-- **Theorem 4 (`cutset_side_has_edge_of_delta`)**:
Whenever `δ(G) ≥ k` and a vertex cut `T` of size `|T| ≤ k - 1` separates `A` from `B`
(`A ∪ B ∪ T = univ`, no edges between `A` and `B`), EVERY nonempty side `A` automatically
contains an edge! (Eliminating `hA_edge`, `hB_edge` from `Erdos628_cutset_structure.lean`!) -/
theorem cutset_side_has_edge_of_delta {n k : ℕ} (hk : 1 ≤ k) (G : SimpleGraph (Fin n))
    (hdelta : ∀ v : Fin n, k ≤ (Finset.univ.filter (fun w : Fin n => G.Adj v w)).card)
    (A B T : Finset (Fin n))
    (hTcard : T.card ≤ k - 1)
    (hcover : ∀ v : Fin n, v ∈ A ∨ v ∈ B ∨ v ∈ T)
    (hno_edge : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b)
    (hAne : A.Nonempty) :
    ∃ a₁ ∈ A, ∃ a₂ ∈ A, G.Adj a₁ a₂ := by
  obtain ⟨a, haA⟩ := hAne
  let Na := Finset.univ.filter (fun w : Fin n => G.Adj a w)
  have hNa_card : k ≤ Na.card := hdelta a
  -- If `Na ⊆ T`, then `k ≤ Na.card ≤ T.card ≤ k - 1`, impossible!
  have hnot_sub : ¬ Na ⊆ T := by
    intro hsub
    have hle : Na.card ≤ T.card := Finset.card_le_card hsub
    omega
  obtain ⟨w, hwNa, hwT⟩ := Finset.not_subset.mp hnot_sub
  have haw : G.Adj a w := (Finset.mem_filter.mp hwNa).2
  rcases hcover w with hwA | hwB | hwT'
  · exact ⟨a, haA, w, hwA, haw⟩
  · exact absurd haw (hno_edge a haA w hwB)
  · exact absurd hwT' hwT

end Erdos628UnconditionalConnectivity
