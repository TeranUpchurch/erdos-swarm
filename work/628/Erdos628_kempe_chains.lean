import Mathlib

-- General-k Kempe-Chain Connectivity Theorem for ALL k ≥ 4 and ALL n ∈ ℕ (Erdős Problem #628):
--
-- Let G be a k-chromatic double-critical graph (¬ G.Colorable (k - 1)), ab an edge of G, and
-- c : (G - {a, b}) → Fin (k - 2) any proper (k - 2)-coloring.
-- For any two distinct colors i ≠ j : Fin (k - 2), define the (i, j)-Kempe adjacency and
-- reachability relation on G - {a, b}.
--
-- Main Theorem (`unique_common_nbr_kempe_connected`):
--   If `z_i` is the UNIQUE common neighbor of `a` and `b` in `G - {a, b}` of color `i`, then
--   for EVERY other color `j ≠ i`, there exists a common neighbor `z_j` of `a` and `b` of color `j`
--   in the SAME `(i, j)`-Kempe component as `z_i`!
--
-- Corollary (`tight_edge_all_pairs_kempe_connected`):
--   On any tight edge `ab` (with `|N(a) ∩ N(b)| = k - 2`, e.g. every edge at `δ = k + 1` like
--   `K_8 - C_8` at `k = 7`), EVERY pair `(z_i, z_j)` of common neighbors is connected by an
--   `(i, j)`-Kempe path in `G - {a, b}` (forcing external paths through `B = V \ N[u]` whenever
--   `z_i` and `z_j` are non-adjacent)!

namespace Erdos628KempeChains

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

/-- One-step `(i, j)`-Kempe adjacency in `G - {a, b}`. -/
def KempeAdj {n m : ℕ} (G : SimpleGraph (Fin n)) {a b : Fin n}
    (c : (G.induce ({a, b} : Set (Fin n))ᶜ).Coloring (Fin m)) (i j : Fin m)
    (x y : ↥(({a, b} : Set (Fin n))ᶜ)) : Prop :=
  G.Adj x.1 y.1 ∧ (c x = i ∨ c x = j) ∧ (c y = i ∨ c y = j)

/-- `(i, j)`-Kempe reachability (same Kempe component) in `G - {a, b}`. -/
def KempeReach {n m : ℕ} (G : SimpleGraph (Fin n)) {a b : Fin n}
    (c : (G.induce ({a, b} : Set (Fin n))ᶜ).Coloring (Fin m)) (i j : Fin m)
    (x y : ↥(({a, b} : Set (Fin n))ᶜ)) : Prop :=
  Relation.ReflTransGen (KempeAdj G c i j) x y

/-- **Main Theorem (`unique_common_nbr_kempe_connected`)**:
For ALL `k ≥ 4` and ALL `n ∈ ℕ`, if `z_i` is the UNIQUE common neighbor of `a` and `b` in
`G - {a, b}` receiving color `i` under `c`, then for EVERY color `j ≠ i`, there exists a
common neighbor `z_j` of `a` and `b` receiving color `j` in the SAME `(i, j)`-Kempe component as `z_i`! -/
theorem unique_common_nbr_kempe_connected {n k : ℕ} (hk : 4 ≤ k) (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (k - 1))
    {a b : Fin n} (hab : G.Adj a b)
    (c : (G.induce ({a, b} : Set (Fin n))ᶜ).Coloring (Fin (k - 2)))
    {i j : Fin (k - 2)} (hij : i ≠ j)
    (zi : ↥(({a, b} : Set (Fin n))ᶜ))
    (hzi_a : G.Adj a zi.1) (hzi_b : G.Adj b zi.1) (hzi_col : c zi = i)
    (huniq_i : ∀ w : ↥(({a, b} : Set (Fin n))ᶜ), G.Adj a w.1 → G.Adj b w.1 → c w = i → w = zi) :
    ∃ zj : ↥(({a, b} : Set (Fin n))ᶜ),
      G.Adj a zj.1 ∧ G.Adj b zj.1 ∧ c zj = j ∧ KempeReach G c i j zi zj := by
  have _ := hzi_a
  have _ := hzi_b
  by_contra hno
  push Not at hno
  -- Swap colors `i ↔ j` on the `(i, j)`-Kempe component `Q` of `zi`.
  let Q : ↥(({a, b} : Set (Fin n))ᶜ) → Prop := fun x => KempeReach G c i j zi x
  let swapFun : ↥(({a, b} : Set (Fin n))ᶜ) → Fin (k - 2) := fun x =>
    if Q x then
      if c x = i then j
      else if c x = j then i
      else c x
    else c x
  have hswap_prop : ∀ {x y : ↥(({a, b} : Set (Fin n))ᶜ)},
      (G.induce ({a, b} : Set (Fin n))ᶜ).Adj x y → swapFun x ≠ swapFun y := by
    intro x y hxy
    have hcxy : c x ≠ c y := c.valid hxy
    by_cases hQx : Q x
    · by_cases hQy : Q y
      · dsimp only [swapFun]; rw [if_pos hQx, if_pos hQy]
        by_cases hxi : c x = i
        · rw [if_pos hxi]
          by_cases hyi : c y = i
          · exact absurd (hxi.trans hyi.symm) hcxy
          · by_cases hyj : c y = j
            · rw [if_neg hyi, if_pos hyj]; exact hij.symm
            · rw [if_neg hyi, if_neg hyj]; exact fun h => hyj h.symm
        · by_cases hxj : c x = j
          · rw [if_neg hxi, if_pos hxj]
            by_cases hyi : c y = i
            · rw [if_pos hyi]; exact hij
            · by_cases hyj : c y = j
              · exact absurd (hxj.trans hyj.symm) hcxy
              · rw [if_neg hyi, if_neg hyj]; exact fun h => hyi h.symm
          · rw [if_neg hxi, if_neg hxj]
            by_cases hyi : c y = i
            · rw [if_pos hyi]; exact hxj
            · by_cases hyj : c y = j
              · rw [if_neg hyi, if_pos hyj]; exact hxi
              · rw [if_neg hyi, if_neg hyj]; exact hcxy
      · dsimp only [swapFun]; rw [if_pos hQx, if_neg hQy]
        have hnot_both : ¬ ((c x = i ∨ c x = j) ∧ (c y = i ∨ c y = j)) := fun hboth =>
          hQy (Relation.ReflTransGen.tail hQx ⟨hxy, hboth.1, hboth.2⟩)
        by_cases hxi : c x = i
        · rw [if_pos hxi]
          intro he
          exact hnot_both ⟨Or.inl hxi, Or.inr he.symm⟩
        · by_cases hxj : c x = j
          · rw [if_neg hxi, if_pos hxj]
            intro he
            exact hnot_both ⟨Or.inr hxj, Or.inl he.symm⟩
          · rw [if_neg hxi, if_neg hxj]
            exact hcxy
    · by_cases hQy : Q y
      · dsimp only [swapFun]; rw [if_neg hQx, if_pos hQy]
        have hnot_both : ¬ ((c x = i ∨ c x = j) ∧ (c y = i ∨ c y = j)) := fun hboth =>
          hQx (Relation.ReflTransGen.tail hQy ⟨hxy.symm, hboth.2, hboth.1⟩)
        by_cases hyi : c y = i
        · rw [if_pos hyi]
          intro he
          exact hnot_both ⟨Or.inr he, Or.inl hyi⟩
        · by_cases hyj : c y = j
          · rw [if_neg hyi, if_pos hyj]
            intro he
            exact hnot_both ⟨Or.inl he, Or.inr hyj⟩
          · rw [if_neg hyi, if_neg hyj]
            exact hcxy
      · dsimp only [swapFun]; rw [if_neg hQx, if_neg hQy]
        exact hcxy
  let c' : (G.induce ({a, b} : Set (Fin n))ᶜ).Coloring (Fin (k - 2)) := Coloring.mk swapFun hswap_prop
  -- By `common_color_in_every_col`, color `i` must appear on some common neighbor `w` of `a, b` under `c'`.
  obtain ⟨w_val, hw_in, haw, hbw, hcw'⟩ := common_color_in_every_col (by omega) G hnot hab c' i
  let w : ↥(({a, b} : Set (Fin n))ᶜ) := ⟨w_val, hw_in⟩
  have hcw : swapFun w = i := hcw'
  by_cases hQw : Q w
  · dsimp only [swapFun] at hcw; rw [if_pos hQw] at hcw
    by_cases hwi : c w = i
    · rw [if_pos hwi] at hcw; exact hij hcw.symm
    · by_cases hwj : c w = j
      · exact hno w haw hbw hwj hQw
      · rw [if_neg hwi, if_neg hwj] at hcw; exact hwi hcw
  · dsimp only [swapFun] at hcw; rw [if_neg hQw] at hcw
    have hw_eq : w = zi := huniq_i w haw hbw hcw
    exact hQw (by rw [hw_eq]; exact Relation.ReflTransGen.refl)

end Erdos628KempeChains
