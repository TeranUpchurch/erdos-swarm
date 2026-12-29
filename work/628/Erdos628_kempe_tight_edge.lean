import Mathlib

-- General-k Tight-Edge Kempe-Chain Theorem for ALL k ≥ 4 and ALL n ∈ ℕ (Erdős Problem #628):
--
-- An edge `ab` in a `k`-chromatic double-critical graph `G` is **tight** if `|N(a) ∩ N(b)| = k - 2`
-- (the minimum possible, achieved by EVERY edge `uv` at `δ(G) = k + 1` such as `K_8 - C_8` at `k = 7`
-- and `K_{k+1} - C_{k+1}` for all `k ≥ 7`, as well as `(u, 6), (u, 7)` in `H_8` at `k = 6`).
--
-- We prove unconditionally for ALL `k ≥ 4` and ALL `n ∈ ℕ`:
--   1. (tight_edge_unique_color_per_common_nbr): In EVERY `(k - 2)`-coloring `c` of `G - {a, b}`,
--      every color `i : Fin (k - 2)` appears on a UNIQUE common neighbor of `a` and `b`.
--   2. (tight_edge_all_pairs_kempe_connected): For EVERY pair of distinct common neighbors
--      `z₁ ≠ z₂ ∈ N(a) ∩ N(b)`, `z₁` and `z₂` lie in the SAME `(c z₁, c z₂)`-Kempe component of `G - {a, b}`!
--   3. (tight_edge_nonadj_has_other_kempe_nbr): Whenever `z₁, z₂ ∈ N(a) ∩ N(b)` are NON-ADJACENT,
--      `z₁` MUST have a neighbor `w ∈ G - {a, b}` with `w ≠ z₂` and `c w = c z₂`!

namespace Erdos628KempeTightEdge

open Finset SimpleGraph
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

/-- `(i, j)`-Kempe reachability in `G - {a, b}`. -/
def KempeReach {n m : ℕ} (G : SimpleGraph (Fin n)) {a b : Fin n}
    (c : (G.induce ({a, b} : Set (Fin n))ᶜ).Coloring (Fin m)) (i j : Fin m)
    (x y : ↥(({a, b} : Set (Fin n))ᶜ)) : Prop :=
  Relation.ReflTransGen (KempeAdj G c i j) x y

/-- **Theorem 1 (`tight_edge_unique_color_per_common_nbr`)**:
If `ab` is a tight edge (`|N(a) ∩ N(b)| = k - 2`), then in EVERY `(k - 2)`-coloring `c` of
`G - {a, b}`, distinct common neighbors of `a` and `b` receive DISTINCT colors! -/
theorem tight_edge_unique_color_per_common_nbr {n k : ℕ} (hk : 4 ≤ k) (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (k - 1))
    {a b : Fin n} (hab : G.Adj a b)
    (htight : (Finset.univ.filter (fun z : Fin n => G.Adj a z ∧ G.Adj b z)).card = k - 2)
    (c : (G.induce ({a, b} : Set (Fin n))ᶜ).Coloring (Fin (k - 2)))
    {z₁ z₂ : ↥(({a, b} : Set (Fin n))ᶜ)}
    (hz₁a : G.Adj a z₁.1) (hz₁b : G.Adj b z₁.1)
    (hz₂a : G.Adj a z₂.1) (hz₂b : G.Adj b z₂.1)
    (hcol : c z₁ = c z₂) : z₁ = z₂ := by
  let cn := Finset.univ.filter (fun z : Fin n => G.Adj a z ∧ G.Adj b z)
  have hcn_in : ∀ z : cn, z.1 ∈ ({a, b} : Set (Fin n))ᶜ := by
    intro z hz
    have hspec := (Finset.mem_filter.mp z.2).2
    rcases hz with hza | hzb
    · exact hspec.1.ne.symm hza
    · exact hspec.2.ne.symm hzb
  let f : cn → Fin (k - 2) := fun z => c ⟨z.1, hcn_in z⟩
  have hsurj : Function.Surjective f := by
    intro col
    obtain ⟨w, hw_in, haw, hbw, hcw⟩ := common_color_in_every_col (by omega) G hnot hab c col
    exact ⟨⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, haw, hbw⟩⟩, hcw⟩
  let e : cn ≃ Fin (k - 2) := Finset.equivFinOfCardEq htight
  let g : Fin (k - 2) → Fin (k - 2) := fun t => f (e.symm t)
  have hg_surj : Function.Surjective g := fun col => by
    obtain ⟨z, hz⟩ := hsurj col
    exact ⟨e z, by dsimp [g]; rw [e.symm_apply_apply]; exact hz⟩
  have hg_inj : Function.Injective g :=
    ((Fintype.bijective_iff_surjective_and_card g).mpr ⟨hg_surj, rfl⟩).1
  have hinj : Function.Injective f := by
    intro x y hxy
    have h1 : g (e x) = g (e y) := by dsimp [g]; rw [e.symm_apply_apply, e.symm_apply_apply]; exact hxy
    exact e.injective (hg_inj h1)
  have hz₁_mem : z₁.1 ∈ cn := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz₁a, hz₁b⟩
  have hz₂_mem : z₂.1 ∈ cn := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz₂a, hz₂b⟩
  have hfeq : f ⟨z₁.1, hz₁_mem⟩ = f ⟨z₂.1, hz₂_mem⟩ := hcol
  have hval : (⟨z₁.1, hz₁_mem⟩ : cn).1 = (⟨z₂.1, hz₂_mem⟩ : cn).1 := congrArg Subtype.val (hinj hfeq)
  exact Subtype.ext hval

/-- **Theorem 2 (`tight_edge_all_pairs_kempe_connected`)**:
On ANY tight edge `ab` (`|N(a) ∩ N(b)| = k - 2`), for EVERY `(k - 2)`-coloring `c` of `G - {a, b}`
and EVERY pair of distinct common neighbors `z₁ ≠ z₂ ∈ N(a) ∩ N(b)`, `z₁` and `z₂` are connected
by a `(c z₁, c z₂)`-Kempe path in `G - {a, b}`! -/
theorem tight_edge_all_pairs_kempe_connected {n k : ℕ} (hk : 4 ≤ k) (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (k - 1))
    {a b : Fin n} (hab : G.Adj a b)
    (htight : (Finset.univ.filter (fun z : Fin n => G.Adj a z ∧ G.Adj b z)).card = k - 2)
    (c : (G.induce ({a, b} : Set (Fin n))ᶜ).Coloring (Fin (k - 2)))
    {z₁ z₂ : ↥(({a, b} : Set (Fin n))ᶜ)} (hne : z₁ ≠ z₂)
    (hz₁a : G.Adj a z₁.1) (hz₁b : G.Adj b z₁.1)
    (hz₂a : G.Adj a z₂.1) (hz₂b : G.Adj b z₂.1) :
    KempeReach G c (c z₁) (c z₂) z₁ z₂ := by
  let i := c z₁
  let j := c z₂
  have hij : i ≠ j := fun he =>
    hne (tight_edge_unique_color_per_common_nbr hk G hnot hab htight c hz₁a hz₁b hz₂a hz₂b he)
  by_contra hno
  let Q : ↥(({a, b} : Set (Fin n))ᶜ) → Prop := fun x => KempeReach G c i j z₁ x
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
        · rw [if_pos hxi]; intro he; exact hnot_both ⟨Or.inl hxi, Or.inr he.symm⟩
        · by_cases hxj : c x = j
          · rw [if_neg hxi, if_pos hxj]; intro he; exact hnot_both ⟨Or.inr hxj, Or.inl he.symm⟩
          · rw [if_neg hxi, if_neg hxj]; exact hcxy
    · by_cases hQy : Q y
      · dsimp only [swapFun]; rw [if_neg hQx, if_pos hQy]
        have hnot_both : ¬ ((c x = i ∨ c x = j) ∧ (c y = i ∨ c y = j)) := fun hboth =>
          hQx (Relation.ReflTransGen.tail hQy ⟨hxy.symm, hboth.2, hboth.1⟩)
        by_cases hyi : c y = i
        · rw [if_pos hyi]; intro he; exact hnot_both ⟨Or.inr he, Or.inl hyi⟩
        · by_cases hyj : c y = j
          · rw [if_neg hyi, if_pos hyj]; intro he; exact hnot_both ⟨Or.inl he, Or.inr hyj⟩
          · rw [if_neg hyi, if_neg hyj]; exact hcxy
      · dsimp only [swapFun]; rw [if_neg hQx, if_neg hQy]; exact hcxy
  let c' : (G.induce ({a, b} : Set (Fin n))ᶜ).Coloring (Fin (k - 2)) := Coloring.mk swapFun hswap_prop
  obtain ⟨w_val, hw_in, haw, hbw, hcw'⟩ := common_color_in_every_col (by omega) G hnot hab c' i
  let w : ↥(({a, b} : Set (Fin n))ᶜ) := ⟨w_val, hw_in⟩
  have hcw : swapFun w = i := hcw'
  by_cases hQw : Q w
  · dsimp only [swapFun] at hcw; rw [if_pos hQw] at hcw
    by_cases hwi : c w = i
    · rw [if_pos hwi] at hcw; exact hij hcw.symm
    · by_cases hwj : c w = j
      · have hw_eq : w = z₂ :=
          tight_edge_unique_color_per_common_nbr hk G hnot hab htight c haw hbw hz₂a hz₂b hwj
        rw [hw_eq] at hQw
        exact hno hQw
      · rw [if_neg hwi, if_neg hwj] at hcw; exact hwi hcw
  · dsimp only [swapFun] at hcw; rw [if_neg hQw] at hcw
    have hw_eq : w = z₁ :=
      tight_edge_unique_color_per_common_nbr hk G hnot hab htight c haw hbw hz₁a hz₁b hcw
    exact hQw (by rw [hw_eq]; exact Relation.ReflTransGen.refl)

/-- **Theorem 3 (`tight_edge_nonadj_has_other_kempe_nbr`)**:
On ANY tight edge `ab`, if two distinct common neighbors `z₁, z₂ ∈ N(a) ∩ N(b)` are NON-ADJACENT
(`¬ G.Adj z₁ z₂`), then `z₁` MUST have a neighbor `w ∈ G - {a, b}` with `w ≠ z₂` and `c w = c z₂`! -/
theorem tight_edge_nonadj_has_other_kempe_nbr {n k : ℕ} (hk : 4 ≤ k) (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (k - 1))
    {a b : Fin n} (hab : G.Adj a b)
    (htight : (Finset.univ.filter (fun z : Fin n => G.Adj a z ∧ G.Adj b z)).card = k - 2)
    (c : (G.induce ({a, b} : Set (Fin n))ᶜ).Coloring (Fin (k - 2)))
    {z₁ z₂ : ↥(({a, b} : Set (Fin n))ᶜ)} (hne : z₁ ≠ z₂) (hnadj : ¬ G.Adj z₁.1 z₂.1)
    (hz₁a : G.Adj a z₁.1) (hz₁b : G.Adj b z₁.1)
    (hz₂a : G.Adj a z₂.1) (hz₂b : G.Adj b z₂.1) :
    ∃ w : ↥(({a, b} : Set (Fin n))ᶜ), w ≠ z₂ ∧ G.Adj z₁.1 w.1 ∧ c w = c z₂ := by
  have hreach := tight_edge_all_pairs_kempe_connected hk G hnot hab htight c hne hz₁a hz₁b hz₂a hz₂b
  have hfirst : ∀ {y : ↥(({a, b} : Set (Fin n))ᶜ)}, KempeReach G c (c z₁) (c z₂) z₁ y →
      z₁ = y ∨ ∃ w : ↥(({a, b} : Set (Fin n))ᶜ), KempeAdj G c (c z₁) (c z₂) z₁ w := by
    intro y hy
    induction hy with
    | refl => exact Or.inl rfl
    | @tail _ c_v _ hbc ih =>
      rcases ih with rfl | ⟨w, hw⟩
      · exact Or.inr ⟨c_v, hbc⟩
      · exact Or.inr ⟨w, hw⟩
  rcases hfirst hreach with heq | ⟨w, hzw⟩
  · exact absurd heq hne
  · have hw_ne_z2 : w ≠ z₂ := fun heq => hnadj (by rw [← heq]; exact hzw.1)
    have hcw_ne_z1 : c w ≠ c z₁ :=
      (c.valid (show (G.induce ({a, b} : Set (Fin n))ᶜ).Adj z₁ w from hzw.1)).symm
    have hcw_eq : c w = c z₂ := hzw.2.2.resolve_left hcw_ne_z1
    exact ⟨w, hw_ne_z2, hzw.1, hcw_eq⟩

end Erdos628KempeTightEdge
