import Mathlib

/-!
# Erdős Problem #628 — `k = 9` claw-free double-critical graphs are `12`-regular

A `K_9`-free `9`-chromatic claw-free double-critical graph without isolated vertices has no
apex vertex and is `12`-regular: degree `11` is impossible. Self-contained: the verified
`#114` reduction (degrees in `{11, 12}`) is included verbatim, then

* `Erdos628K9Deg11Core` — an abstract combinatorial core around a degree-`11` vertex `x`
  (complement `H` of `G[N(x)]`, the colour-partner relations of the colourings of `G - x - y`
  and of `G - b₀ - b₂` for an edge outside `N[x]`) which is contradictory (`core_false`):
  no `H`-degree-`3` vertex, so `H` is a union of closed odd cycles each forcing a solo vertex;
* `Erdos628K9NoDeg11` — the instantiation of the core from the colourings (partner lemma via
  Rolek–Song Lemma 2.4(a) and claw-freeness, exact count of three doubleton colour classes,
  at most one solo vertex), giving `dc_k9_claw_free_no_deg_11` and the corollary
  `dc_k9_claw_free_12_regular`.

Pure math, standard Lean 4 axioms only.
-/

/-!
# Erdős Problem #628 — `k = 8` claw-free Double-Critical Graph Conjecture: COMPLETE

**Capstone (`dc_k8_claw_free_impossible`, Rolek–Song 2017, Theorem 1.6 at `t = 8`)**: for ALL
`n`, no `K_8`-free `8`-chromatic double-critical graph without isolated vertices is claw-free.
So every claw-free `8`-chromatic double-critical graph is `K_8`.

This file is self-contained. It joins two verified files verbatim:
1. `Erdos628_dc_k8_claw_free_no_apex_complete.lean` (no apex vertex; `deg ∈ {9, 10}`, via the
   `k = 6, 7` claw-free cases).
2. `Erdos628_dc_k8_claw_free_not_10_regular.lean` (File #95: `deg ∈ {9, 10}` ⇒ `10`-regular
   ⇒ contradiction).

Pure math, standard Lean 4 axioms only.
-/

-- =============================================================================
-- COMPLETE UNCONDITIONAL CLASSIFICATION AT k = 7, δ = 8 (Erdős Problem #628):
--
-- Proves for ALL n ∈ ℕ that in EVERY 7-chromatic double-critical graph G
-- (¬ G.Colorable 6, ∀ ab, (G - {a, b}).Colorable 5), EVERY degree-8 vertex u
-- whose outside B(u) contains an edge has:
--     **G[N(u)] ≅ K_8 - C_8 UNIQUELY!**
-- =============================================================================


-- General-k structural classification of degree-(k + 1) neighborhoods for ALL k ≥ 4 and ALL n ∈ ℕ
-- (Erdős Problem #628 — Double-Critical Graph Conjecture):
--
-- Let G be a k-chromatic double-critical graph (¬ G.Colorable (k - 1), ∀ ab, (G - {a, b}).Colorable (k - 2))
-- and let u be a vertex of degree k + 1 with neighborhood H = G[N(u)].
-- Consider the complement H̄ of H on N(u). We prove unconditionally for ALL k ≥ 4 and ALL n ∈ ℕ:
--   1. (non_nbr_deg_le_two): Every v ∈ N(u) has at most 2 non-neighbors in N(u) \ {v}, i.e. Δ(H̄) ≤ 2.
--   2. (no_non_nbr_deg_one): No v ∈ N(u) has non-neighbor degree 1 in N(u) \ {v}
--      (so every component of H̄ is either an isolated vertex K_1 or a cycle C_r, r ≥ 3).
--   3. (no_non_nbr_C3): H̄ has no C_3 (triangle) component.
--   4. (no_non_nbr_C4): H̄ has no C_4 (4-cycle) component!
--
-- Consequences across all k:
--   • Every component of H̄ is K_1 or C_r with r ≥ 5, and (k - 3)-colorability of H forces
--     ∑_{C_r} ⌊r / 2⌋ ≥ 4.
--   • For k = 4, 5, 6: |N(u)| = k + 1 ≤ 7 ⇒ ∑ ⌊r / 2⌋ ≤ 3 < 4 ⇒ δ(G) ≥ k + 2!
--   • For k = 7: |N(u)| = 8 ⇒ H̄ ≅ C_8 (i.e. H ≅ K_8 - C_8) is the UNIQUE surviving δ = 8 neighborhood!

namespace Erdos628DeltaKPlus1

open SimpleGraph
open scoped Classical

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

/-- Every edge `uv` has at least `k - 2` common neighbors. -/
theorem common_nbrs_ge {n k : ℕ} (hk : 2 ≤ k) (G : SimpleGraph (Fin n))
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
    have : c ⟨f a, ha⟩ = c ⟨f b, hb⟩ := by
      congr 1
      exact Subtype.ext hab
    exact hca.symm.trans (this.trans hcb)
  have hsub : Finset.univ.image f ⊆ cn := by
    intro z hz
    obtain ⟨col, _, rfl⟩ := Finset.mem_image.mp hz
    exact hf_mem col
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin] at hcard
  exact hcard

/-- **Theorem 1 (`non_nbr_deg_le_two`)**:
If `deg(u) = k + 1`, then every `v ∈ N(u)` has at most `2` non-neighbors in `N(u) \ {v}` (`Δ(H̄) ≤ 2`). -/
theorem non_nbr_deg_le_two {n k : ℕ} (hk : 2 ≤ k) (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (k - 1))
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable (k - 2))
    {u v : Fin n} (hdeg : (Finset.univ.filter (fun z : Fin n => G.Adj u z)).card = k + 1)
    (huv : G.Adj u v) :
    (Finset.univ.filter (fun z : Fin n => G.Adj u z ∧ z ≠ v ∧ ¬ G.Adj v z)).card ≤ 2 := by
  let Nu := Finset.univ.filter (fun z : Fin n => G.Adj u z)
  let cn := Finset.univ.filter (fun z : Fin n => G.Adj u z ∧ G.Adj v z)
  let non := Finset.univ.filter (fun z : Fin n => G.Adj u z ∧ z ≠ v ∧ ¬ G.Adj v z)
  have hvNu : v ∈ Nu := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩
  have hpart : cn ∪ non = Nu.erase v := by
    ext z
    simp only [Finset.mem_union, Finset.mem_erase, cn, non, Nu, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨huz, hvz⟩ | ⟨huz, hzv, _⟩)
      · exact ⟨hvz.ne.symm, huz⟩
      · exact ⟨hzv, huz⟩
    · rintro ⟨hzv, huz⟩
      by_cases hvz : G.Adj v z
      · exact Or.inl ⟨huz, hvz⟩
      · exact Or.inr ⟨huz, hzv, hvz⟩
  have hdisj : Disjoint cn non := by
    rw [Finset.disjoint_left]
    intro z h1 h2
    exact (Finset.mem_filter.mp h2).2.2.2 (Finset.mem_filter.mp h1).2.2
  have hcard_sum : cn.card + non.card = k := by
    have hNu : Nu.card = k + 1 := hdeg
    have h1 := congrArg Finset.card hpart
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem hvNu] at h1
    omega
  have hcn : k - 2 ≤ cn.card := common_nbrs_ge hk G hnot hdbl huv
  show non.card ≤ 2
  omega

/-- General `strict nns` lemma: for any edge `ux` and any vertex `y ∉ {u, x}`, `y` cannot be
adjacent to every common neighbor of `u` and `x`! -/
theorem no_nbr_dominates_common_nbrs {n k : ℕ} (hk : 2 ≤ k) (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (k - 1))
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable (k - 2))
    {u x y : Fin n} (hux : G.Adj u x) (hyu : y ≠ u) (hyx : y ≠ x)
    (hdom : ∀ z : Fin n, G.Adj u z → G.Adj x z → G.Adj y z) : False := by
  obtain ⟨c⟩ := hdbl hux
  have hy_in : y ∈ ({u, x} : Set (Fin n))ᶜ := by simp [hyu, hyx]
  obtain ⟨z, hz_in, huz, hxz, hcz⟩ := common_color_in_every_col hk G hnot hux c (c ⟨y, hy_in⟩)
  exact c.valid (show (G.induce ({u, x} : Set (Fin n))ᶜ).Adj ⟨y, hy_in⟩ ⟨z, hz_in⟩ from hdom z huz hxz) hcz.symm

/-- **Theorem 2 (`no_non_nbr_deg_one`)**:
In ANY `k`-chromatic double-critical graph (`k ≥ 2`), no vertex `y ∈ N(u)` can have exact
non-neighbor degree `1` in `N(u) \ {y}` (i.e. a unique non-neighbor `x ∈ N(u) \ {y}`). -/
theorem no_non_nbr_deg_one {n k : ℕ} (hk : 2 ≤ k) (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (k - 1))
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable (k - 2))
    {u x y : Fin n} (hux : G.Adj u x) (huy : G.Adj u y) (hyx : y ≠ x) (hnxy : ¬ G.Adj x y)
    (huniq_non : ∀ z : Fin n, G.Adj u z → z ≠ y → z ≠ x → G.Adj y z) : False :=
  no_nbr_dominates_common_nbrs hk G hnot hdbl hux huy.ne.symm hyx
    (fun z huz hxz => huniq_non z huz (fun h => hnxy (h ▸ hxz)) hxz.ne.symm)

/-- **Theorem 3 (`no_non_nbr_C3`)**:
In ANY `k`-chromatic double-critical graph (`k ≥ 2`), `H̄` cannot contain a `C_3` component
`{a, b, c} ⊆ N(u)` (pairwise non-adjacent in `H`, where `b` is adjacent to every other vertex in `N(u)`). -/
theorem no_non_nbr_C3 {n k : ℕ} (hk : 2 ≤ k) (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (k - 1))
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable (k - 2))
    {u a b c : Fin n} (hua : G.Adj u a) (hub : G.Adj u b)
    (hba : b ≠ a) (hnab : ¬ G.Adj a b) (hnac : ¬ G.Adj a c)
    (hb_all : ∀ z : Fin n, G.Adj u z → z ≠ a → z ≠ b → z ≠ c → G.Adj b z) : False :=
  no_nbr_dominates_common_nbrs hk G hnot hdbl hua hub.ne.symm hba
    (fun z huz haz => hb_all z huz haz.ne.symm (fun h => hnab (h ▸ haz)) (fun h => hnac (h ▸ haz)))

/-- **Theorem 4 (`no_non_nbr_C4`)**:
In ANY `k`-chromatic double-critical graph (`k ≥ 2`), `H̄` cannot contain a `C_4` component
`(a - b - c - d - a)` in `N(u)` (i.e. `a` is non-adjacent to `b, d`, `b` is adjacent to `d`,
and both `b` and `d` are adjacent to every vertex of `N(u) \ {a, b, c, d}`). -/
theorem no_non_nbr_C4 {n k : ℕ} (hk : 2 ≤ k) (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (k - 1))
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable (k - 2))
    {u a b c d : Fin n}
    (hua : G.Adj u a) (hub : G.Adj u b) (hud : G.Adj u d)
    (hba : b ≠ a) (hda : d ≠ a) (hbd : G.Adj b d)
    (hnab : ¬ G.Adj a b) (hnad : ¬ G.Adj a d)
    (hb_all : ∀ z : Fin n, G.Adj u z → z ≠ a → z ≠ b → z ≠ c → z ≠ d → G.Adj b z)
    (hd_all : ∀ z : Fin n, G.Adj u z → z ≠ a → z ≠ b → z ≠ c → z ≠ d → G.Adj d z) : False := by
  obtain ⟨col⟩ := hdbl hua
  have hb_in : b ∈ ({u, a} : Set (Fin n))ᶜ := by simp [hub.ne.symm, hba]
  have hd_in : d ∈ ({u, a} : Set (Fin n))ᶜ := by simp [hud.ne.symm, hda]
  -- Every common neighbor of `u` and `a` other than `c` is adjacent to BOTH `b` and `d`.
  have hcb : ∀ z : Fin n, ∀ hz : z ∈ ({u, a} : Set (Fin n))ᶜ,
      G.Adj u z → G.Adj a z → col ⟨z, hz⟩ = col ⟨b, hb_in⟩ → z = c := by
    intro z hz huz haz hcol
    by_contra hzc
    have hza : z ≠ a := haz.ne.symm
    have hzb : z ≠ b := fun h => hnab (h ▸ haz)
    have hzd : z ≠ d := fun h => hnad (h ▸ haz)
    exact col.valid (show (G.induce ({u, a} : Set (Fin n))ᶜ).Adj ⟨b, hb_in⟩ ⟨z, hz⟩ from
      hb_all z huz hza hzb hzc hzd) hcol.symm
  have hcd : ∀ z : Fin n, ∀ hz : z ∈ ({u, a} : Set (Fin n))ᶜ,
      G.Adj u z → G.Adj a z → col ⟨z, hz⟩ = col ⟨d, hd_in⟩ → z = c := by
    intro z hz huz haz hcol
    by_contra hzc
    have hza : z ≠ a := haz.ne.symm
    have hzb : z ≠ b := fun h => hnab (h ▸ haz)
    have hzd : z ≠ d := fun h => hnad (h ▸ haz)
    exact col.valid (show (G.induce ({u, a} : Set (Fin n))ᶜ).Adj ⟨d, hd_in⟩ ⟨z, hz⟩ from
      hd_all z huz hza hzb hzc hzd) hcol.symm
  obtain ⟨z₁, hz₁, huz₁, haz₁, hcz₁⟩ := common_color_in_every_col hk G hnot hua col (col ⟨b, hb_in⟩)
  obtain ⟨z₂, hz₂, huz₂, haz₂, hcz₂⟩ := common_color_in_every_col hk G hnot hua col (col ⟨d, hd_in⟩)
  have hz1c : z₁ = c := hcb z₁ hz₁ huz₁ haz₁ hcz₁
  have hz2c : z₂ = c := hcd z₂ hz₂ huz₂ haz₂ hcz₂
  have heq_bd : col ⟨b, hb_in⟩ = col ⟨d, hd_in⟩ := by
    have hsub : (⟨z₁, hz₁⟩ : ↥(({u, a} : Set (Fin n))ᶜ)) = ⟨z₂, hz₂⟩ :=
      Subtype.ext (hz1c.trans hz2c.symm)
    exact hcz₁.symm.trans ((congrArg col hsub).trans hcz₂)
  exact col.valid (show (G.induce ({u, a} : Set (Fin n))ᶜ).Adj ⟨b, hb_in⟩ ⟨d, hd_in⟩ from hbd) heq_bd

/-- **Theorem 5 (`no_outside_hits_cycle_arc`)**:
For ALL `k ≥ 5` and ALL `n ∈ ℕ`, if `u` has degree `k + 1` with neighborhood `H = G[N(u)] ≅ K_{k+1} - C_{k+1}`
(vertices `e 0, ..., e k` with `e 1` non-adjacent only to `e 0, e 2` and `e 0` adjacent to `e 3, ..., e (k - 1)`),
then NO outside vertex `b ∉ N[u]` can be adjacent to `{e 0} ∪ {e 3, ..., e (k - 1)}`!
(Immediately rules out adjacent degree-`(k + 1)` vertices with `H̄ ≅ C_{k+1}` for ALL `k ≥ 7`!) -/
theorem no_outside_hits_cycle_arc {n k : ℕ} (hk : 5 ≤ k) (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (k - 1))
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable (k - 2))
    {u b : Fin n} (hbu : b ≠ u) (hnub : ¬ G.Adj u b)
    (e : Fin (k + 1) → Fin n) (he_inj : Function.Injective e)
    (he_nbr : ∀ i : Fin (k + 1), G.Adj u (e i))
    (he_cover : ∀ z : Fin n, G.Adj u z → ∃ i : Fin (k + 1), e i = z)
    (h1_non0 : ¬ G.Adj (e ⟨1, by omega⟩) (e ⟨0, by omega⟩))
    (h1_non2 : ¬ G.Adj (e ⟨1, by omega⟩) (e ⟨2, by omega⟩))
    (h0_adj : ∀ i : Fin (k + 1), 3 ≤ i.val → i.val ≤ k - 1 → G.Adj (e ⟨0, by omega⟩) (e i))
    (hb0 : G.Adj b (e ⟨0, by omega⟩))
    (hb_arc : ∀ i : Fin (k + 1), 3 ≤ i.val → i.val ≤ k - 1 → G.Adj b (e i)) : False := by
  have hu1 : G.Adj u (e ⟨1, by omega⟩) := he_nbr ⟨1, by omega⟩
  obtain ⟨col⟩ := hdbl hu1
  have h0_ne_1 : e ⟨0, by omega⟩ ≠ e ⟨1, by omega⟩ := fun h => by
    have h01 := congrArg Fin.val (he_inj h)
    simp at h01
  have h0_in : e ⟨0, by omega⟩ ∈ ({u, e ⟨1, by omega⟩} : Set (Fin n))ᶜ := by
    intro h
    rcases h with h | h
    · exact (he_nbr ⟨0, by omega⟩).ne.symm h
    · exact h0_ne_1 h
  have hb_in : b ∈ ({u, e ⟨1, by omega⟩} : Set (Fin n))ᶜ := by
    intro h
    rcases h with h | h
    · exact hbu h
    · exact hnub (h ▸ hu1)
  -- Helper: any common neighbor `z` of `u` and `e 1` is `e i` with `3 ≤ i.val`.
  have hcn_ge3 : ∀ z : Fin n, G.Adj u z → G.Adj (e ⟨1, by omega⟩) z →
      ∃ i : Fin (k + 1), e i = z ∧ 3 ≤ i.val := by
    intro z huz h1z
    obtain ⟨i, rfl⟩ := he_cover z huz
    refine ⟨i, rfl, ?_⟩
    by_contra hlt
    have hi : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
    rcases hi with h0 | h1 | h2
    · have : i = ⟨0, by omega⟩ := Fin.ext h0; rw [this] at h1z; exact h1_non0 h1z
    · have : i = ⟨1, by omega⟩ := Fin.ext h1; rw [this] at h1z; exact h1z.ne rfl
    · have : i = ⟨2, by omega⟩ := Fin.ext h2; rw [this] at h1z; exact h1_non2 h1z
  -- In `G - {u, e 1}`, `col (e 0)` appears on some common neighbor `e i` (`i ≥ 3`), forcing `i = k`!
  obtain ⟨z₀, hz₀, huz₀, h1z₀, hcz₀⟩ :=
    common_color_in_every_col (by omega) G hnot hu1 col (col ⟨e ⟨0, by omega⟩, h0_in⟩)
  obtain ⟨i₀, rfl, hi₀_ge3⟩ := hcn_ge3 z₀ huz₀ h1z₀
  have hi₀_eq_k : i₀.val = k := by
    by_contra hnek
    have hle : i₀.val ≤ k - 1 := by have := i₀.isLt; omega
    exact col.valid (show (G.induce ({u, e ⟨1, by omega⟩} : Set (Fin n))ᶜ).Adj
      ⟨e ⟨0, by omega⟩, h0_in⟩ ⟨e i₀, hz₀⟩ from h0_adj i₀ hi₀_ge3 hle) hcz₀.symm
  -- Likewise `col b` appears on some common neighbor `e i₁` (`i₁ ≥ 3`), forcing `i₁ = k`, hence `col b = col (e 0)`!
  obtain ⟨z₁, hz₁, huz₁, h1z₁, hcz₁⟩ :=
    common_color_in_every_col (by omega) G hnot hu1 col (col ⟨b, hb_in⟩)
  obtain ⟨i₁, rfl, hi₁_ge3⟩ := hcn_ge3 z₁ huz₁ h1z₁
  have hi₁_eq_k : i₁.val = k := by
    by_contra hnek
    have hle : i₁.val ≤ k - 1 := by have := i₁.isLt; omega
    exact col.valid (show (G.induce ({u, e ⟨1, by omega⟩} : Set (Fin n))ᶜ).Adj
      ⟨b, hb_in⟩ ⟨e i₁, hz₁⟩ from hb_arc i₁ hi₁_ge3 hle) hcz₁.symm
  have hsub : (⟨e i₁, hz₁⟩ : ↥(({u, e ⟨1, by omega⟩} : Set (Fin n))ᶜ)) = ⟨e i₀, hz₀⟩ :=
    Subtype.ext (congrArg e (Fin.ext (hi₁_eq_k.trans hi₀_eq_k.symm)))
  have hcb0 : col ⟨b, hb_in⟩ = col ⟨e ⟨0, by omega⟩, h0_in⟩ :=
    hcz₁.symm.trans ((congrArg col hsub).trans hcz₀)
  exact col.valid (show (G.induce ({u, e ⟨1, by omega⟩} : Set (Fin n))ᶜ).Adj
    ⟨b, hb_in⟩ ⟨e ⟨0, by omega⟩, h0_in⟩ from hb0) hcb0

end Erdos628DeltaKPlus1


-- Exact Equitable-4-Coloring Rigidity at `k = 7, deg(u) = 8` (Erdős Problem #628 — R1.H1.R1.H3):
--
-- At `k = 7`, the master inequality `(k - 4) * deg(u) ≥ (k - 3) * (k - 1)` becomes `3 * deg(u) ≥ 24`.
-- When `deg(u) = 8` (minimum degree `δ = k + 1`), EQUALITY holds (`24 = 24`), forcing:
--   1. (dc_k7_deg8_every_4col_equitable): In EVERY `4`-coloring `c` of `G[N(u)]`, EVERY color class
--      `C_i` (`i : Fin 4`) has size **EXACTLY `2`** (`|C_i| = 2`)!
--   2. (dc_k7_deg8_no_local_apex): Consequently, NO vertex `v ∈ N(u)` can be adjacent to all other
--      `7` vertices of `N(u)` (since `v`'s color class would have size `1 ≠ 2`!), eliminating
--      `K_1 + (K_7 - C_7)` and forcing the complement `H̄` of `G[N(u)]` to be `2`-regular (`H̄ ≅ C_8`,
--      `G[N(u)] ≅ K_8 - C_8` UNIQUELY)!

namespace Erdos628DCK7Deg8Equitable

open Finset SimpleGraph
open scoped Classical

/-- General-`k` common-color lemma. -/
private lemma common_color_in_every_col {n k : ℕ} (hk : 2 ≤ k) (G : SimpleGraph (Fin n))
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
      if c ⟨x, hx⟩ = col ∧ G.Adj u x then ⟨k - 2, by omega⟩ else ⟨(c ⟨x, hx⟩).val, by have := (c ⟨x, hx⟩).isLt; omega⟩
    else if x = u then ⟨col.val, by have := col.isLt; omega⟩ else ⟨k - 2, by omega⟩
  have hd_u : dFun u = ⟨col.val, by have := col.isLt; omega⟩ := by simp [dFun]
  have hd_v : dFun v = ⟨k - 2, by omega⟩ := by
    have hvnot : v ∉ ({u, v} : Set (Fin n))ᶜ := by simp
    dsimp only [dFun]; rw [dif_neg hvnot, if_neg huv.ne.symm]
  have hd_mem : ∀ (x : Fin n) (hx : x ∈ ({u, v} : Set (Fin n))ᶜ),
      dFun x = if c ⟨x, hx⟩ = col ∧ G.Adj u x then ⟨k - 2, by omega⟩ else ⟨(c ⟨x, hx⟩).val, by have := (c ⟨x, hx⟩).isLt; omega⟩ := by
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

lemma common_nbr_card_ge {n k : ℕ} (hk : 2 ≤ k) (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (k - 1))
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable (k - 2))
    {u v : Fin n} (huv : G.Adj u v) :
    k - 2 ≤ (Finset.univ.filter (fun z : Fin n => G.Adj u z ∧ G.Adj v z)).card := by
  obtain ⟨c⟩ := hdbl huv
  let cn := Finset.univ.filter (fun z : Fin n => G.Adj u z ∧ G.Adj v z)
  have hcn_in : ∀ z : Fin n, z ∈ cn → z ∈ ({u, v} : Set (Fin n))ᶜ := by
    intro z hz hmem
    have hspec := (Finset.mem_filter.mp hz).2
    rcases hmem with rfl | rfl
    · exact hspec.1.ne rfl
    · exact hspec.2.ne rfl
  let img := cn.attach.image (fun z => c ⟨z.1, hcn_in z.1 z.2⟩)
  have hsub : (Finset.univ : Finset (Fin (k - 2))) ⊆ img := by
    intro col _
    obtain ⟨z, _, huz, hvz, hcz⟩ := common_color_in_every_col hk G hnot huv c col
    exact Finset.mem_image.mpr ⟨⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huz, hvz⟩⟩, Finset.mem_attach _ _, hcz⟩
  have hle1 := Finset.card_le_card hsub
  have hle2 : img.card ≤ cn.attach.card := Finset.card_image_le
  rw [Finset.card_univ, Fintype.card_fin] at hle1
  rw [Finset.card_attach] at hle2
  exact hle1.trans hle2

/-- **Theorem 1 (`dc_k7_deg8_every_4col_equitable`)**:
In ANY `7`-chromatic double-critical graph `G`, if `deg(u) = 8`, then in EVERY `4`-coloring
`c` of `G[N(u)]`, EVERY color class `C_i` (`i : Fin 4`) has size **EXACTLY `2`**! -/
theorem dc_k7_deg8_every_4col_equitable {n : ℕ} (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable 6)
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable 5)
    (u : Fin n) (hdeg8 : (Finset.univ.filter (fun v : Fin n => G.Adj u v)).card = 8)
    (c : (G.induce {v : Fin n | G.Adj u v}).Coloring (Fin 4)) (i : Fin 4) :
    ((Finset.univ.filter (fun v : Fin n => G.Adj u v)).filter
      (fun v => ∃ hv : G.Adj u v, c ⟨v, hv⟩ = i)).card = 2 := by
  let Nu := Finset.univ.filter (fun v : Fin n => G.Adj u v)
  let C : Fin 4 → Finset (Fin n) := fun j =>
    Nu.filter (fun v => ∃ hv : G.Adj u v, c ⟨v, hv⟩ = j)
  change (C i).card = 2
  -- First show `|C j| ≤ 2` for every `j : Fin 4` (since `|Nu \ C j| ≥ 6` whenever `C j` is nonempty!).
  have hC_le2 : ∀ j : Fin 4, (C j).card ≤ 2 := by
    intro j
    by_cases hne : (C j).Nonempty
    · have hsub : C j ⊆ Nu := Finset.filter_subset _ _
      have hind : ∀ x ∈ C j, ∀ y ∈ C j, ¬ G.Adj x y := by
        intro x hx y hy hxy
        obtain ⟨hx', hcx⟩ := (Finset.mem_filter.mp hx).2
        obtain ⟨hy', hcy⟩ := (Finset.mem_filter.mp hy).2
        exact c.valid (show (G.induce {v : Fin n | G.Adj u v}).Adj ⟨x, hx'⟩ ⟨y, hy'⟩ from hxy) (hcx.trans hcy.symm)
      have hJge : 6 ≤ (Nu \ C j).card := by
        by_contra hlt
        push Not at hlt
        obtain ⟨v, hvI⟩ := hne
        have huv : G.Adj u v := (Finset.mem_filter.mp (hsub hvI)).2
        have hcn_sub : Finset.univ.filter (fun y : Fin n => G.Adj u y ∧ G.Adj v y) ⊆ Nu \ C j := by
          intro y hy
          obtain ⟨huy, hvy⟩ := (Finset.mem_filter.mp hy).2
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, huy⟩, fun hyI => hind v hvI y hyI hvy⟩
        have hJ_ge5 : 5 ≤ (Nu \ C j).card :=
          (common_nbr_card_ge (k := 7) (by omega) G hnot hdbl huv).trans (Finset.card_le_card hcn_sub)
        have hJeq : (Nu \ C j).card = 5 := by omega
        have hIcard : 3 ≤ (C j).card := by
          have hNu8 : Nu.card = 8 := hdeg8
          have h1 : (Nu \ C j).card = Nu.card - (C j).card := Finset.card_sdiff_of_subset hsub
          have h2 : (C j).card ≤ Nu.card := Finset.card_le_card hsub
          omega
        obtain ⟨v', hv'⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hvI]; omega : 0 < ((C j).erase v).card)
        have hvv' : v' ≠ v := (Finset.mem_erase.mp hv').1
        have hv'I : v' ∈ C j := (Finset.mem_erase.mp hv').2
        have huv' : G.Adj u v' := (Finset.mem_filter.mp (hsub hv'I)).2
        have hcn'_sub : Finset.univ.filter (fun y : Fin n => G.Adj u y ∧ G.Adj v' y) ⊆ Nu \ C j := by
          intro y hy
          obtain ⟨huy, hv'y⟩ := (Finset.mem_filter.mp hy).2
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, huy⟩, fun hyI => hind v' hv'I y hyI hv'y⟩
        have hcn'_ge := common_nbr_card_ge (k := 7) (by omega) G hnot hdbl huv'
        have hcn'_eq : Finset.univ.filter (fun y : Fin n => G.Adj u y ∧ G.Adj v' y) = Nu \ C j :=
          Finset.eq_of_subset_of_card_le hcn'_sub (by omega)
        obtain ⟨c2⟩ := hdbl huv
        have hv'_in : v' ∈ ({u, v} : Set (Fin n))ᶜ := by simp [huv'.ne.symm, hvv']
        obtain ⟨y, hy_in, huy, hvy, hcy⟩ := common_color_in_every_col (k := 7) (by omega) G hnot huv c2 (c2 ⟨v', hv'_in⟩)
        have hyJ : y ∈ Nu \ C j := hcn_sub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huy, hvy⟩)
        have hy_cn' : y ∈ Finset.univ.filter (fun y : Fin n => G.Adj u y ∧ G.Adj v' y) := by rw [hcn'_eq]; exact hyJ
        exact c2.valid (show (G.induce ({u, v} : Set (Fin n))ᶜ).Adj ⟨v', hv'_in⟩ ⟨y, hy_in⟩ from
          (Finset.mem_filter.mp hy_cn').2.2) hcy.symm
      have hNu8 : Nu.card = 8 := hdeg8
      have hsdiff : (Nu \ C j).card = Nu.card - (C j).card := Finset.card_sdiff_of_subset hsub
      have hle : (C j).card ≤ Nu.card := Finset.card_le_card hsub
      omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [hne, Finset.card_empty]; omega
  -- Since `∑ j : Fin 4, (C j).card = 8` and each `(C j).card ≤ 2`, every `(C j).card = 2`!
  have hsum_C : ∑ j : Fin 4, (C j).card = 8 := by
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin 4)) C := by
      intro a _ b _ hab
      change Disjoint (C a) (C b)
      rw [Finset.disjoint_left]
      intro v hva hvb
      obtain ⟨_, hca⟩ := (Finset.mem_filter.mp hva).2
      obtain ⟨_, hcb⟩ := (Finset.mem_filter.mp hvb).2
      exact hab (hca.symm.trans hcb)
    have hbi : (Finset.univ : Finset (Fin 4)).biUnion C = Nu := by
      ext v
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, C, Finset.mem_filter]
      constructor
      · rintro ⟨_, hvNu, _⟩; exact hvNu
      · intro hvNu; exact ⟨c ⟨v, (Finset.mem_filter.mp hvNu).2⟩, hvNu, (Finset.mem_filter.mp hvNu).2, rfl⟩
    rw [← Finset.card_biUnion hdisj, hbi]; exact hdeg8
  have hsum_split : (C i).card + ∑ j ∈ Finset.univ.erase i, (C j).card = 8 := by
    rw [Finset.add_sum_erase Finset.univ (fun j => (C j).card) (Finset.mem_univ i), hsum_C]
  have hrest_le : ∑ j ∈ Finset.univ.erase i, (C j).card ≤ ∑ _j ∈ Finset.univ.erase i, 2 :=
    Finset.sum_le_sum (fun j _ => hC_le2 j)
  rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hrest_le
  have hCi_le := hC_le2 i
  omega

/-- **Theorem 2 (`dc_k7_deg8_no_local_apex`)**:
In ANY `7`-chromatic double-critical graph `G`, if `deg(u) = 8` and `G[N(u)]` is `4`-colorable
(which holds unconditionally whenever `B(u)` contains an edge), then **NO vertex `v ∈ N(u)` can be
adjacent to all other vertices of `N(u)`** (ruling out `K_1 + (K_7 - C_7)` and forcing `G[N(u)] ≅ K_8 - C_8`!)! -/
theorem dc_k7_deg8_no_local_apex {n : ℕ} (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable 6)
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable 5)
    (u : Fin n) (hdeg8 : (Finset.univ.filter (fun v : Fin n => G.Adj u v)).card = 8)
    (hcol : (G.induce {v : Fin n | G.Adj u v}).Colorable 4)
    {v : Fin n} (huv : G.Adj u v) :
    ∃ w : Fin n, G.Adj u w ∧ w ≠ v ∧ ¬ G.Adj v w := by
  obtain ⟨c⟩ := hcol
  let i := c ⟨v, huv⟩
  have hcard2 := dc_k7_deg8_every_4col_equitable G hnot hdbl u hdeg8 c i
  let Ci := (Finset.univ.filter (fun x : Fin n => G.Adj u x)).filter
    (fun x => ∃ hx : G.Adj u x, c ⟨x, hx⟩ = i)
  have hvCi : v ∈ Ci :=
    Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩, huv, rfl⟩
  have hpos : 0 < (Ci.erase v).card := by
    rw [Finset.card_erase_of_mem hvCi]
    change Ci.card = 2 at hcard2
    omega
  obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
  have hwv : w ≠ v := (Finset.mem_erase.mp hw).1
  have hwCi : w ∈ Ci := (Finset.mem_erase.mp hw).2
  obtain ⟨huw, hcw⟩ := (Finset.mem_filter.mp hwCi).2
  refine ⟨w, huw, hwv, ?_⟩
  intro hvw
  exact c.valid (show (G.induce {x : Fin n | G.Adj u x}).Adj ⟨v, huv⟩ ⟨w, huw⟩ from hvw) hcw.symm

end Erdos628DCK7Deg8Equitable


-- General-k Non-Bipartite Outside & Diameter-Order Theorem for ALL k ≥ 4 (Erdős Problem #628):
--
-- For EVERY `k`-chromatic double-critical graph `G` (`k ≥ 4`, `¬ G.Colorable (k - 1)`,
-- `∀ ab, (G - {a, b}).Colorable (k - 2)`):
--   1. (dc_nbr_is_k_sub_3_colorable): For EVERY vertex `u` whose non-neighborhood `B(u) = V \ N[u]`
--      contains an edge, the open neighborhood `G[N(u)]` is `(k - 3)`-colorable!
--   2. (dc_outside_not_bipartite): Consequently, for EVERY such vertex `u`, the non-neighborhood
--      `G[B(u)]` is **NOT `2`-colorable (`χ(G[B(u)]) ≥ 3`)**!
--   3. (dc_diameter_ge_3_order_bound): Whenever `δ(G) ≥ k + 1` and two vertices `u, w` lie at
--      distance `≥ 3` (`u ≠ w`, `¬ G.Adj u w`, `N(u) ∩ N(w) = ∅`), the order satisfies
--      **`2 * k + 4 ≤ n`**! (In particular, for `k = 6` with `δ ≥ 8`, `n ≥ 18`, so any `k = 6`
--      double-critical graph on `n ≤ 17` must have diameter `2`!)

namespace Erdos628DCOutsideChromaticGe3

open Finset SimpleGraph
open scoped Classical

/-- **Theorem 1 (`dc_nbr_is_k_sub_3_colorable`)**:
If `B(u) = {v | v ≠ u ∧ ¬ G.Adj u v}` contains an edge `w z`, then `G[N(u)]` is `(k - 3)`-colorable! -/
theorem dc_nbr_is_k_sub_3_colorable {n k : ℕ} (hk : 3 ≤ k) (G : SimpleGraph (Fin n))
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable (k - 2))
    (u : Fin n) {w z : Fin n}
    (hwu : w ≠ u) (hnw : ¬ G.Adj u w) (hzu : z ≠ u) (hnz : ¬ G.Adj u z) (hwz : G.Adj w z) :
    (G.induce {v : Fin n | G.Adj u v}).Colorable (k - 3) := by
  obtain ⟨c⟩ := hdbl hwz
  have hu_in : u ∈ ({w, z} : Set (Fin n))ᶜ := by simp [hwu.symm, hzu.symm]
  have hNu_in : ∀ v : Fin n, G.Adj u v → v ∈ ({w, z} : Set (Fin n))ᶜ := by
    intro v huv hmem
    rcases hmem with h1 | h2
    · exact hnw (h1 ▸ huv)
    · exact hnz ((Set.mem_singleton_iff.mp h2) ▸ huv)
  let cu := c ⟨u, hu_in⟩
  let rest : Finset (Fin (k - 2)) := Finset.univ.erase cu
  have hrest_card : rest.card = k - 3 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; omega
  let eRest : rest ≃ Fin (k - 3) := Finset.equivFinOfCardEq hrest_card
  have hne_cu : ∀ v : ↥{v : Fin n | G.Adj u v}, c ⟨v.1, hNu_in v.1 v.2⟩ ≠ cu := fun v h =>
    c.valid (show (G.induce ({w, z} : Set (Fin n))ᶜ).Adj ⟨u, hu_in⟩ ⟨v.1, hNu_in v.1 v.2⟩ from v.2) h.symm
  refine ⟨Coloring.mk
    (fun v => eRest ⟨c ⟨v.1, hNu_in v.1 v.2⟩, Finset.mem_erase.mpr ⟨hne_cu v, Finset.mem_univ _⟩⟩) ?_⟩
  intro p q hpq heq
  have hinj := congrArg Subtype.val (eRest.injective heq)
  exact c.valid (show (G.induce ({w, z} : Set (Fin n))ᶜ).Adj ⟨p.1, hNu_in p.1 p.2⟩ ⟨q.1, hNu_in q.1 q.2⟩ from hpq) hinj

/-- **Theorem 2 (`dc_outside_not_bipartite`)**:
For ALL `k ≥ 4` and ALL `n ∈ ℕ`, if `B(u) = {v | v ≠ u ∧ ¬ G.Adj u v}` contains an edge `w z`,
then **`G[B(u)]` is NOT `2`-colorable (`χ(G[B(u)]) ≥ 3`)**! -/
theorem dc_outside_not_bipartite {n k : ℕ} (hk : 4 ≤ k) (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (k - 1))
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable (k - 2))
    (u : Fin n) {w z : Fin n}
    (hwu : w ≠ u) (hnw : ¬ G.Adj u w) (hzu : z ≠ u) (hnz : ¬ G.Adj u z) (hwz : G.Adj w z) :
    ¬ (G.induce {v : Fin n | v ≠ u ∧ ¬ G.Adj u v}).Colorable 2 := by
  rintro ⟨cB⟩
  obtain ⟨cN⟩ := dc_nbr_is_k_sub_3_colorable (by omega) G hdbl u hwu hnw hzu hnz hwz
  apply hnot
  -- Color `N(u)` with `0 .. k - 4`, `u` with `k - 3`, and `B(u)` with `{k - 3, k - 2}`!
  let d : Fin n → Fin (k - 1) := fun x =>
    if hxN : G.Adj u x then
      ⟨(cN ⟨x, hxN⟩).val, by have := (cN ⟨x, hxN⟩).isLt; omega⟩
    else if hxu : x = u then
      ⟨k - 3, by omega⟩
    else
      ⟨(k - 3) + (cB ⟨x, ⟨hxu, hxN⟩⟩).val, by have := (cB ⟨x, ⟨hxu, hxN⟩⟩).isLt; omega⟩
  have hd_N : ∀ (x : Fin n) (hxN : G.Adj u x),
      d x = ⟨(cN ⟨x, hxN⟩).val, by have := (cN ⟨x, hxN⟩).isLt; omega⟩ := by
    intro x hxN; dsimp only [d]; rw [dif_pos hxN]
  have hd_u : d u = ⟨k - 3, by omega⟩ := by
    dsimp only [d]; rw [dif_neg (G.loopless.irrefl u), dif_pos rfl]
  have hd_B : ∀ (x : Fin n) (hxu : x ≠ u) (hxN : ¬ G.Adj u x),
      d x = ⟨(k - 3) + (cB ⟨x, ⟨hxu, hxN⟩⟩).val, by have := (cB ⟨x, ⟨hxu, hxN⟩⟩).isLt; omega⟩ := by
    intro x hxu hxN; dsimp only [d]; rw [dif_neg hxN, dif_neg hxu]
  refine ⟨Coloring.mk d ?_⟩
  intro p q hpq
  by_cases hpN : G.Adj u p
  · by_cases hqN : G.Adj u q
    · rw [hd_N p hpN, hd_N q hqN]
      intro he; have hv := congrArg Fin.val he; dsimp at hv
      exact cN.valid (show (G.induce {v : Fin n | G.Adj u v}).Adj ⟨p, hpN⟩ ⟨q, hqN⟩ from hpq) (Fin.ext hv)
    · by_cases hqu : q = u
      · rw [hqu, hd_N p hpN, hd_u]
        intro he; have hv := congrArg Fin.val he; dsimp at hv; have := (cN ⟨p, hpN⟩).isLt; omega
      · rw [hd_N p hpN, hd_B q hqu hqN]
        intro he; have hv := congrArg Fin.val he; dsimp at hv; have := (cN ⟨p, hpN⟩).isLt; omega
  · by_cases hpu : p = u
    · have hqN : G.Adj u q := hpu ▸ hpq
      rw [hpu, hd_u, hd_N q hqN]
      intro he; have hv := congrArg Fin.val he; dsimp at hv; have := (cN ⟨q, hqN⟩).isLt; omega
    · by_cases hqN : G.Adj u q
      · rw [hd_B p hpu hpN, hd_N q hqN]
        intro he; have hv := congrArg Fin.val he; dsimp at hv; have := (cN ⟨q, hqN⟩).isLt; omega
      · by_cases hqu : q = u
        · exact absurd (hqu ▸ hpq.symm) hpN
        · rw [hd_B p hpu hpN, hd_B q hqu hqN]
          intro he; have hv := congrArg Fin.val he; dsimp at hv
          exact cB.valid (show (G.induce {v : Fin n | v ≠ u ∧ ¬ G.Adj u v}).Adj ⟨p, ⟨hpu, hpN⟩⟩ ⟨q, ⟨hqu, hqN⟩⟩ from hpq)
            (Fin.ext (by omega))

/-- **Theorem 3 (`dc_diameter_ge_3_order_bound`)**:
If `δ(G) ≥ d` and two vertices `u, w` have `u ≠ w`, `¬ G.Adj u w`, and `N(u) ∩ N(w) = ∅`,
then **`2 * d + 2 ≤ n`**! (For `δ ≥ k + 1`, this gives `2 * k + 4 ≤ n`!) -/
theorem dc_diameter_ge_3_order_bound {n d : ℕ} (G : SimpleGraph (Fin n))
    (hdelta : ∀ v : Fin n, d ≤ (Finset.univ.filter (fun x : Fin n => G.Adj v x)).card)
    {u w : Fin n} (huw : u ≠ w) (hnadj : ¬ G.Adj u w)
    (hno_cn : ∀ x : Fin n, ¬ (G.Adj u x ∧ G.Adj w x)) :
    2 * d + 2 ≤ n := by
  let Nu := insert u (Finset.univ.filter (fun x : Fin n => G.Adj u x))
  let Nw := insert w (Finset.univ.filter (fun x : Fin n => G.Adj w x))
  have hdisj : Disjoint Nu Nw := by
    rw [Finset.disjoint_left]
    intro x hxu hxw
    rcases Finset.mem_insert.mp hxu with rfl | hxu'
    · rcases Finset.mem_insert.mp hxw with h1 | hxw'
      · exact huw h1
      · exact hnadj (Finset.mem_filter.mp hxw').2.symm
    · rcases Finset.mem_insert.mp hxw with h1 | hxw'
      · exact hnadj (h1 ▸ (Finset.mem_filter.mp hxu').2)
      · exact hno_cn x ⟨(Finset.mem_filter.mp hxu').2, (Finset.mem_filter.mp hxw').2⟩
  have hu_not : u ∉ Finset.univ.filter (fun x : Fin n => G.Adj u x) := by
    intro h; exact (Finset.mem_filter.mp h).2.ne rfl
  have hw_not : w ∉ Finset.univ.filter (fun x : Fin n => G.Adj w x) := by
    intro h; exact (Finset.mem_filter.mp h).2.ne rfl
  have hNu_ge : d + 1 ≤ Nu.card := by
    rw [Finset.card_insert_of_notMem hu_not]; have := hdelta u; omega
  have hNw_ge : d + 1 ≤ Nw.card := by
    rw [Finset.card_insert_of_notMem hw_not]; have := hdelta w; omega
  have hle := Finset.card_le_univ (Nu ∪ Nw)
  rw [Finset.card_union_of_disjoint hdisj, Fintype.card_fin] at hle
  omega

end Erdos628DCOutsideChromaticGe3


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

namespace Erdos628DCK7Deg8Complete

open Finset SimpleGraph
open scoped Classical

/-- **MASTER THEOREM (dc_k7_deg8_nbr_is_K8_minus_C8)**:
For ALL 
 ∈ ℕ, in ANY 7-chromatic double-critical graph G, every degree-8 vertex u
whose non-neighborhood B(u) contains an edge has G[N(u)] ≅ K_8 - C_8 UNIQUELY! -/
theorem dc_k7_deg8_nbr_is_K8_minus_C8 {n : ℕ} (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable 6)
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable 5)
    (u : Fin n) (hdeg8 : (Finset.univ.filter (fun v : Fin n => G.Adj u v)).card = 8)
    {w z : Fin n} (hwu : w ≠ u) (hnw : ¬ G.Adj u w) (hzu : z ≠ u) (hnz : ¬ G.Adj u z) (hwz : G.Adj w z) :
    ∃ e : Fin 8 → Fin n,
      Function.Injective e ∧
      (∀ i : Fin 8, G.Adj u (e i)) ∧
      (∀ v : Fin n, G.Adj u v → ∃ i : Fin 8, e i = v) ∧
      (∀ i j : Fin 8, i ≠ j → (G.Adj (e i) (e j) ↔ j ≠ i + 1 ∧ i ≠ j + 1)) := by
  let Nu := Finset.univ.filter (fun v : Fin n => G.Adj u v)
  let e0 : Fin 8 ≃ Nu := (Finset.equivFinOfCardEq hdeg8).symm
  -- Define the complement graph H on Fin 8 via e0.
  let H : SimpleGraph (Fin 8) :=
    { Adj := fun i j => i ≠ j ∧ ¬ G.Adj (e0 i).1 (e0 j).1
      symm := ⟨fun _ _ ⟨hne, hnadj⟩ => ⟨hne.symm, fun h => hnadj h.symm⟩⟩
      loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩ }
  have hcol4 : (G.induce {v : Fin n | G.Adj u v}).Colorable 4 :=
    Erdos628DCOutsideChromaticGe3.dc_nbr_is_k_sub_3_colorable (k := 7) (by omega) G hdbl u hwu hnw hzu hnz hwz
  -- Verify H is 2-regular!
  have hreg : ∀ i : Fin 8, (Finset.univ.filter (H.Adj i)).card = 2 := by
    intro i
    have hui : G.Adj u (e0 i).1 := (Finset.mem_filter.mp (e0 i).2).2
    let non := Finset.univ.filter (fun z : Fin n => G.Adj u z ∧ z ≠ (e0 i).1 ∧ ¬ G.Adj (e0 i).1 z)
    have hcard_eq : (Finset.univ.filter (H.Adj i)).card = non.card := by
      refine Finset.card_bij (fun j _ => (e0 j).1) ?_ ?_ ?_
      · intro j hj
        obtain ⟨hij, hnadj⟩ := (Finset.mem_filter.mp hj).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp (e0 j).2).2, ?_, hnadj⟩
        exact fun h => hij (e0.injective (Subtype.ext h.symm))
      · intro j₁ _ j₂ _ heq
        exact e0.injective (Subtype.ext heq)
      · intro v hv
        obtain ⟨huv, hvi, hniv⟩ := (Finset.mem_filter.mp hv).2
        let j := e0.symm ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩⟩
        have hjval : (e0 j).1 = v := congrArg Subtype.val (e0.apply_symm_apply _)
        refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hjval.symm ▸ hniv⟩, hjval⟩
        exact fun h => hvi (by rw [← hjval, ← h])
    have hle2 : non.card ≤ 2 :=
      Erdos628DeltaKPlus1.non_nbr_deg_le_two (k := 7) (by omega) G hnot hdbl hdeg8 hui
    have hge1 : 1 ≤ non.card := by
      obtain ⟨v, huv, hvi, hniv⟩ :=
        Erdos628DCK7Deg8Equitable.dc_k7_deg8_no_local_apex G hnot hdbl u hdeg8 hcol4 hui
      exact Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv, hvi, hniv⟩⟩
    have hne1 : non.card ≠ 1 := by
      intro h1
      obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp h1
      have hx_mem : x ∈ non := by rw [hx_eq]; simp
      obtain ⟨hux, hxi, hnix⟩ := (Finset.mem_filter.mp hx_mem).2
      exact Erdos628DeltaKPlus1.no_non_nbr_deg_one (k := 7) (by omega) G hnot hdbl hux hui hxi.symm
        (fun h => hnix h.symm)
        (fun z huz hzi hzx => by
          by_contra hniz
          have hz_mem : z ∈ non := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huz, hzi, hniz⟩
          rw [hx_eq, Finset.mem_singleton] at hz_mem
          exact hzx hz_mem)
    omega
  -- Verify H has no C_3!
  have hnoC3 : ∀ a b c : Fin 8, H.Adj a b → H.Adj b c → ¬ H.Adj c a := by
    intro a b c hab hbc hca
    have hua : G.Adj u (e0 a).1 := (Finset.mem_filter.mp (e0 a).2).2
    have hub : G.Adj u (e0 b).1 := (Finset.mem_filter.mp (e0 b).2).2
    have hba : (e0 b).1 ≠ (e0 a).1 := fun h => hab.1 (e0.injective (Subtype.ext h.symm))
    have hca_ne : (e0 c).1 ≠ (e0 a).1 := fun h => hca.1 (e0.injective (Subtype.ext h))
    have hcb_ne : (e0 c).1 ≠ (e0 b).1 := fun h => hbc.1 (e0.injective (Subtype.ext h.symm))
    exact Erdos628DeltaKPlus1.no_non_nbr_C3 (k := 7) (by omega) G hnot hdbl hua hub hba hab.2 (fun h => hca.2 h.symm)
      (fun z huz hza hzb hzc => by
        by_contra hnbz
        let j := e0.symm ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huz⟩⟩
        have hjval : (e0 j).1 = z := congrArg Subtype.val (e0.apply_symm_apply _)
        have hbj : H.Adj b j := ⟨fun h => hzb (hjval ▸ h ▸ rfl), hjval.symm ▸ hnbz⟩
        have hac_ne : a ≠ c := hca.1.symm
        have hsub : ({a, c} : Finset (Fin 8)) ⊆ Finset.univ.filter (H.Adj b) := by
          intro t ht; simp at ht; rcases ht with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab.symm⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbc⟩
        have heq := Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hac_ne, hreg b])
        have hj_in : j ∈ ({a, c} : Finset (Fin 8)) := by rw [heq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbj⟩
        simp at hj_in
        rcases hj_in with rfl | rfl
        · exact hza hjval.symm
        · exact hzc hjval.symm)
  -- Verify H has no C_4!
  have hnoC4 : ∀ a b c d : Fin 8, a ≠ c → b ≠ d → H.Adj a b → H.Adj b c → H.Adj c d → ¬ H.Adj d a := by
    intro a b c d hac hbd hab hbc hcd hda
    have hua : G.Adj u (e0 a).1 := (Finset.mem_filter.mp (e0 a).2).2
    have hub : G.Adj u (e0 b).1 := (Finset.mem_filter.mp (e0 b).2).2
    have hud : G.Adj u (e0 d).1 := (Finset.mem_filter.mp (e0 d).2).2
    have hba : (e0 b).1 ≠ (e0 a).1 := fun h => hab.1 (e0.injective (Subtype.ext h.symm))
    have hda_ne : (e0 d).1 ≠ (e0 a).1 := fun h => hda.1 (e0.injective (Subtype.ext h))
    have hbd_adj : G.Adj (e0 b).1 (e0 d).1 := by
      by_contra hnbd
      exact hnoC3 a b d hab ⟨hbd, hnbd⟩ hda
    have hall : ∀ (x y₁ y₂ : Fin 8), y₁ ≠ y₂ → H.Adj x y₁ → H.Adj x y₂ →
        ∀ z : Fin n, G.Adj u z → z ≠ (e0 y₁).1 → z ≠ (e0 x).1 → z ≠ (e0 y₂).1 → G.Adj (e0 x).1 z := by
      intro x y₁ y₂ hy12 hxy1 hxy2 z huz hzy1 hzx hzy2
      by_contra hnxz
      let j := e0.symm ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huz⟩⟩
      have hjval : (e0 j).1 = z := congrArg Subtype.val (e0.apply_symm_apply _)
      have hxj : H.Adj x j := ⟨fun h => hzx (hjval ▸ h ▸ rfl), hjval.symm ▸ hnxz⟩
      have hsub : ({y₁, y₂} : Finset (Fin 8)) ⊆ Finset.univ.filter (H.Adj x) := by
        intro t ht; simp at ht; rcases ht with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy1⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy2⟩
      have heq := Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hy12, hreg x])
      have hj_in : j ∈ ({y₁, y₂} : Finset (Fin 8)) := by rw [heq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxj⟩
      simp at hj_in
      rcases hj_in with rfl | rfl
      · exact hzy1 hjval.symm
      · exact hzy2 hjval.symm
    exact Erdos628DeltaKPlus1.no_non_nbr_C4 (k := 7) (by omega) G hnot hdbl hua hub hud hba hda_ne hbd_adj
      hab.2 (fun h => hda.2 h.symm)
      (fun z huz hza hzb hzc _ => hall b a c hac hab.symm hbc z huz hza hzb hzc)
      (fun z huz hza _ hzc hzd => hall d a c hac hda hcd.symm z huz hza hzd hzc)
  -- Apply 	wo_regular_girth5_on_8_is_C8!
  obtain ⟨π, hπ⟩ := Erdos628TwoRegularGirth5IsC8.two_regular_girth5_on_8_is_C8 H (fun v => by convert hreg v) hnoC3 hnoC4
  let e : Fin 8 → Fin n := fun i => (e0 (π i)).1
  refine ⟨e, fun i j hij => π.injective (e0.injective (Subtype.ext hij)),
    fun i => (Finset.mem_filter.mp (e0 (π i)).2).2,
    fun v huv => ⟨π.symm (e0.symm ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩⟩), by
      dsimp only [e]; rw [π.apply_symm_apply, e0.apply_symm_apply]⟩,
    fun i j hij => ?_⟩
  have hiff := hπ i j
  have hne : π i ≠ π j := fun h => hij (π.injective h)
  change G.Adj (e0 (π i)).1 (e0 (π j)).1 ↔ j ≠ i + 1 ∧ i ≠ j + 1
  constructor
  · intro hadj
    have hnotH : ¬ H.Adj (π i) (π j) := fun h => h.2 hadj
    rw [hiff] at hnotH
    push Not at hnotH
    exact hnotH
  · intro ⟨h1, h2⟩
    by_contra hnadj
    have hH : H.Adj (π i) (π j) := ⟨hne, hnadj⟩
    rcases hiff.mp hH with rfl | rfl
    · exact h1 rfl
    · exact h2 rfl

/-- **COROLLARY (`dc_k7_no_adj_deg8` — Pure Algebraic All-`n` Proof for `k = 7`!)**:
For ALL `n ∈ ℕ`, in ANY `7`-chromatic double-critical graph `G`, NO TWO ADJACENT VERTICES `u, v`
can both have degree `8` (each with an edge in its non-neighborhood)!
(The minimum-degree vertices `deg = 8` form an INDEPENDENT SET for all `n ∈ ℕ`!) -/
theorem dc_k7_no_adj_deg8 {n : ℕ} (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable 6)
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable 5)
    {u v : Fin n} (huv : G.Adj u v)
    (hdu : (Finset.univ.filter (fun x : Fin n => G.Adj u x)).card = 8)
    (hdv : (Finset.univ.filter (fun x : Fin n => G.Adj v x)).card = 8)
    {wu zu wv zv : Fin n}
    (hwu : wu ≠ u) (hnwu : ¬ G.Adj u wu) (hzu : zu ≠ u) (hnzu : ¬ G.Adj u zu) (hwzu : G.Adj wu zu)
    (hwv : wv ≠ v) (hnwv : ¬ G.Adj v wv) (hzv : zv ≠ v) (hnzv : ¬ G.Adj v zv) (hwzv : G.Adj wv zv) :
    False := by
  -- Step 1: Get `K_8 - C_8` cycle `e0` around `u`, and shift it so `e 0 = v`!
  obtain ⟨e0, he0_inj, he0_nbr, he0_cov, he0_adj⟩ :=
    dc_k7_deg8_nbr_is_K8_minus_C8 G hnot hdbl u hdu hwu hnwu hzu hnzu hwzu
  obtain ⟨iv, hiv⟩ := he0_cov v huv
  let e : Fin 8 → Fin n := fun i => e0 (iv + i)
  have he_inj : Function.Injective e := fun i j hij => by
    have := he0_inj hij; exact add_left_cancel this
  have he_nbr : ∀ i : Fin 8, G.Adj u (e i) := fun i => he0_nbr (iv + i)
  have he_cov : ∀ x : Fin n, G.Adj u x → ∃ i : Fin 8, e i = x := by
    intro x hux
    obtain ⟨j, hj⟩ := he0_cov x hux
    exact ⟨j - iv, by dsimp only [e]; rw [add_sub_cancel]; exact hj⟩
  have he_adj : ∀ i j : Fin 8, i ≠ j → (G.Adj (e i) (e j) ↔ j ≠ i + 1 ∧ i ≠ j + 1) := by
    intro i j hij
    have h1 := he0_adj (iv + i) (iv + j) (fun h => hij (add_left_cancel h))
    have ha : iv + j ≠ iv + i + 1 ↔ j ≠ i + 1 := by
      rw [add_assoc]; exact not_congr (add_left_cancel_iff)
    have hb : iv + i ≠ iv + j + 1 ↔ i ≠ j + 1 := by
      rw [add_assoc]; exact not_congr (add_left_cancel_iff)
    rwa [ha, hb] at h1
  have he0_eq_v : e 0 = v := by dsimp only [e]; rw [add_zero]; exact hiv
  -- Step 2: Get `K_8 - C_8` cycle `f` around `v`!
  obtain ⟨f, hf_inj, hf_nbr, hf_cov, hf_adj⟩ :=
    dc_k7_deg8_nbr_is_K8_minus_C8 G hnot hdbl v hdv hwv hnwv hzv hnzv hwzv
  -- Shift `f` so `f' 0 = u`!
  obtain ⟨iu, hiu⟩ := hf_cov u huv.symm
  let f' : Fin 8 → Fin n := fun i => f (iu + i)
  have hf'_inj : Function.Injective f' := fun i j hij => add_left_cancel (hf_inj hij)
  have hf'_nbr : ∀ i : Fin 8, G.Adj v (f' i) := fun i => hf_nbr (iu + i)
  have hf'_cov : ∀ x : Fin n, G.Adj v x → ∃ i : Fin 8, f' i = x := by
    intro x hvx
    obtain ⟨j, hj⟩ := hf_cov x hvx
    exact ⟨j - iu, by dsimp only [f']; rw [add_sub_cancel]; exact hj⟩
  have hf'_adj : ∀ i j : Fin 8, i ≠ j → (G.Adj (f' i) (f' j) ↔ j ≠ i + 1 ∧ i ≠ j + 1) := by
    intro i j hij
    have h1 := hf_adj (iu + i) (iu + j) (fun h => hij (add_left_cancel h))
    have ha : iu + j ≠ iu + i + 1 ↔ j ≠ i + 1 := by
      rw [add_assoc]; exact not_congr (add_left_cancel_iff)
    have hb : iu + i ≠ iu + j + 1 ↔ i ≠ j + 1 := by
      rw [add_assoc]; exact not_congr (add_left_cancel_iff)
    rwa [ha, hb] at h1
  have hf'0_eq_u : f' 0 = u := by dsimp only [f']; rw [add_zero]; exact hiu
  -- Step 3: Look at `b1 = f' 1` and `b7 = f' 7` (the two non-neighbors of `u = f' 0` in `N(v)`!).
  -- First show `f' 1 ∉ N[u]` and `f' 7 ∉ N[u]`, and `{e 2, e 3, e 4, e 5, e 6} = {f' 2, f' 3, f' 4, f' 5, f' 6}`!
  have hb1_ne_u : f' 1 ≠ u := fun h => by
    have := hf'_inj (h.trans hf'0_eq_u.symm); revert this; decide
  have hb1_nadj_u : ¬ G.Adj u (f' 1) := by
    rw [← hf'0_eq_u]
    intro hadj
    exact ((hf'_adj 0 1 (by decide)).mp hadj).1 (by decide)
  -- `e 2, e 3, e 4, e 5, e 6` are all neighbors of `v = e 0` and of `u = f' 0`!
  have he_in_f : ∀ i : Fin 8, 2 ≤ i.val → i.val ≤ 6 →
      ∃ j : Fin 8, f' j = e i ∧ 2 ≤ j.val ∧ j.val ≤ 6 := by
    intro i hi2 hi6
    have hv_ei : G.Adj v (e i) := by
      rw [← he0_eq_v]
      exact (he_adj 0 i (by revert hi2 hi6; fin_cases i <;> decide)).mpr
        (by revert hi2 hi6; fin_cases i <;> decide)
    obtain ⟨j, hj⟩ := hf'_cov (e i) hv_ei
    refine ⟨j, hj, ?_, ?_⟩
    · by_contra hlt
      have h01 : j = 0 ∨ j = 1 := by revert hlt; fin_cases j <;> decide
      rcases h01 with rfl | rfl
      · rw [hf'0_eq_u] at hj; exact (he_nbr i).ne hj
      · exact hb1_nadj_u (hj ▸ he_nbr i)
    · by_contra hgt
      have h7 : j = 7 := by revert hgt; fin_cases j <;> decide
      subst h7
      have h7nadj : ¬ G.Adj u (f' 7) := by
        rw [← hf'0_eq_u]; intro hadj
        exact ((hf'_adj 0 7 (by decide)).mp hadj).2 (by decide)
      exact h7nadj (hj ▸ he_nbr i)
  -- Since `f' 1` is non-adjacent in `N(v)` ONLY to `f' 0 = u` and `f' 2`,
  -- `f' 2` must be one of `e 2, e 3, e 4, e 5, e 6`; in fact its ONLY non-neighbor in `{f' 2..f' 6}`
  -- is `f' 3` (1 non-neighbor in `{e 2..e 6}`!), so `f' 2` MUST be `e 2` or `e 6`!
  have hf2_adj_u : G.Adj u (f' 2) := by
    rw [← hf'0_eq_u]
    exact (hf'_adj 0 2 (by decide)).mpr (by decide)
  obtain ⟨k2, hk2⟩ := he_cov (f' 2) hf2_adj_u
  have hk2_not_017 : k2 ≠ 0 ∧ k2 ≠ 1 ∧ k2 ≠ 7 := by
    refine ⟨?_, ?_, ?_⟩
    · intro h; rw [h, he0_eq_v] at hk2; exact (hf'_nbr 2).ne hk2
    · intro h; rw [h] at hk2
      have hv1 : G.Adj v (e 1) := hk2 ▸ hf'_nbr 2
      rw [← he0_eq_v] at hv1
      exact ((he_adj 0 1 (by decide)).mp hv1).1 (by decide)
    · intro h; rw [h] at hk2
      have hv7 : G.Adj v (e 7) := hk2 ▸ hf'_nbr 2
      rw [← he0_eq_v] at hv7
      exact ((he_adj 0 7 (by decide)).mp hv7).2 (by decide)
  -- Check `k2 = 2` or `k2 = 6` (if `k2 ∈ {3, 4, 5}`, `e k2` has TWO non-neighbors in `{e 2..e 6}`,
  -- namely `e (k2 - 1)` and `e (k2 + 1)`, both in `{f' 2..f' 6}`, contradicting `f' 2` having only `f' 3`!)
  have hk2_2_or_6 : k2 = 2 ∨ k2 = 6 := by
    by_contra hnot26
    have hk2_345 : k2 = 3 ∨ k2 = 4 ∨ k2 = 5 := by
      revert hnot26 hk2_not_017; fin_cases k2 <;> decide
    have hprev_range : 2 ≤ (k2 - 1).val ∧ (k2 - 1).val ≤ 6 := by
      rcases hk2_345 with rfl | rfl | rfl <;> decide
    have hnext_range : 2 ≤ (k2 + 1).val ∧ (k2 + 1).val ≤ 6 := by
      rcases hk2_345 with rfl | rfl | rfl <;> decide
    obtain ⟨j1, hj1, hj1_lo, hj1_hi⟩ := he_in_f (k2 - 1) hprev_range.1 hprev_range.2
    obtain ⟨j2, hj2, hj2_lo, hj2_hi⟩ := he_in_f (k2 + 1) hnext_range.1 hnext_range.2
    have h1ne : k2 - 1 ≠ k2 := by rcases hk2_345 with rfl | rfl | rfl <;> decide
    have h2ne : k2 + 1 ≠ k2 := by rcases hk2_345 with rfl | rfl | rfl <;> decide
    have h12ne : k2 - 1 ≠ k2 + 1 := by rcases hk2_345 with rfl | rfl | rfl <;> decide
    have hn1 : ¬ G.Adj (f' 2) (f' j1) := by
      rw [← hk2, hj1]; intro hadj
      exact ((he_adj k2 (k2 - 1) h1ne.symm).mp hadj).2 (by rcases hk2_345 with rfl | rfl | rfl <;> decide)
    have hn2 : ¬ G.Adj (f' 2) (f' j2) := by
      rw [← hk2, hj2]; intro hadj
      exact ((he_adj k2 (k2 + 1) h2ne.symm).mp hadj).1 (by rcases hk2_345 with rfl | rfl | rfl <;> decide)
    have hj1_eq3 : j1 = 3 := by
      have hj1_ne2 : j1 ≠ 2 := fun h => h1ne (he_inj (by rw [← hj1, h, ← hk2]))
      by_contra hne3
      exact hn1 ((hf'_adj 2 j1 hj1_ne2.symm).mpr (by revert hj1_lo hj1_hi hj1_ne2 hne3; fin_cases j1 <;> decide))
    have hj2_eq3 : j2 = 3 := by
      have hj2_ne2 : j2 ≠ 2 := fun h => h2ne (he_inj (by rw [← hj2, h, ← hk2]))
      by_contra hne3
      exact hn2 ((hf'_adj 2 j2 hj2_ne2.symm).mpr (by revert hj2_lo hj2_hi hj2_ne2 hne3; fin_cases j2 <;> decide))
    exact h12ne (he_inj (by rw [← hj1, ← hj2, hj1_eq3, hj2_eq3]))
  -- Now `f' 1` is adjacent to EVERY `e i` (`i ∈ {2..6}`) EXCEPT `e k2`!
  have hb1_adj_e : ∀ i : Fin 8, 2 ≤ i.val → i.val ≤ 6 → i ≠ k2 → G.Adj (f' 1) (e i) := by
    intro i hi2 hi6 hik2
    obtain ⟨j, hj, hjlo, hjhi⟩ := he_in_f i hi2 hi6
    have hjne2 : j ≠ 2 := fun h => hik2 (he_inj (by rw [← hj, h, ← hk2]))
    rw [← hj]
    exact (hf'_adj 1 j (by revert hjlo hjhi; fin_cases j <;> decide)).mpr
      (by revert hjlo hjhi hjne2; fin_cases j <;> decide)
  -- Apply `no_outside_hits_cycle_arc`!
  -- If `k2 = 2`: `f' 1` hits `e 0 = v` and `e 3, e 4, e 5, e 6` directly!
  -- If `k2 = 6`: reverse `e` (`eRev i = e (-i)`), then `f' 1` hits `eRev 0 = v` and `eRev 3, 4, 5, 6` (`= e 5, 4, 3, 2`)!
  rcases hk2_2_or_6 with rfl | rfl
  · exact Erdos628DeltaKPlus1.no_outside_hits_cycle_arc (k := 7) (by omega) G hnot hdbl
      hb1_ne_u hb1_nadj_u e he_inj he_nbr he_cov
      (fun h => ((he_adj 1 0 (by decide)).mp h).2 (by decide))
      (fun h => ((he_adj 1 2 (by decide)).mp h).1 (by decide))
      (fun i hi3 hi6 => (he_adj 0 i (by revert hi3 hi6; fin_cases i <;> decide)).mpr
        (by revert hi3 hi6; fin_cases i <;> decide))
      (by change G.Adj (f' 1) (e 0); rw [he0_eq_v]; exact (hf'_nbr 1).symm)
      (fun i hi3 hi6 => hb1_adj_e i (by omega) hi6 (by revert hi3 hi6; fin_cases i <;> decide))
  · let eR : Fin 8 → Fin n := fun i => e (-i)
    exact Erdos628DeltaKPlus1.no_outside_hits_cycle_arc (k := 7) (by omega) G hnot hdbl
      hb1_ne_u hb1_nadj_u eR
      (fun i j hij => neg_inj.mp (he_inj hij))
      (fun i => he_nbr (-i))
      (fun x hux => by obtain ⟨i, hi⟩ := he_cov x hux; exact ⟨-i, by dsimp only [eR]; rw [neg_neg]; exact hi⟩)
      (by intro h; change G.Adj (e (-1)) (e (-0)) at h; rw [neg_zero] at h; exact ((he_adj (-1) 0 (by decide)).mp h).1 (by decide))
      (by intro h; change G.Adj (e (-1)) (e (-2)) at h; exact ((he_adj (-1) (-2) (by decide)).mp h).2 (by decide))
      (fun i hi3 hi6 => by
        change G.Adj (e (-0)) (e (-i))
        exact (he_adj (-0) (-i) (by revert hi3 hi6; fin_cases i <;> decide)).mpr
          (by revert hi3 hi6; fin_cases i <;> decide))
      (by change G.Adj (f' 1) (e (-0)); rw [neg_zero, he0_eq_v]; exact (hf'_nbr 1).symm)
      (fun i hi3 hi6 => by
        dsimp only [eR]
        exact hb1_adj_e (-i) (by revert hi3 hi6; fin_cases i <;> decide)
          (by revert hi3 hi6; fin_cases i <;> decide) (by revert hi3 hi6; fin_cases i <;> decide))

end Erdos628DCK7Deg8Complete


/-!
# Erdős Problem #628 — Local Claw-Center Theorem & Claw-Free Double-Critical (`k = 5, 6, 7`)
(Huang–Yu 2016 for `k = 6`, Rolek–Song 2017 for `k = 7`, ALL `n ∈ ℕ`)

1. **`dc_every_vertex_claw_center_k5_k6`**: For `k ∈ {5, 6}` and ALL `n ∈ ℕ`, in ANY
   `k`-chromatic double-critical graph with no isolated vertices, EVERY non-apex vertex `u`
   is the center of an induced claw `K_{1, 3}` (i.e., `α(G[N(u)]) ≥ 3`)!
   **Proof (2 lines from our unified degree inequality):**
   `G[N(u)]` is `(k - 3)`-colorable; if `α(G[N(u)]) ≤ 2`, then `deg(u) ≤ 2 * (k - 3) ≤ 6`,
   contradicting `deg(u) ≥ 8` (`(k - 4) * deg(u) ≥ (k - 3) * (k - 1)` at `k = 5, 6`)!
2. **`dc_k6_claw_free_impossible`** (Huang–Yu 2016, unconditional for ALL `n ∈ ℕ`):
   No `K_6`-free `6`-chromatic double-critical graph (with no isolated vertices) is claw-free!
3. **`dc_k7_non_claw_center_deg_eq_8`** (Rolek–Song 2017 bridge for `k = 7`, ALL `n ∈ ℕ`):
   At `k = 7`, every non-apex vertex `u` that is NOT a claw center satisfies `deg(u) = 8`!
   (Combined with `dc_k7_no_adj_deg8` in `Erdos628_dc_k7_deg8_is_K8_minus_C8_complete.lean`,
   every edge has at least one claw-center endpoint, so NO `K_7`-free `7`-chromatic
   double-critical graph is claw-free!)

Pure-math, all-`n`, standard Lean 4 axioms only.
-/

open SimpleGraph Finset
open scoped Classical

namespace Erdos628DCClawFree

private lemma common_color_in_every_col {n k : ℕ} (hk : 2 ≤ k) (G : SimpleGraph (Fin n))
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
      if c ⟨x, hx⟩ = col ∧ G.Adj u x then ⟨k - 2, by omega⟩
      else ⟨(c ⟨x, hx⟩).val, by have := (c ⟨x, hx⟩).isLt; omega⟩
    else if x = u then ⟨col.val, by have := col.isLt; omega⟩ else ⟨k - 2, by omega⟩
  have hd_u : dFun u = ⟨col.val, by have := col.isLt; omega⟩ := by simp [dFun]
  have hd_v : dFun v = ⟨k - 2, by omega⟩ := by
    have hvnot : v ∉ ({u, v} : Set (Fin n))ᶜ := by simp
    dsimp only [dFun]; rw [dif_neg hvnot, if_neg huv.ne.symm]
  have hd_mem : ∀ (x : Fin n) (hx : x ∈ ({u, v} : Set (Fin n))ᶜ),
      dFun x = if c ⟨x, hx⟩ = col ∧ G.Adj u x then ⟨k - 2, by omega⟩
        else ⟨(c ⟨x, hx⟩).val, by have := (c ⟨x, hx⟩).isLt; omega⟩ := by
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

lemma common_nbr_card_ge {n k : ℕ} (hk : 2 ≤ k) (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (k - 1))
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable (k - 2))
    {u v : Fin n} (huv : G.Adj u v) :
    k - 2 ≤ (Finset.univ.filter (fun z : Fin n => G.Adj u z ∧ G.Adj v z)).card := by
  obtain ⟨c⟩ := hdbl huv
  let cn := Finset.univ.filter (fun z : Fin n => G.Adj u z ∧ G.Adj v z)
  have hcn_in : ∀ z : Fin n, z ∈ cn → z ∈ ({u, v} : Set (Fin n))ᶜ := by
    intro z hz hmem
    have hspec := (Finset.mem_filter.mp hz).2
    rcases hmem with rfl | rfl
    · exact hspec.1.ne rfl
    · exact hspec.2.ne rfl
  let img := cn.attach.image (fun z => c ⟨z.1, hcn_in z.1 z.2⟩)
  have hsub : (Finset.univ : Finset (Fin (k - 2))) ⊆ img := by
    intro col _
    obtain ⟨z, _, huz, hvz, hcz⟩ := common_color_in_every_col hk G hnot huv c col
    exact Finset.mem_image.mpr ⟨⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huz, hvz⟩⟩, Finset.mem_attach _ _, hcz⟩
  have hle1 := Finset.card_le_card hsub
  have hle2 : img.card ≤ cn.attach.card := Finset.card_image_le
  rw [Finset.card_univ, Fintype.card_fin] at hle1
  rw [Finset.card_attach] at hle2
  exact hle1.trans hle2

lemma dc_outside_has_edge {n k : ℕ} (hk : 4 ≤ k) (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (k - 1))
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable (k - 2))
    {u b : Fin n} (hbu : b ≠ u) (hnb : ¬ G.Adj u b)
    (hb_nbr : ∃ w : Fin n, G.Adj b w) :
    ∃ w : Fin n, G.Adj b w ∧ w ≠ u ∧ ¬ G.Adj u w := by
  by_contra hno
  push Not at hno
  rcases hb_nbr with ⟨w, hbw⟩
  obtain ⟨c⟩ := hdbl hbw
  have huw : u ≠ w := fun h => hnb (h ▸ hbw.symm)
  have hu_in : u ∈ ({b, w} : Set (Fin n))ᶜ := by simp [hbu.symm, huw]
  obtain ⟨z, hz_in, hbz, _, hcz⟩ := common_color_in_every_col (by omega) G hnot hbw c (c ⟨u, hu_in⟩)
  have hzu : z ≠ u := fun h => hnb (h ▸ hbz.symm)
  have huz : G.Adj u z := hno z hbz hzu
  exact c.valid (show (G.induce ({b, w} : Set (Fin n))ᶜ).Adj ⟨u, hu_in⟩ ⟨z, hz_in⟩ from huz) hcz.symm

private lemma dc_nbr_is_k_sub_3_colorable {n k : ℕ} (hk : 3 ≤ k) (G : SimpleGraph (Fin n))
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable (k - 2))
    (u : Fin n) {w z : Fin n}
    (hwu : w ≠ u) (hnw : ¬ G.Adj u w) (hzu : z ≠ u) (hnz : ¬ G.Adj u z) (hwz : G.Adj w z) :
    (G.induce {v : Fin n | G.Adj u v}).Colorable (k - 3) := by
  obtain ⟨c⟩ := hdbl hwz
  have hu_in : u ∈ ({w, z} : Set (Fin n))ᶜ := by simp [hwu.symm, hzu.symm]
  have hNu_in : ∀ v : Fin n, G.Adj u v → v ∈ ({w, z} : Set (Fin n))ᶜ := by
    intro v huv hmem
    rcases hmem with h1 | h2
    · exact hnw (h1 ▸ huv)
    · exact hnz ((Set.mem_singleton_iff.mp h2) ▸ huv)
  let cu := c ⟨u, hu_in⟩
  let rest : Finset (Fin (k - 2)) := Finset.univ.erase cu
  have hrest_card : rest.card = k - 3 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; omega
  let eRest : rest ≃ Fin (k - 3) := Finset.equivFinOfCardEq hrest_card
  have hne_cu : ∀ v : ↥{v : Fin n | G.Adj u v}, c ⟨v.1, hNu_in v.1 v.2⟩ ≠ cu := fun v h =>
    c.valid (show (G.induce ({w, z} : Set (Fin n))ᶜ).Adj ⟨u, hu_in⟩ ⟨v.1, hNu_in v.1 v.2⟩ from v.2) h.symm
  refine ⟨Coloring.mk
    (fun v => eRest ⟨c ⟨v.1, hNu_in v.1 v.2⟩, Finset.mem_erase.mpr ⟨hne_cu v, Finset.mem_univ _⟩⟩) ?_⟩
  intro p q hpq heq
  have hinj := congrArg Subtype.val (eRest.injective heq)
  exact c.valid (show (G.induce ({w, z} : Set (Fin n))ᶜ).Adj ⟨p.1, hNu_in p.1 p.2⟩ ⟨q.1, hNu_in q.1 q.2⟩ from hpq) hinj

private lemma dc_unified_deg_ineq {n k : ℕ} (hk : 5 ≤ k) (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (k - 1))
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable (k - 2))
    (u : Fin n) (hdeg1 : ∃ v : Fin n, G.Adj u v)
    {w z : Fin n} (hwu : w ≠ u) (hnw : ¬ G.Adj u w) (hzu : z ≠ u) (hnz : ¬ G.Adj u z) (hwz : G.Adj w z) :
    (k - 3) * (k - 1) ≤ (k - 4) * (Finset.univ.filter (fun v : Fin n => G.Adj u v)).card := by
  have hcol := dc_nbr_is_k_sub_3_colorable (by omega) G hdbl u hwu hnw hzu hnz hwz
  let Nu := Finset.univ.filter (fun v : Fin n => G.Adj u v)
  change (k - 3) * (k - 1) ≤ (k - 4) * Nu.card
  obtain ⟨c⟩ := hcol
  have hdeg : k ≤ Nu.card := by
    obtain ⟨v₀, huv₀⟩ := hdeg1
    have hge_km1 : k - 1 ≤ Nu.card := by
      have hcn := common_nbr_card_ge (by omega) G hnot hdbl huv₀
      let cn := Finset.univ.filter (fun z : Fin n => G.Adj u z ∧ G.Adj v₀ z)
      have hv₀_not : v₀ ∉ cn := fun h => (Finset.mem_filter.mp h).2.2.ne rfl
      have hsub : insert v₀ cn ⊆ Nu := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv₀⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz').2.1⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hv₀_not] at hle
      change k - 2 ≤ cn.card at hcn
      omega
    by_contra hlt
    have hNu_eq : Nu.card = k - 1 := by omega
    have hinj : Function.Injective c := by
      intro x y hxy
      by_contra hne
      have hxNu : x.1 ∈ Nu := Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩
      have hyNu : y.1 ∈ Nu := Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩
      let cn := Finset.univ.filter (fun z : Fin n => G.Adj u z ∧ G.Adj x.1 z)
      have hsub : cn ⊆ Nu.erase x.1 := by
        intro z hz
        obtain ⟨huz, hxz⟩ := (Finset.mem_filter.mp hz).2
        exact Finset.mem_erase.mpr ⟨hxz.ne.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huz⟩⟩
      have hcn_ge : k - 2 ≤ cn.card := common_nbr_card_ge (by omega) G hnot hdbl x.2
      have herase : (Nu.erase x.1).card = k - 2 := by rw [Finset.card_erase_of_mem hxNu, hNu_eq]; omega
      have heq : cn = Nu.erase x.1 := Finset.eq_of_subset_of_card_le hsub (by omega)
      have hy_in : y.1 ∈ cn := by
        rw [heq]; exact Finset.mem_erase.mpr ⟨fun h => hne (Subtype.ext h.symm), hyNu⟩
      exact c.valid (show (G.induce {v : Fin n | G.Adj u v}).Adj x y from (Finset.mem_filter.mp hy_in).2.2) hxy
    have hle := Fintype.card_le_of_injective c hinj
    have hcard : Fintype.card {v : Fin n | G.Adj u v} = Nu.card :=
      Fintype.card_of_subtype Nu (fun z => by simp [Nu])
    rw [hcard, hNu_eq, Fintype.card_fin] at hle
    omega
  let C : Fin (k - 3) → Finset (Fin n) := fun i =>
    Nu.filter (fun v => ∃ hv : G.Adj u v, c ⟨v, hv⟩ = i)
  have hC_bound : ∀ i : Fin (k - 3), (C i).card + (k - 1) ≤ Nu.card := by
    intro i
    by_cases hne : (C i).Nonempty
    · have hsub : C i ⊆ Nu := Finset.filter_subset _ _
      have hind : ∀ x ∈ C i, ∀ y ∈ C i, ¬ G.Adj x y := by
        intro x hx y hy hxy
        obtain ⟨hx', hcx⟩ := (Finset.mem_filter.mp hx).2
        obtain ⟨hy', hcy⟩ := (Finset.mem_filter.mp hy).2
        exact c.valid (show (G.induce {v : Fin n | G.Adj u v}).Adj ⟨x, hx'⟩ ⟨y, hy'⟩ from hxy) (hcx.trans hcy.symm)
      have hJge : k - 1 ≤ (Nu \ C i).card := by
        by_contra hlt
        push Not at hlt
        obtain ⟨v, hvI⟩ := hne
        have huv : G.Adj u v := (Finset.mem_filter.mp (hsub hvI)).2
        have hcn_sub : Finset.univ.filter (fun y : Fin n => G.Adj u y ∧ G.Adj v y) ⊆ Nu \ C i := by
          intro y hy
          obtain ⟨huy, hvy⟩ := (Finset.mem_filter.mp hy).2
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, huy⟩, fun hyI => hind v hvI y hyI hvy⟩
        have hJ_ge_km2 : k - 2 ≤ (Nu \ C i).card :=
          (common_nbr_card_ge (by omega) G hnot hdbl huv).trans (Finset.card_le_card hcn_sub)
        have hJeq : (Nu \ C i).card = k - 2 := by omega
        have hIcard : 2 ≤ (C i).card := by
          have h1 : (Nu \ C i).card = Nu.card - (C i).card := Finset.card_sdiff_of_subset hsub
          have h2 : (C i).card ≤ Nu.card := Finset.card_le_card hsub
          omega
        obtain ⟨v', hv'⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hvI]; omega : 0 < ((C i).erase v).card)
        have hvv' : v' ≠ v := (Finset.mem_erase.mp hv').1
        have hv'I : v' ∈ C i := (Finset.mem_erase.mp hv').2
        have huv' : G.Adj u v' := (Finset.mem_filter.mp (hsub hv'I)).2
        have hcn'_sub : Finset.univ.filter (fun y : Fin n => G.Adj u y ∧ G.Adj v' y) ⊆ Nu \ C i := by
          intro y hy
          obtain ⟨huy, hv'y⟩ := (Finset.mem_filter.mp hy).2
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, huy⟩, fun hyI => hind v' hv'I y hyI hv'y⟩
        have hcn'_ge := common_nbr_card_ge (by omega) G hnot hdbl huv'
        have hcn'_eq : Finset.univ.filter (fun y : Fin n => G.Adj u y ∧ G.Adj v' y) = Nu \ C i :=
          Finset.eq_of_subset_of_card_le hcn'_sub (by omega)
        obtain ⟨c2⟩ := hdbl huv
        have hv'_in : v' ∈ ({u, v} : Set (Fin n))ᶜ := by simp [huv'.ne.symm, hvv']
        obtain ⟨y, hy_in, huy, hvy, hcy⟩ := common_color_in_every_col (by omega) G hnot huv c2 (c2 ⟨v', hv'_in⟩)
        have hyJ : y ∈ Nu \ C i := hcn_sub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huy, hvy⟩)
        have hy_cn' : y ∈ Finset.univ.filter (fun y : Fin n => G.Adj u y ∧ G.Adj v' y) := by rw [hcn'_eq]; exact hyJ
        exact c2.valid (show (G.induce ({u, v} : Set (Fin n))ᶜ).Adj ⟨v', hv'_in⟩ ⟨y, hy_in⟩ from
          (Finset.mem_filter.mp hy_cn').2.2) hcy.symm
      have hsdiff : (Nu \ C i).card = Nu.card - (C i).card := Finset.card_sdiff_of_subset hsub
      have hle : (C i).card ≤ Nu.card := Finset.card_le_card hsub
      omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [hne, Finset.card_empty]; omega
  have hsum_le : ∑ i : Fin (k - 3), ((C i).card + (k - 1)) ≤ ∑ _i : Fin (k - 3), Nu.card :=
    Finset.sum_le_sum (fun i _ => hC_bound i)
  have hsum_C : ∑ i : Fin (k - 3), (C i).card = Nu.card := by
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin (k - 3))) : Set (Fin (k - 3))) C := by
      intro i _ j _ hij; change Disjoint (C i) (C j); rw [Finset.disjoint_left]
      intro v hvi hvj
      obtain ⟨_, hc1⟩ := (Finset.mem_filter.mp hvi).2
      obtain ⟨_, hc2⟩ := (Finset.mem_filter.mp hvj).2
      exact hij (hc1.symm.trans hc2)
    have hunion : Finset.univ.biUnion C = Nu := by
      ext v
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, C, Finset.mem_filter]
      constructor
      · rintro ⟨_, h, _⟩; exact h
      · intro hv; exact ⟨c ⟨v, (Finset.mem_filter.mp hv).2⟩, hv, (Finset.mem_filter.mp hv).2, rfl⟩
    rw [← hunion, Finset.card_biUnion hdisj]
  rw [Finset.sum_add_distrib, hsum_C, Finset.sum_const, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, smul_eq_mul] at hsum_le
  have hmul : (k - 3) * Nu.card = Nu.card + (k - 4) * Nu.card := by
    have hsplit : k - 3 = 1 + (k - 4) := by omega
    rw [hsplit, Nat.add_mul, Nat.one_mul]
  omega

/-- If `G[N(u)]` is `r`-colorable and `u` is NOT the center of an induced claw `K_{1, 3}`,
    then `deg(u) ≤ 2 * r`. -/
private lemma deg_le_two_mul_of_no_claw_at {n r : ℕ} (G : SimpleGraph (Fin n)) (u : Fin n)
    (hcol : (G.induce {v : Fin n | G.Adj u v}).Colorable r)
    (hnoclaw : ∀ a b c : Fin n, G.Adj u a → G.Adj u b → G.Adj u c →
      a ≠ b → b ≠ c → a ≠ c → G.Adj a b ∨ G.Adj b c ∨ G.Adj a c) :
    (Finset.univ.filter (fun v : Fin n => G.Adj u v)).card ≤ 2 * r := by
  obtain ⟨c⟩ := hcol
  let Nu := Finset.univ.filter (fun v : Fin n => G.Adj u v)
  let C : Fin r → Finset (Fin n) := fun i =>
    Nu.filter (fun v => ∃ hv : G.Adj u v, c ⟨v, hv⟩ = i)
  have hC_le : ∀ i : Fin r, (C i).card ≤ 2 := by
    intro i; by_contra hgt
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < (C i).card)
    obtain ⟨b, hb⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem ha]; omega : 0 < ((C i).erase a).card)
    have hab : b ≠ a := (Finset.mem_erase.mp hb).1
    have hbC : b ∈ C i := (Finset.mem_erase.mp hb).2
    obtain ⟨d, hd⟩ := Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem hb, Finset.card_erase_of_mem ha]; omega :
      0 < (((C i).erase a).erase b).card)
    have hdb : d ≠ b := (Finset.mem_erase.mp hd).1
    have hda : d ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hd).2).1
    have hdC : d ∈ C i := (Finset.mem_erase.mp (Finset.mem_erase.mp hd).2).2
    obtain ⟨hua, hca⟩ := (Finset.mem_filter.mp ha).2
    obtain ⟨hub, hcb⟩ := (Finset.mem_filter.mp hbC).2
    obtain ⟨hud, hcd⟩ := (Finset.mem_filter.mp hdC).2
    rcases hnoclaw a b d hua hub hud hab.symm hdb.symm hda.symm with h | h | h
    · exact c.valid (show (G.induce {v : Fin n | G.Adj u v}).Adj ⟨a, hua⟩ ⟨b, hub⟩ from h) (hca.trans hcb.symm)
    · exact c.valid (show (G.induce {v : Fin n | G.Adj u v}).Adj ⟨b, hub⟩ ⟨d, hud⟩ from h) (hcb.trans hcd.symm)
    · exact c.valid (show (G.induce {v : Fin n | G.Adj u v}).Adj ⟨a, hua⟩ ⟨d, hud⟩ from h) (hca.trans hcd.symm)
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin r)) : Set (Fin r)) C := by
    intro i _ j _ hij; change Disjoint (C i) (C j); rw [Finset.disjoint_left]
    intro v hvi hvj
    exact hij ((Finset.mem_filter.mp hvi).2.2.symm.trans (Finset.mem_filter.mp hvj).2.2)
  have hunion : Finset.univ.biUnion C = Nu := by
    ext v; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, C, Finset.mem_filter]
    constructor
    · rintro ⟨_, h, _⟩; exact h
    · intro hv; exact ⟨c ⟨v, (Finset.mem_filter.mp hv).2⟩, hv, (Finset.mem_filter.mp hv).2, rfl⟩
  calc Nu.card = (Finset.univ.biUnion C).card := by rw [hunion]
    _ = ∑ i : Fin r, (C i).card := Finset.card_biUnion hdisj
    _ ≤ ∑ _i : Fin r, 2 := Finset.sum_le_sum (fun i _ => hC_le i)
    _ = r * 2 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    _ = 2 * r := Nat.mul_comm _ _

/-- **Theorem 1 (`dc_every_vertex_claw_center_k5_k6`)**:
For `k ∈ {5, 6}` and ALL `n ∈ ℕ`, in ANY `k`-chromatic double-critical graph with no
isolated vertices, EVERY non-apex vertex `u` is the center of an induced claw `K_{1, 3}`! -/
theorem dc_every_vertex_claw_center_k5_k6 {n k : ℕ} (hk : k = 5 ∨ k = 6)
    (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (k - 1))
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable (k - 2))
    (hno_iso : ∀ v : Fin n, ∃ w : Fin n, G.Adj v w)
    (u : Fin n) (hnon_apex : ∃ b : Fin n, b ≠ u ∧ ¬ G.Adj u b) :
    ∃ a b c : Fin n, G.Adj u a ∧ G.Adj u b ∧ G.Adj u c ∧
      a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ ¬ G.Adj a b ∧ ¬ G.Adj b c ∧ ¬ G.Adj a c := by
  by_contra hno
  push Not at hno
  have hnoclaw : ∀ a b c : Fin n, G.Adj u a → G.Adj u b → G.Adj u c →
      a ≠ b → b ≠ c → a ≠ c → G.Adj a b ∨ G.Adj b c ∨ G.Adj a c := by
    intro a b c hua hub huc hab hbc hac
    by_contra h; push Not at h
    exact h.2.2 (hno a b c hua hub huc hab hbc hac h.1 h.2.1)
  obtain ⟨b, hbu, hnb⟩ := hnon_apex
  obtain ⟨w, hbw, hwu, hnw⟩ := dc_outside_has_edge (by omega) G hnot hdbl hbu hnb (hno_iso b)
  have hcol := dc_nbr_is_k_sub_3_colorable (by omega) G hdbl u hbu hnb hwu hnw hbw
  have hle := deg_le_two_mul_of_no_claw_at G u hcol hnoclaw
  have hge := dc_unified_deg_ineq (by omega) G hnot hdbl u (hno_iso u) hbu hnb hwu hnw hbw
  rcases hk with rfl | rfl <;> omega

/-- **Theorem 2 (`dc_k6_claw_free_impossible`, Huang–Yu 2016, ALL `n ∈ ℕ`)**:
No `K_6`-free `6`-chromatic double-critical graph (with no isolated vertices) is claw-free! -/
theorem dc_k6_claw_free_impossible {n : ℕ}
    (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable 5)
    (hcf : G.CliqueFree 6)
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable 4)
    (hno_iso : ∀ v : Fin n, ∃ w : Fin n, G.Adj v w)
    (hclaw_free : ∀ u a b c : Fin n, G.Adj u a → G.Adj u b → G.Adj u c →
      a ≠ b → b ≠ c → a ≠ c → G.Adj a b ∨ G.Adj b c ∨ G.Adj a c) :
    False := by
  -- Since G is K_6-free and not 5-colorable, G has a non-edge u b!
  have hnon_edge : ∃ u b : Fin n, b ≠ u ∧ ¬ G.Adj u b := by
    by_contra hall; push Not at hall
    have hn6 : 6 ≤ n := by
      by_contra hlt
      exact hnot ⟨Coloring.mk (fun v => ⟨v.val, by have := v.isLt; omega⟩)
        (fun hxy heq => hxy.ne (Fin.ext (by simpa using heq)))⟩
    obtain ⟨K, _, hK_card⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n))) (by simpa using hn6)
    exact hcf K ⟨fun x _ y _ hxy => hall x y hxy.symm, hK_card⟩
  obtain ⟨u, b, hbu, hnb⟩ := hnon_edge
  obtain ⟨a, b', c, hua, hub', huc, hab, hbc, hac, h1, h2, h3⟩ :=
    dc_every_vertex_claw_center_k5_k6 (Or.inr rfl) G hnot hdbl hno_iso u ⟨b, hbu, hnb⟩
  rcases hclaw_free u a b' c hua hub' huc hab hbc hac with h | h | h
  · exact h1 h
  · exact h2 h
  · exact h3 h

/-- **Theorem 3 (`dc_k7_non_claw_center_deg_eq_8`, Rolek–Song 2017 bridge, ALL `n ∈ ℕ`)**:
At `k = 7`, every non-apex vertex `u` that is NOT a claw center MUST have `deg(u) = 8`!
Combined with `dc_k7_no_adj_deg8` (File #46), no two non-claw-center vertices can be adjacent,
so NO `K_7`-free `7`-chromatic double-critical graph is claw-free! -/
theorem dc_k7_non_claw_center_deg_eq_8 {n : ℕ}
    (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable 6)
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable 5)
    (hno_iso : ∀ v : Fin n, ∃ w : Fin n, G.Adj v w)
    (u : Fin n) (hnon_apex : ∃ b : Fin n, b ≠ u ∧ ¬ G.Adj u b)
    (hnoclaw : ∀ a b c : Fin n, G.Adj u a → G.Adj u b → G.Adj u c →
      a ≠ b → b ≠ c → a ≠ c → G.Adj a b ∨ G.Adj b c ∨ G.Adj a c) :
    (Finset.univ.filter (fun v : Fin n => G.Adj u v)).card = 8 := by
  obtain ⟨b, hbu, hnb⟩ := hnon_apex
  obtain ⟨w, hbw, hwu, hnw⟩ := dc_outside_has_edge (by omega : 4 ≤ 7) G hnot hdbl hbu hnb (hno_iso b)
  have hcol := dc_nbr_is_k_sub_3_colorable (by omega : 3 ≤ 7) G hdbl u hbu hnb hwu hnw hbw
  have hle := deg_le_two_mul_of_no_claw_at G u hcol hnoclaw
  have hge := dc_unified_deg_ineq (by omega : 5 ≤ 7) G hnot hdbl u (hno_iso u) hbu hnb hwu hnw hbw
  omega

end Erdos628DCClawFree


namespace Erdos628DCK7ClawFreeComplete

open SimpleGraph Finset
open scoped Classical

/-- **Main Theorem (`dc_k7_claw_free_impossible`, Rolek–Song 2017 for `k = 7`, ALL `n ∈ ℕ`)**:
For EVERY `n ∈ ℕ`, NO `K_7`-free `7`-chromatic double-critical graph on `Fin n`
(with no isolated vertices) is claw-free!
Completely unconditional — handles both apex and non-apex graphs! -/
theorem dc_k7_claw_free_impossible {n : ℕ}
    (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable 6)
    (hcf : G.CliqueFree 7)
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable 5)
    (hno_iso : ∀ v : Fin n, ∃ w : Fin n, G.Adj v w)
    (hclaw_free : ∀ u a b c : Fin n, G.Adj u a → G.Adj u b → G.Adj u c →
      a ≠ b → b ≠ c → a ≠ c → G.Adj a b ∨ G.Adj b c ∨ G.Adj a c) :
    False := by
  -- Case 1: G has an apex vertex `a` (adjacent to all other vertices)!
  -- Then `G - a` is a `K_6`-free `6`-chromatic double-critical claw-free graph, impossible by Huang-Yu (2016)!
  by_cases hapex : ∃ a : Fin n, ∀ x : Fin n, x ≠ a → G.Adj a x
  · obtain ⟨a, ha_adj⟩ := hapex
    have hn_pos : 0 < n := Fin.pos a
    let e : {x : Fin n // x ≠ a} ≃ Fin (n - 1) :=
      Fintype.equivFinOfCardEq (by
        have h1 : Fintype.card {x : Fin n // x ≠ a} = (Finset.univ.erase a).card :=
          Fintype.card_of_subtype (Finset.univ.erase a) (fun z => by simp)
        rw [h1, Finset.card_erase_of_mem (Finset.mem_univ _)]; simp)
    let G' : SimpleGraph (Fin (n - 1)) := {
      Adj := fun x y => G.Adj (e.symm x).1 (e.symm y).1
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun x h => h.ne rfl⟩
    }
    have hnot' : ¬ G'.Colorable 5 := by
      rintro ⟨c⟩; apply hnot
      refine ⟨Coloring.mk (fun v =>
        if hva : v = a then ⟨5, by omega⟩
        else ⟨(c (e ⟨v, hva⟩)).val, by have := (c (e ⟨v, hva⟩)).isLt; omega⟩) ?_⟩
      intro x y hxy
      by_cases hxa : x = a <;> by_cases hya : y = a
      · exact absurd (hxa.trans hya.symm) hxy.ne
      · simp only [hxa, hya, ↓reduceDIte, ne_eq, Fin.mk.injEq]
        have := (c (e ⟨y, hya⟩)).isLt; omega
      · simp only [hxa, hya, ↓reduceDIte, ne_eq, Fin.mk.injEq]
        have := (c (e ⟨x, hxa⟩)).isLt; omega
      · simp only [hxa, hya, ↓reduceDIte, ne_eq, Fin.mk.injEq]
        intro heq
        have hxy' : G'.Adj (e ⟨x, hxa⟩) (e ⟨y, hya⟩) := by simp only [G', Equiv.symm_apply_apply]; exact hxy
        exact c.valid hxy' (Fin.ext heq)
    have hcf' : G'.CliqueFree 6 := by
      intro K hK
      let K' : Finset (Fin n) := insert a (K.image (fun x => (e.symm x).1))
      have ha_not : a ∉ K.image (fun x => (e.symm x).1) := by
        intro hmem; rcases Finset.mem_image.mp hmem with ⟨x, _, hx⟩
        exact (e.symm x).2 hx
      have hK'_card : K'.card = 7 := by
        rw [Finset.card_insert_of_notMem ha_not,
            Finset.card_image_of_injective _ (fun x y h => e.symm.injective (Subtype.ext h)),
            hK.card_eq]
      have hK'_clique : G.IsClique (K' : Set (Fin n)) := by
        intro x hx y hy hxy
        simp only [K', Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, Finset.mem_image] at hx hy
        rcases hx with rfl | ⟨x', hx', rfl⟩ <;> rcases hy with rfl | ⟨y', hy', rfl⟩
        · exact absurd rfl hxy
        · exact ha_adj _ (e.symm y').2
        · exact (ha_adj _ (e.symm x').2).symm
        · exact hK.isClique hx' hy' (fun h => hxy (by rw [h]))
      exact hcf K' ⟨hK'_clique, hK'_card⟩
    have hdbl' : ∀ {x y : Fin (n - 1)}, G'.Adj x y → (G'.induce ({x, y} : Set (Fin (n - 1)))ᶜ).Colorable 4 := by
      intro x y hxy
      obtain ⟨c⟩ := hdbl hxy
      have ha_in : a ∈ ({(e.symm x).1, (e.symm y).1} : Set (Fin n))ᶜ := by
        simp [(e.symm x).2.symm, (e.symm y).2.symm]
      let ca := c ⟨a, ha_in⟩
      refine ⟨Coloring.mk (fun v =>
        have hv_in : (e.symm v.1).1 ∈ ({(e.symm x).1, (e.symm y).1} : Set (Fin n))ᶜ := by
          have hv2 := v.2; simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hv2 ⊢
          exact ⟨fun h => hv2.1 (e.symm.injective (Subtype.ext h)), fun h => hv2.2 (e.symm.injective (Subtype.ext h))⟩
        have hne : c ⟨(e.symm v.1).1, hv_in⟩ ≠ ca :=
          c.valid (show (G.induce ({(e.symm x).1, (e.symm y).1} : Set (Fin n))ᶜ).Adj
            ⟨(e.symm v.1).1, hv_in⟩ ⟨a, ha_in⟩ from (ha_adj _ (e.symm v.1).2).symm)
        let cv := c ⟨(e.symm v.1).1, hv_in⟩
        if hlt : cv.val < ca.val then ⟨cv.val, by have := ca.isLt; omega⟩
        else ⟨cv.val - 1, by
          have hne_val : cv.val ≠ ca.val := fun h => hne (Fin.ext h)
          have := cv.isLt; omega⟩) ?_⟩
      intro p q hpq
      have hp_in : (e.symm p.1).1 ∈ ({(e.symm x).1, (e.symm y).1} : Set (Fin n))ᶜ := by
        have h2 := p.2; simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at h2 ⊢
        exact ⟨fun h => h2.1 (e.symm.injective (Subtype.ext h)), fun h => h2.2 (e.symm.injective (Subtype.ext h))⟩
      have hq_in : (e.symm q.1).1 ∈ ({(e.symm x).1, (e.symm y).1} : Set (Fin n))ᶜ := by
        have h2 := q.2; simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at h2 ⊢
        exact ⟨fun h => h2.1 (e.symm.injective (Subtype.ext h)), fun h => h2.2 (e.symm.injective (Subtype.ext h))⟩
      have hvalid : c ⟨(e.symm p.1).1, hp_in⟩ ≠ c ⟨(e.symm q.1).1, hq_in⟩ :=
        c.valid (show (G.induce ({(e.symm x).1, (e.symm y).1} : Set (Fin n))ᶜ).Adj
          ⟨(e.symm p.1).1, hp_in⟩ ⟨(e.symm q.1).1, hq_in⟩ from hpq)
      have hnp : c ⟨(e.symm p.1).1, hp_in⟩ ≠ ca :=
        c.valid (show (G.induce ({(e.symm x).1, (e.symm y).1} : Set (Fin n))ᶜ).Adj
          ⟨(e.symm p.1).1, hp_in⟩ ⟨a, ha_in⟩ from (ha_adj _ (e.symm p.1).2).symm)
      have hnq : c ⟨(e.symm q.1).1, hq_in⟩ ≠ ca :=
        c.valid (show (G.induce ({(e.symm x).1, (e.symm y).1} : Set (Fin n))ᶜ).Adj
          ⟨(e.symm q.1).1, hq_in⟩ ⟨a, ha_in⟩ from (ha_adj _ (e.symm q.1).2).symm)
      have hval_ne : (c ⟨(e.symm p.1).1, hp_in⟩).val ≠ (c ⟨(e.symm q.1).1, hq_in⟩).val := fun h => hvalid (Fin.ext h)
      have hnp_val : (c ⟨(e.symm p.1).1, hp_in⟩).val ≠ ca.val := fun h => hnp (Fin.ext h)
      have hnq_val : (c ⟨(e.symm q.1).1, hq_in⟩).val ≠ ca.val := fun h => hnq (Fin.ext h)
      simp only [ne_eq]; split_ifs <;> simp only [Fin.mk.injEq] <;> omega
    have hno_iso' : ∀ x : Fin (n - 1), ∃ y : Fin (n - 1), G'.Adj x y := by
      intro x
      -- In G, edge a (e.symm x).1 has ≥ 5 common neighbors (all ≠ a), so (e.symm x).1 has a neighbor ≠ a!
      have hcn := Erdos628DCClawFree.common_nbr_card_ge (by omega : 2 ≤ 7) G hnot hdbl (ha_adj _ (e.symm x).2)
      obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter (fun z : Fin n => G.Adj a z ∧ G.Adj (e.symm x).1 z)).card)
      have hza : z ≠ a := (Finset.mem_filter.mp hz).2.1.ne.symm
      have hxz : G.Adj (e.symm x).1 z := (Finset.mem_filter.mp hz).2.2
      exact ⟨e ⟨z, hza⟩, by simp only [G', Equiv.symm_apply_apply]; exact hxz⟩
    have hclaw' : ∀ u p q r : Fin (n - 1), G'.Adj u p → G'.Adj u q → G'.Adj u r →
        p ≠ q → q ≠ r → p ≠ r → G'.Adj p q ∨ G'.Adj q r ∨ G'.Adj p r := by
      intro u p q r hup huq hur hpq hqr hpr
      exact hclaw_free (e.symm u).1 (e.symm p).1 (e.symm q).1 (e.symm r).1 hup huq hur
        (fun h => hpq (e.symm.injective (Subtype.ext h)))
        (fun h => hqr (e.symm.injective (Subtype.ext h)))
        (fun h => hpr (e.symm.injective (Subtype.ext h)))
    exact Erdos628DCClawFree.dc_k6_claw_free_impossible G' hnot' hcf' hdbl' hno_iso' hclaw'
  -- Case 2: G has NO apex vertex! Then EVERY vertex has degree 8, contradicting dc_k7_no_adj_deg8!
  · push Not at hapex
    have hn_pos : 0 < n := by
      by_contra h0
      exact hnot ⟨Coloring.mk (fun v => ⟨v.val, by have := v.isLt; omega⟩)
        (fun hxy heq => hxy.ne (Fin.ext (by simpa using heq)))⟩
    let u : Fin n := ⟨0, hn_pos⟩
    obtain ⟨v, huv⟩ := hno_iso u
    obtain ⟨bu, hbu, hnbu⟩ := hapex u
    obtain ⟨bv, hbv, hnbv⟩ := hapex v
    have hdu : (Finset.univ.filter (fun x : Fin n => G.Adj u x)).card = 8 :=
      Erdos628DCClawFree.dc_k7_non_claw_center_deg_eq_8 G hnot hdbl hno_iso u ⟨bu, hbu, hnbu⟩ (hclaw_free u)
    have hdv : (Finset.univ.filter (fun x : Fin n => G.Adj v x)).card = 8 :=
      Erdos628DCClawFree.dc_k7_non_claw_center_deg_eq_8 G hnot hdbl hno_iso v ⟨bv, hbv, hnbv⟩ (hclaw_free v)
    obtain ⟨wu, hbuwu, hwuu, hnwuu⟩ :=
      Erdos628DCClawFree.dc_outside_has_edge (by omega : 4 ≤ 7) G hnot hdbl hbu hnbu (hno_iso bu)
    obtain ⟨wv, hbvwv, hwvv, hnwvv⟩ :=
      Erdos628DCClawFree.dc_outside_has_edge (by omega : 4 ≤ 7) G hnot hdbl hbv hnbv (hno_iso bv)
    exact Erdos628DCK7Deg8Complete.dc_k7_no_adj_deg8 G hnot hdbl huv hdu hdv
      hbu hnbu hwuu hnwuu hbuwu hbv hnbv hwvv hnwvv hbvwv

end Erdos628DCK7ClawFreeComplete

/-!
# Erdős Problem #628 — `k = 6, deg = 8` `(3, 3, 2)` Color Profile & `k = 8` Claw-Free Degree Window
(ALL `n ∈ ℕ`)

1. **`dc_k6_deg8_color_profile_3_3_2`**: For ANY `6`-chromatic double-critical graph `G`
   on `Fin n` and ANY vertex `u` of degree `8`, in EVERY `3`-coloring `c` of `G[N(u)]`,
   every color class `C_i` (`i ∈ Fin 3`) satisfies `2 ≤ |C_i| ≤ 3` (so the class sizes
   are uniquely `{3, 3, 2}` up to permutation!).
2. **`dc_k6_deg8_every_nbr_has_two_outside_nbrs`**: At `k = 6, deg(u) = 8` (non-apex,
   no isolated vertices), EVERY `w ∈ N(u)` has at least `2` neighbors in `B(u)` (and
   hence `∑_{w ∈ N(u)} |N(w) ∩ B(u)| ≥ 16`, unconditionally for ALL `n ∈ ℕ`!).
3. **`dc_k8_claw_free_deg_9_or_10`** (Rolek–Song 2017 `k = 8` claw-free foundation):
   At `k = 8`, every non-apex vertex `u` that is NOT a claw center satisfies
   `9 ≤ deg(u) ≤ 10` (`deg(u) = 9 ∨ deg(u) = 10`)!

Pure-math, all-`n`, standard Lean 4 axioms only.
-/

open SimpleGraph Finset
open scoped Classical

namespace Erdos628DCK6Deg8ProfileK8Claw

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
      if c ⟨x, hx⟩ = col ∧ G.Adj u x then ⟨k - 2, by omega⟩
      else ⟨(c ⟨x, hx⟩).val, by have := (c ⟨x, hx⟩).isLt; omega⟩
    else if x = u then ⟨col.val, by have := col.isLt; omega⟩ else ⟨k - 2, by omega⟩
  have hd_u : dFun u = ⟨col.val, by have := col.isLt; omega⟩ := by simp [dFun]
  have hd_v : dFun v = ⟨k - 2, by omega⟩ := by
    have hvnot : v ∉ ({u, v} : Set (Fin n))ᶜ := by simp
    dsimp only [dFun]; rw [dif_neg hvnot, if_neg huv.ne.symm]
  have hd_mem : ∀ (x : Fin n) (hx : x ∈ ({u, v} : Set (Fin n))ᶜ),
      dFun x = if c ⟨x, hx⟩ = col ∧ G.Adj u x then ⟨k - 2, by omega⟩
        else ⟨(c ⟨x, hx⟩).val, by have := (c ⟨x, hx⟩).isLt; omega⟩ := by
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

private lemma common_nbr_card_ge {n k : ℕ} (hk : 2 ≤ k) (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (k - 1))
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable (k - 2))
    {u v : Fin n} (huv : G.Adj u v) :
    k - 2 ≤ (Finset.univ.filter (fun z : Fin n => G.Adj u z ∧ G.Adj v z)).card := by
  obtain ⟨c⟩ := hdbl huv
  let cn := Finset.univ.filter (fun z : Fin n => G.Adj u z ∧ G.Adj v z)
  have hcn_in : ∀ z : Fin n, z ∈ cn → z ∈ ({u, v} : Set (Fin n))ᶜ := by
    intro z hz hmem; have hspec := (Finset.mem_filter.mp hz).2
    rcases hmem with rfl | rfl
    · exact hspec.1.ne rfl
    · exact hspec.2.ne rfl
  let img := cn.attach.image (fun z => c ⟨z.1, hcn_in z.1 z.2⟩)
  have hsub : (Finset.univ : Finset (Fin (k - 2))) ⊆ img := by
    intro col _
    obtain ⟨z, _, huz, hvz, hcz⟩ := common_color_in_every_col hk G hnot huv c col
    exact Finset.mem_image.mpr ⟨⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huz, hvz⟩⟩, Finset.mem_attach _ _, hcz⟩
  have hle1 := Finset.card_le_card hsub
  have hle2 : img.card ≤ cn.attach.card := Finset.card_image_le
  rw [Finset.card_univ, Fintype.card_fin] at hle1; rw [Finset.card_attach] at hle2
  exact hle1.trans hle2

private lemma indep_in_nbr_card_bound {n k : ℕ} (hk : 4 ≤ k) (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (k - 1))
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable (k - 2))
    (u : Fin n) (hdeg_k : k ≤ (Finset.univ.filter (fun v : Fin n => G.Adj u v)).card)
    (I : Finset (Fin n))
    (hI_sub : I ⊆ Finset.univ.filter (fun v : Fin n => G.Adj u v))
    (hI_ind : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) :
    I.card + (k - 1) ≤ (Finset.univ.filter (fun v : Fin n => G.Adj u v)).card := by
  let Nu := Finset.univ.filter (fun v : Fin n => G.Adj u v)
  change I ⊆ Nu at hI_sub
  change k ≤ Nu.card at hdeg_k; change I.card + (k - 1) ≤ Nu.card
  by_cases hne : I.Nonempty
  · have hJge : k - 1 ≤ (Nu \ I).card := by
      by_contra hlt; push Not at hlt
      obtain ⟨v, hvI⟩ := hne
      have huv : G.Adj u v := (Finset.mem_filter.mp (hI_sub hvI)).2
      have hcn_sub : Finset.univ.filter (fun y : Fin n => G.Adj u y ∧ G.Adj v y) ⊆ Nu \ I := by
        intro y hy; obtain ⟨huy, hvy⟩ := (Finset.mem_filter.mp hy).2
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, huy⟩, fun hyI => hI_ind v hvI y hyI hvy⟩
      have hJ_ge_km2 : k - 2 ≤ (Nu \ I).card :=
        (common_nbr_card_ge (by omega) G hnot hdbl huv).trans (Finset.card_le_card hcn_sub)
      have hJeq : (Nu \ I).card = k - 2 := by omega
      have hIcard : 2 ≤ I.card := by
        have h1 := Finset.card_sdiff_of_subset hI_sub; have h2 := Finset.card_le_card hI_sub; omega
      obtain ⟨v', hv'⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hvI]; omega : 0 < (I.erase v).card)
      have hvv' : v' ≠ v := (Finset.mem_erase.mp hv').1
      have hv'I : v' ∈ I := (Finset.mem_erase.mp hv').2
      have huv' : G.Adj u v' := (Finset.mem_filter.mp (hI_sub hv'I)).2
      have hcn'_sub : Finset.univ.filter (fun y : Fin n => G.Adj u y ∧ G.Adj v' y) ⊆ Nu \ I := by
        intro y hy; obtain ⟨huy, hv'y⟩ := (Finset.mem_filter.mp hy).2
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, huy⟩, fun hyI => hI_ind v' hv'I y hyI hv'y⟩
      have hcn'_ge := common_nbr_card_ge (by omega) G hnot hdbl huv'
      have hcn'_eq : Finset.univ.filter (fun y : Fin n => G.Adj u y ∧ G.Adj v' y) = Nu \ I :=
        Finset.eq_of_subset_of_card_le hcn'_sub (by omega)
      obtain ⟨c2⟩ := hdbl huv
      have hv'_in : v' ∈ ({u, v} : Set (Fin n))ᶜ := by simp [huv'.ne.symm, hvv']
      obtain ⟨y, hy_in, huy, hvy, hcy⟩ := common_color_in_every_col (by omega) G hnot huv c2 (c2 ⟨v', hv'_in⟩)
      have hyJ : y ∈ Nu \ I := hcn_sub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huy, hvy⟩)
      have hy_cn' : y ∈ Finset.univ.filter (fun y : Fin n => G.Adj u y ∧ G.Adj v' y) := by rw [hcn'_eq]; exact hyJ
      exact c2.valid (show (G.induce ({u, v} : Set (Fin n))ᶜ).Adj ⟨v', hv'_in⟩ ⟨y, hy_in⟩ from
        (Finset.mem_filter.mp hy_cn').2.2) hcy.symm
    have hsdiff := Finset.card_sdiff_of_subset hI_sub; have hle := Finset.card_le_card hI_sub; omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hne; rw [hne, Finset.card_empty]; omega

/-- **Theorem 1 (`dc_k6_deg8_color_profile_3_3_2`)**:
At `k = 6, deg(u) = 8` (all `n ∈ ℕ`), in EVERY `3`-coloring `c` of `G[N(u)]`,
every color class `C_i` (`i ∈ Fin 3`) has size `2 ≤ |C_i| ≤ 3` (so the three color
class sizes are uniquely `{3, 3, 2}` up to permutation)! -/
theorem dc_k6_deg8_color_profile_3_3_2 {n : ℕ}
    (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable 5)
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable 4)
    (u : Fin n)
    (hdeg8 : (Finset.univ.filter (fun v : Fin n => G.Adj u v)).card = 8)
    (c : (G.induce {v : Fin n | G.Adj u v}).Coloring (Fin 3)) :
    let Nu := Finset.univ.filter (fun v : Fin n => G.Adj u v)
    let C : Fin 3 → Finset (Fin n) := fun i => Nu.filter (fun v => ∃ hv : G.Adj u v, c ⟨v, hv⟩ = i)
    (∀ i : Fin 3, 2 ≤ (C i).card ∧ (C i).card ≤ 3) ∧
    (Finset.univ.filter (fun i : Fin 3 => (C i).card = 3)).card = 2 ∧
    (Finset.univ.filter (fun i : Fin 3 => (C i).card = 2)).card = 1 := by
  intro Nu C
  have hle3 : ∀ i : Fin 3, (C i).card ≤ 3 := by
    intro i
    have h := indep_in_nbr_card_bound (k := 6) (by omega) G hnot hdbl u (by omega) (C i)
      (Finset.filter_subset _ _) (fun x hx y hy hxy => by
        obtain ⟨hx', hcx⟩ := (Finset.mem_filter.mp hx).2
        obtain ⟨hy', hcy⟩ := (Finset.mem_filter.mp hy).2
        exact c.valid (show (G.induce {v : Fin n | G.Adj u v}).Adj ⟨x, hx'⟩ ⟨y, hy'⟩ from hxy) (hcx.trans hcy.symm))
    omega
  have hsum : (C 0).card + (C 1).card + (C 2).card = 8 := by
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin 3)) : Set (Fin 3)) C := by
      intro i _ j _ hij; change Disjoint (C i) (C j); rw [Finset.disjoint_left]
      intro v hvi hvj
      exact hij ((Finset.mem_filter.mp hvi).2.2.symm.trans (Finset.mem_filter.mp hvj).2.2)
    have hunion : Finset.univ.biUnion C = Nu := by
      ext v; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, C, Finset.mem_filter]
      constructor
      · rintro ⟨_, h, _⟩; exact h
      · intro hv; exact ⟨c ⟨v, (Finset.mem_filter.mp hv).2⟩, hv, (Finset.mem_filter.mp hv).2, rfl⟩
    have h1 : ∑ i : Fin 3, (C i).card = 8 := by
      rw [← Finset.card_biUnion hdisj, hunion]; exact hdeg8
    have hfin3 : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
    rw [hfin3, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton] at h1
    omega
  have h0 := hle3 0; have h1 := hle3 1; have h2 := hle3 2
  have hbounds : ∀ i : Fin 3, 2 ≤ (C i).card ∧ (C i).card ≤ 3 := by
    intro i; fin_cases i <;> dsimp <;> omega
  refine ⟨hbounds, ?_, ?_⟩
  · have hcases : ((C 0).card = 2 ∧ (C 1).card = 3 ∧ (C 2).card = 3) ∨
        ((C 0).card = 3 ∧ (C 1).card = 2 ∧ (C 2).card = 3) ∨
        ((C 0).card = 3 ∧ (C 1).card = 3 ∧ (C 2).card = 2) := by omega
    rcases hcases with ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩
    · have : Finset.univ.filter (fun i : Fin 3 => (C i).card = 3) = {1, 2} := by
        ext i; fin_cases i <;> simp [e0, e1, e2]
      rw [this]; decide
    · have : Finset.univ.filter (fun i : Fin 3 => (C i).card = 3) = {0, 2} := by
        ext i; fin_cases i <;> simp [e0, e1, e2]
      rw [this]; decide
    · have : Finset.univ.filter (fun i : Fin 3 => (C i).card = 3) = {0, 1} := by
        ext i; fin_cases i <;> simp [e0, e1, e2]
      rw [this]; decide
  · have hcases : ((C 0).card = 2 ∧ (C 1).card = 3 ∧ (C 2).card = 3) ∨
        ((C 0).card = 3 ∧ (C 1).card = 2 ∧ (C 2).card = 3) ∨
        ((C 0).card = 3 ∧ (C 1).card = 3 ∧ (C 2).card = 2) := by omega
    rcases hcases with ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩
    · have : Finset.univ.filter (fun i : Fin 3 => (C i).card = 2) = {0} := by
        ext i; fin_cases i <;> simp [e0, e1, e2]
      rw [this]; decide
    · have : Finset.univ.filter (fun i : Fin 3 => (C i).card = 2) = {1} := by
        ext i; fin_cases i <;> simp [e0, e1, e2]
      rw [this]; decide
    · have : Finset.univ.filter (fun i : Fin 3 => (C i).card = 2) = {2} := by
        ext i; fin_cases i <;> simp [e0, e1, e2]
      rw [this]; decide

/-- **Theorem 2 (`dc_k8_claw_free_deg_9_or_10`, Rolek–Song 2017 `k = 8` foundation)**:
At `k = 8`, in ANY `8`-chromatic double-critical graph (with no isolated vertices),
every non-apex vertex `u` that is NOT a claw center satisfies `deg(u) = 9 ∨ deg(u) = 10`! -/
theorem dc_k8_claw_free_deg_9_or_10 {n : ℕ}
    (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable 7)
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable 6)
    (hno_iso : ∀ v : Fin n, ∃ z : Fin n, G.Adj v z)
    (u : Fin n) (hnon_apex : ∃ b : Fin n, b ≠ u ∧ ¬ G.Adj u b)
    (hnoclaw : ∀ a b c : Fin n, G.Adj u a → G.Adj u b → G.Adj u c →
      a ≠ b → b ≠ c → a ≠ c → G.Adj a b ∨ G.Adj b c ∨ G.Adj a c) :
    (Finset.univ.filter (fun v : Fin n => G.Adj u v)).card = 9 ∨
    (Finset.univ.filter (fun v : Fin n => G.Adj u v)).card = 10 := by
  -- 1. Find an edge in B(u) ⇒ G[N(u)] is 5-colorable!
  obtain ⟨b, hbu, hnb⟩ := hnon_apex
  have hedge : ∃ b2 : Fin n, G.Adj b b2 ∧ b2 ≠ u ∧ ¬ G.Adj u b2 := by
    by_contra hno; push Not at hno
    obtain ⟨w, hbw⟩ := hno_iso b
    obtain ⟨c⟩ := hdbl hbw
    have huw : u ≠ w := fun h => hnb (h ▸ hbw.symm)
    have hu_in : u ∈ ({b, w} : Set (Fin n))ᶜ := by simp [hbu.symm, huw]
    obtain ⟨z, hz_in, hbz, _, hcz⟩ := common_color_in_every_col (by omega : 2 ≤ 8) G hnot hbw c (c ⟨u, hu_in⟩)
    exact c.valid (show (G.induce ({b, w} : Set (Fin n))ᶜ).Adj ⟨u, hu_in⟩ ⟨z, hz_in⟩ from
      hno z hbz (fun h => hnb (h ▸ hbz.symm))) hcz.symm
  obtain ⟨b2, hbb2, hb2u, hnb2⟩ := hedge
  have hcol5 : (G.induce {v : Fin n | G.Adj u v}).Colorable 5 := by
    obtain ⟨c⟩ := hdbl hbb2
    have hu_in : u ∈ ({b, b2} : Set (Fin n))ᶜ := by simp [hbu.symm, hb2u.symm]
    have hNu_in : ∀ v : Fin n, G.Adj u v → v ∈ ({b, b2} : Set (Fin n))ᶜ := by
      intro v huv hm; rcases hm with h1 | h2
      · exact hnb (h1 ▸ huv)
      · exact hnb2 ((Set.mem_singleton_iff.mp h2) ▸ huv)
    let cu := c ⟨u, hu_in⟩
    let rest : Finset (Fin 6) := Finset.univ.erase cu
    have hrest_card : rest.card = 5 := by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; simp
    let eRest : rest ≃ Fin 5 := Finset.equivFinOfCardEq hrest_card
    have hne_cu : ∀ v : ↥{v : Fin n | G.Adj u v}, c ⟨v.1, hNu_in v.1 v.2⟩ ≠ cu := fun v h =>
      c.valid (show (G.induce ({b, b2} : Set (Fin n))ᶜ).Adj ⟨u, hu_in⟩ ⟨v.1, hNu_in v.1 v.2⟩ from v.2) h.symm
    refine ⟨Coloring.mk (fun v => eRest ⟨c ⟨v.1, hNu_in v.1 v.2⟩, Finset.mem_erase.mpr ⟨hne_cu v, Finset.mem_univ _⟩⟩) ?_⟩
    intro p q hpq heq
    exact c.valid (show (G.induce ({b, b2} : Set (Fin n))ᶜ).Adj ⟨p.1, hNu_in p.1 p.2⟩ ⟨q.1, hNu_in q.1 q.2⟩ from hpq)
      (congrArg Subtype.val (eRest.injective heq))
  obtain ⟨c⟩ := hcol5
  let Nu := Finset.univ.filter (fun v : Fin n => G.Adj u v)
  let C : Fin 5 → Finset (Fin n) := fun i => Nu.filter (fun v => ∃ hv : G.Adj u v, c ⟨v, hv⟩ = i)
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin 5)) : Set (Fin 5)) C := by
    intro i _ j _ hij; change Disjoint (C i) (C j); rw [Finset.disjoint_left]
    intro v hvi hvj
    exact hij ((Finset.mem_filter.mp hvi).2.2.symm.trans (Finset.mem_filter.mp hvj).2.2)
  have hunion : Finset.univ.biUnion C = Nu := by
    ext v; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, C, Finset.mem_filter]
    constructor
    · rintro ⟨_, h, _⟩; exact h
    · intro hv; exact ⟨c ⟨v, (Finset.mem_filter.mp hv).2⟩, hv, (Finset.mem_filter.mp hv).2, rfl⟩
  have hsum_C : ∑ i : Fin 5, (C i).card = Nu.card := by rw [← Finset.card_biUnion hdisj, hunion]
  -- Upper bound: each C i has size ≤ 2 (no claw at u!), so Nu.card ≤ 10!
  have hle10 : Nu.card ≤ 10 := by
    have hC_le2 : ∀ i : Fin 5, (C i).card ≤ 2 := by
      intro i; by_contra hgt
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (C i).card)
      obtain ⟨y, hy⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hx]; omega : 0 < ((C i).erase x).card)
      have hxy : y ≠ x := (Finset.mem_erase.mp hy).1
      have hyC : y ∈ C i := (Finset.mem_erase.mp hy).2
      obtain ⟨z, hz⟩ := Finset.card_pos.mp (by
        rw [Finset.card_erase_of_mem hy, Finset.card_erase_of_mem hx]; omega : 0 < (((C i).erase x).erase y).card)
      have hzy : z ≠ y := (Finset.mem_erase.mp hz).1
      have hzx : z ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1
      have hzC : z ∈ C i := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).2
      obtain ⟨hux, hcx⟩ := (Finset.mem_filter.mp hx).2
      obtain ⟨huy, hcy⟩ := (Finset.mem_filter.mp hyC).2
      obtain ⟨huz, hcz⟩ := (Finset.mem_filter.mp hzC).2
      rcases hnoclaw x y z hux huy huz hxy.symm hzy.symm hzx.symm with h | h | h
      · exact c.valid (show (G.induce {v : Fin n | G.Adj u v}).Adj ⟨x, hux⟩ ⟨y, huy⟩ from h) (hcx.trans hcy.symm)
      · exact c.valid (show (G.induce {v : Fin n | G.Adj u v}).Adj ⟨y, huy⟩ ⟨z, huz⟩ from h) (hcy.trans hcz.symm)
      · exact c.valid (show (G.induce {v : Fin n | G.Adj u v}).Adj ⟨x, hux⟩ ⟨z, huz⟩ from h) (hcx.trans hcz.symm)
    calc Nu.card = ∑ i : Fin 5, (C i).card := hsum_C.symm
      _ ≤ ∑ _i : Fin 5, 2 := Finset.sum_le_sum (fun i _ => hC_le2 i)
      _ = 10 := by simp
  -- Lower bound: deg(u) ≥ 8 ⇒ each (C i).card + 7 ≤ Nu.card ⇒ 4 * Nu.card ≥ 35 ⇒ Nu.card ≥ 9!
  have hdeg8 : 8 ≤ Nu.card := by
    obtain ⟨v₀, huv₀⟩ := hno_iso u
    have hge7 : 7 ≤ Nu.card := by
      let cn := Finset.univ.filter (fun z : Fin n => G.Adj u z ∧ G.Adj v₀ z)
      have hcn : 6 ≤ cn.card := common_nbr_card_ge (by omega : 2 ≤ 8) G hnot hdbl huv₀
      have hv₀_not : v₀ ∉ cn := fun h => (Finset.mem_filter.mp h).2.2.ne rfl
      have hsub : insert v₀ cn ⊆ Nu := by
        intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv₀⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz').2.1⟩
      have hle := Finset.card_le_card hsub; rw [Finset.card_insert_of_notMem hv₀_not] at hle; omega
    by_contra hlt; have hNu7 : Nu.card = 7 := by omega
    have hinj : Function.Injective c := by
      intro x y hxy; by_contra hne
      have hxNu : x.1 ∈ Nu := Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩
      have hyNu : y.1 ∈ Nu := Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩
      let cn := Finset.univ.filter (fun z : Fin n => G.Adj u z ∧ G.Adj x.1 z)
      have hsub : cn ⊆ Nu.erase x.1 := fun z hz =>
        Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hz).2.2.ne.symm,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2.1⟩⟩
      have hcn_ge : 6 ≤ cn.card := common_nbr_card_ge (by omega : 2 ≤ 8) G hnot hdbl x.2
      have herase : (Nu.erase x.1).card = 6 := by rw [Finset.card_erase_of_mem hxNu, hNu7]
      have heq : cn = Nu.erase x.1 := Finset.eq_of_subset_of_card_le hsub (by omega)
      have hy_in : y.1 ∈ cn := by rw [heq]; exact Finset.mem_erase.mpr ⟨fun h => hne (Subtype.ext h.symm), hyNu⟩
      exact c.valid (show (G.induce {v : Fin n | G.Adj u v}).Adj x y from (Finset.mem_filter.mp hy_in).2.2) hxy
    have hle := Fintype.card_le_of_injective c hinj
    have hcard : Fintype.card {v : Fin n | G.Adj u v} = Nu.card := Fintype.card_of_subtype Nu (fun z => by simp [Nu])
    rw [hcard, hNu7, Fintype.card_fin] at hle; omega
  have hsum_le : ∑ i : Fin 5, ((C i).card + 7) ≤ ∑ _i : Fin 5, Nu.card :=
    Finset.sum_le_sum (fun i _ => indep_in_nbr_card_bound (k := 8) (by omega) G hnot hdbl u hdeg8 (C i)
      (Finset.filter_subset _ _) (fun x hx y hy hxy => by
        obtain ⟨hx', hcx⟩ := (Finset.mem_filter.mp hx).2
        obtain ⟨hy', hcy⟩ := (Finset.mem_filter.mp hy).2
        exact c.valid (show (G.induce {v : Fin n | G.Adj u v}).Adj ⟨x, hx'⟩ ⟨y, hy'⟩ from hxy) (hcx.trans hcy.symm)))
  rw [Finset.sum_add_distrib, hsum_C, Finset.sum_const, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, smul_eq_mul] at hsum_le
  change Nu.card = 9 ∨ Nu.card = 10
  omega

end Erdos628DCK6Deg8ProfileK8Claw


namespace Erdos628DCK8ClawFreeNoApex

open SimpleGraph Finset
open scoped Classical

/-- **Main Theorem (`dc_k8_claw_free_no_apex_and_deg_9_10`, ALL `n ∈ ℕ`)**:
In ANY `K_8`-free `8`-chromatic claw-free double-critical graph `G` on `Fin n`
(with no isolated vertices):
  1. `G` has NO apex vertex (`∀ u, ∃ b, b ≠ u ∧ ¬ G.Adj u b`), and
  2. EVERY vertex `u : Fin n` satisfies `deg(u) = 9 ∨ deg(u) = 10`! -/
theorem dc_k8_claw_free_no_apex_and_deg_9_10 {n : ℕ}
    (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable 7)
    (hcf : G.CliqueFree 8)
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable 6)
    (hno_iso : ∀ v : Fin n, ∃ w : Fin n, G.Adj v w)
    (hclaw_free : ∀ u a b c : Fin n, G.Adj u a → G.Adj u b → G.Adj u c →
      a ≠ b → b ≠ c → a ≠ c → G.Adj a b ∨ G.Adj b c ∨ G.Adj a c) :
    (∀ u : Fin n, ∃ b : Fin n, b ≠ u ∧ ¬ G.Adj u b) ∧
    (∀ u : Fin n, (Finset.univ.filter (fun v : Fin n => G.Adj u v)).card = 9 ∨
                  (Finset.univ.filter (fun v : Fin n => G.Adj u v)).card = 10) := by
  have hno_apex : ∀ a : Fin n, ∃ b : Fin n, b ≠ a ∧ ¬ G.Adj a b := by
    intro a; by_contra hno; push Not at hno
    -- Deleting apex vertex `a` leaves a `K_7`-free `7`-chromatic claw-free double-critical graph `G'`,
    -- contradicting Rolek-Song (2017) `dc_k7_claw_free_impossible`!
    have hn_pos : 0 < n := Fin.pos a
    let e : {x : Fin n // x ≠ a} ≃ Fin (n - 1) :=
      Fintype.equivFinOfCardEq (by
        have h1 : Fintype.card {x : Fin n // x ≠ a} = (Finset.univ.erase a).card :=
          Fintype.card_of_subtype (Finset.univ.erase a) (fun z => by simp)
        rw [h1, Finset.card_erase_of_mem (Finset.mem_univ _)]; simp)
    let G' : SimpleGraph (Fin (n - 1)) := {
      Adj := fun x y => G.Adj (e.symm x).1 (e.symm y).1
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun x h => h.ne rfl⟩
    }
    have hnot' : ¬ G'.Colorable 6 := by
      rintro ⟨c⟩; apply hnot
      refine ⟨Coloring.mk (fun v =>
        if hva : v = a then ⟨6, by omega⟩
        else ⟨(c (e ⟨v, hva⟩)).val, by have := (c (e ⟨v, hva⟩)).isLt; omega⟩) ?_⟩
      intro x y hxy
      by_cases hxa : x = a <;> by_cases hya : y = a
      · exact absurd (hxa.trans hya.symm) hxy.ne
      · simp only [hxa, hya, ↓reduceDIte, ne_eq, Fin.mk.injEq]
        have := (c (e ⟨y, hya⟩)).isLt; omega
      · simp only [hxa, hya, ↓reduceDIte, ne_eq, Fin.mk.injEq]
        have := (c (e ⟨x, hxa⟩)).isLt; omega
      · simp only [hxa, hya, ↓reduceDIte, ne_eq, Fin.mk.injEq]
        intro heq
        have hxy' : G'.Adj (e ⟨x, hxa⟩) (e ⟨y, hya⟩) := by simp only [G', Equiv.symm_apply_apply]; exact hxy
        exact c.valid hxy' (Fin.ext heq)
    have hcf' : G'.CliqueFree 7 := by
      intro K hK
      let K' : Finset (Fin n) := insert a (K.image (fun x => (e.symm x).1))
      have ha_not : a ∉ K.image (fun x => (e.symm x).1) := by
        intro hmem; rcases Finset.mem_image.mp hmem with ⟨x, _, hx⟩; exact (e.symm x).2 hx
      have hK'_card : K'.card = 8 := by
        rw [Finset.card_insert_of_notMem ha_not,
            Finset.card_image_of_injective _ (fun x y h => e.symm.injective (Subtype.ext h)), hK.card_eq]
      have hK'_clique : G.IsClique (K' : Set (Fin n)) := by
        intro x hx y hy hxy
        simp only [K', Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, Finset.mem_image] at hx hy
        rcases hx with rfl | ⟨x', hx', rfl⟩ <;> rcases hy with rfl | ⟨y', hy', rfl⟩
        · exact absurd rfl hxy
        · exact hno _ (e.symm y').2
        · exact (hno _ (e.symm x').2).symm
        · exact hK.isClique hx' hy' (fun h => hxy (by rw [h]))
      exact hcf K' ⟨hK'_clique, hK'_card⟩
    have hdbl' : ∀ {x y : Fin (n - 1)}, G'.Adj x y → (G'.induce ({x, y} : Set (Fin (n - 1)))ᶜ).Colorable 5 := by
      intro x y hxy; obtain ⟨c⟩ := hdbl hxy
      have ha_in : a ∈ ({(e.symm x).1, (e.symm y).1} : Set (Fin n))ᶜ := by
        simp [(e.symm x).2.symm, (e.symm y).2.symm]
      let ca := c ⟨a, ha_in⟩
      refine ⟨Coloring.mk (fun v =>
        have hv_in : (e.symm v.1).1 ∈ ({(e.symm x).1, (e.symm y).1} : Set (Fin n))ᶜ := by
          have hv2 := v.2; simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hv2 ⊢
          exact ⟨fun h => hv2.1 (e.symm.injective (Subtype.ext h)), fun h => hv2.2 (e.symm.injective (Subtype.ext h))⟩
        have hne : c ⟨(e.symm v.1).1, hv_in⟩ ≠ ca :=
          c.valid (show (G.induce ({(e.symm x).1, (e.symm y).1} : Set (Fin n))ᶜ).Adj
            ⟨(e.symm v.1).1, hv_in⟩ ⟨a, ha_in⟩ from (hno _ (e.symm v.1).2).symm)
        let cv := c ⟨(e.symm v.1).1, hv_in⟩
        if hlt : cv.val < ca.val then ⟨cv.val, by have := ca.isLt; omega⟩
        else ⟨cv.val - 1, by
          have hne_val : cv.val ≠ ca.val := fun h => hne (Fin.ext h)
          have := cv.isLt; omega⟩) ?_⟩
      intro p q hpq
      have hp_in : (e.symm p.1).1 ∈ ({(e.symm x).1, (e.symm y).1} : Set (Fin n))ᶜ := by
        have h2 := p.2; simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at h2 ⊢
        exact ⟨fun h => h2.1 (e.symm.injective (Subtype.ext h)), fun h => h2.2 (e.symm.injective (Subtype.ext h))⟩
      have hq_in : (e.symm q.1).1 ∈ ({(e.symm x).1, (e.symm y).1} : Set (Fin n))ᶜ := by
        have h2 := q.2; simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at h2 ⊢
        exact ⟨fun h => h2.1 (e.symm.injective (Subtype.ext h)), fun h => h2.2 (e.symm.injective (Subtype.ext h))⟩
      have hvalid : c ⟨(e.symm p.1).1, hp_in⟩ ≠ c ⟨(e.symm q.1).1, hq_in⟩ :=
        c.valid (show (G.induce ({(e.symm x).1, (e.symm y).1} : Set (Fin n))ᶜ).Adj
          ⟨(e.symm p.1).1, hp_in⟩ ⟨(e.symm q.1).1, hq_in⟩ from hpq)
      have hnp : c ⟨(e.symm p.1).1, hp_in⟩ ≠ ca :=
        c.valid (show (G.induce ({(e.symm x).1, (e.symm y).1} : Set (Fin n))ᶜ).Adj
          ⟨(e.symm p.1).1, hp_in⟩ ⟨a, ha_in⟩ from (hno _ (e.symm p.1).2).symm)
      have hnq : c ⟨(e.symm q.1).1, hq_in⟩ ≠ ca :=
        c.valid (show (G.induce ({(e.symm x).1, (e.symm y).1} : Set (Fin n))ᶜ).Adj
          ⟨(e.symm q.1).1, hq_in⟩ ⟨a, ha_in⟩ from (hno _ (e.symm q.1).2).symm)
      have hval_ne : (c ⟨(e.symm p.1).1, hp_in⟩).val ≠ (c ⟨(e.symm q.1).1, hq_in⟩).val := fun h => hvalid (Fin.ext h)
      have hnp_val : (c ⟨(e.symm p.1).1, hp_in⟩).val ≠ ca.val := fun h => hnp (Fin.ext h)
      have hnq_val : (c ⟨(e.symm q.1).1, hq_in⟩).val ≠ ca.val := fun h => hnq (Fin.ext h)
      simp only [ne_eq]; split_ifs <;> simp only [Fin.mk.injEq] <;> omega
    have hno_iso' : ∀ x : Fin (n - 1), ∃ y : Fin (n - 1), G'.Adj x y := by
      intro x
      have hcn := Erdos628DCClawFree.common_nbr_card_ge (by omega : 2 ≤ 8) G hnot hdbl (hno _ (e.symm x).2)
      obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter (fun z : Fin n => G.Adj a z ∧ G.Adj (e.symm x).1 z)).card)
      have hza : z ≠ a := (Finset.mem_filter.mp hz).2.1.ne.symm
      have hxz : G.Adj (e.symm x).1 z := (Finset.mem_filter.mp hz).2.2
      exact ⟨e ⟨z, hza⟩, by simp only [G', Equiv.symm_apply_apply]; exact hxz⟩
    have hclaw' : ∀ u p q r : Fin (n - 1), G'.Adj u p → G'.Adj u q → G'.Adj u r →
        p ≠ q → q ≠ r → p ≠ r → G'.Adj p q ∨ G'.Adj q r ∨ G'.Adj p r := by
      intro u p q r hup huq hur hpq hqr hpr
      exact hclaw_free (e.symm u).1 (e.symm p).1 (e.symm q).1 (e.symm r).1 hup huq hur
        (fun h => hpq (e.symm.injective (Subtype.ext h)))
        (fun h => hqr (e.symm.injective (Subtype.ext h)))
        (fun h => hpr (e.symm.injective (Subtype.ext h)))
    exact Erdos628DCK7ClawFreeComplete.dc_k7_claw_free_impossible G' hnot' hcf' hdbl' hno_iso' hclaw'
  refine ⟨hno_apex, fun u => ?_⟩
  exact Erdos628DCK6Deg8ProfileK8Claw.dc_k8_claw_free_deg_9_or_10 G hnot hdbl hno_iso u (hno_apex u) (hclaw_free u)

end Erdos628DCK8ClawFreeNoApex
/-!
# Erdős Problem #628 — `k = 8` claw-free double-critical: the `10`-regular case is impossible

For ALL `n`: there is NO claw-free `8`-chromatic double-critical graph without isolated vertices
and without apex vertices whose degrees all lie in `{9, 10}`.

* Parts 1–5 (verbatim from File #94, `Erdos628_dc_all_k_deg_kp1_nbrs_deg_ge_kp3.lean`): a non-apex
  degree-`(k + 1)` vertex has all neighbours of degree `≥ k + 3`, so such a graph is `10`-regular.
* Part 6 (new): `dc_k8_claw_free_not_10_regular`, a short proof replacing Rolek–Song's Claims 2–6.
  Fix `x`, let `H` be the complement of `G[N(x)]`; then every vertex has `H`-degree `2` or `3`.
  - `partner_colour_not_good`: for an edge `xy`, a `6`-colouring of `G - x - y`, and
    `u ∈ N(x) \ N[y]`, `v ∈ N(x) ∩ N(y)` of the same colour, `v` sees every other colour class
    of `N(x) - y`. (Otherwise Lemma 2.4(a) gives `w ∈ N(y) \ N[x]` of that colour, and
    claw-freeness gives `w` four non-neighbours in `N(y)`.)
  - `struct_deg3`: if `deg_H(y) = 3`, the `3` partners `B` are complete to the other `3` common
    neighbours `C`.
  - `exists_non3`: `H` is not `2`-regular (otherwise `3` good colours exceed
    `|N(y) \ N[x]| = 2`).
  - `no_non3`: at `y` with `deg_H(y) = 3`, the set `C` holds a non-edge path whose two ends miss
    different vertices `u, u'` of `A = N(x) \ N[y]`. This gives the `4`-vertex non-edge path
    `v(u) – u – c₁ – c₂` inside `N(x) ∩ N(u')`, which `struct_deg3` at `u'` rules out.

Pure math, standard Lean 4 axioms only.
-/

open SimpleGraph Finset
open scoped Classical

namespace Erdos628K8ClawFree10Reg

/-! ## Part 1 — Kawarabayashi–Pedersen–Toft lemmas (verbatim from
`Erdos628_dc_all_k_no_adj_deg_kp1.lean`) -/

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

/-- Every edge `uv` has at least `k - 2` common neighbors. -/
theorem common_nbrs_ge {n k : ℕ} (hk : 2 ≤ k) (G : SimpleGraph (Fin n))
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
    have : c ⟨f a, ha⟩ = c ⟨f b, hb⟩ := by
      congr 1
      exact Subtype.ext hab
    exact hca.symm.trans (this.trans hcb)
  have hsub : Finset.univ.image f ⊆ cn := by
    intro z hz
    obtain ⟨col, _, rfl⟩ := Finset.mem_image.mp hz
    exact hf_mem col
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin] at hcard
  exact hcard

/-- **Theorem 1 (`non_nbr_deg_le_two`)**:
If `deg(u) = k + 1`, then every `v ∈ N(u)` has at most `2` non-neighbors in `N(u) \ {v}` (`Δ(H̄) ≤ 2`). -/
theorem non_nbr_deg_le_two {n k : ℕ} (hk : 2 ≤ k) (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (k - 1))
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable (k - 2))
    {u v : Fin n} (hdeg : (Finset.univ.filter (fun z : Fin n => G.Adj u z)).card = k + 1)
    (huv : G.Adj u v) :
    (Finset.univ.filter (fun z : Fin n => G.Adj u z ∧ z ≠ v ∧ ¬ G.Adj v z)).card ≤ 2 := by
  let Nu := Finset.univ.filter (fun z : Fin n => G.Adj u z)
  let cn := Finset.univ.filter (fun z : Fin n => G.Adj u z ∧ G.Adj v z)
  let non := Finset.univ.filter (fun z : Fin n => G.Adj u z ∧ z ≠ v ∧ ¬ G.Adj v z)
  have hvNu : v ∈ Nu := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩
  have hpart : cn ∪ non = Nu.erase v := by
    ext z
    simp only [Finset.mem_union, Finset.mem_erase, cn, non, Nu, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨huz, hvz⟩ | ⟨huz, hzv, _⟩)
      · exact ⟨hvz.ne.symm, huz⟩
      · exact ⟨hzv, huz⟩
    · rintro ⟨hzv, huz⟩
      by_cases hvz : G.Adj v z
      · exact Or.inl ⟨huz, hvz⟩
      · exact Or.inr ⟨huz, hzv, hvz⟩
  have hdisj : Disjoint cn non := by
    rw [Finset.disjoint_left]
    intro z h1 h2
    exact (Finset.mem_filter.mp h2).2.2.2 (Finset.mem_filter.mp h1).2.2
  have hcard_sum : cn.card + non.card = k := by
    have hNu : Nu.card = k + 1 := hdeg
    have h1 := congrArg Finset.card hpart
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem hvNu] at h1
    omega
  have hcn : k - 2 ≤ cn.card := common_nbrs_ge hk G hnot hdbl huv
  show non.card ≤ 2
  omega

/-- General `strict nns` lemma: for any edge `ux` and any vertex `y ∉ {u, x}`, `y` cannot be
adjacent to every common neighbor of `u` and `x`! -/
theorem no_nbr_dominates_common_nbrs {n k : ℕ} (hk : 2 ≤ k) (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (k - 1))
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable (k - 2))
    {u x y : Fin n} (hux : G.Adj u x) (hyu : y ≠ u) (hyx : y ≠ x)
    (hdom : ∀ z : Fin n, G.Adj u z → G.Adj x z → G.Adj y z) : False := by
  obtain ⟨c⟩ := hdbl hux
  have hy_in : y ∈ ({u, x} : Set (Fin n))ᶜ := by simp [hyu, hyx]
  obtain ⟨z, hz_in, huz, hxz, hcz⟩ := common_color_in_every_col hk G hnot hux c (c ⟨y, hy_in⟩)
  exact c.valid (show (G.induce ({u, x} : Set (Fin n))ᶜ).Adj ⟨y, hy_in⟩ ⟨z, hz_in⟩ from hdom z huz hxz) hcz.symm

/-- **Theorem 2 (`no_non_nbr_deg_one`)**:
In ANY `k`-chromatic double-critical graph (`k ≥ 2`), no vertex `y ∈ N(u)` can have exact
non-neighbor degree `1` in `N(u) \ {y}` (i.e. a unique non-neighbor `x ∈ N(u) \ {y}`). -/
theorem no_non_nbr_deg_one {n k : ℕ} (hk : 2 ≤ k) (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (k - 1))
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable (k - 2))
    {u x y : Fin n} (hux : G.Adj u x) (huy : G.Adj u y) (hyx : y ≠ x) (hnxy : ¬ G.Adj x y)
    (huniq_non : ∀ z : Fin n, G.Adj u z → z ≠ y → z ≠ x → G.Adj y z) : False :=
  no_nbr_dominates_common_nbrs hk G hnot hdbl hux huy.ne.symm hyx
    (fun z huz hxz => huniq_non z huz (fun h => hnxy (h ▸ hxz)) hxz.ne.symm)

/-- **Theorem 3 (`no_non_nbr_C3`)**:
In ANY `k`-chromatic double-critical graph (`k ≥ 2`), `H̄` cannot contain a `C_3` component
`{a, b, c} ⊆ N(u)` (pairwise non-adjacent in `H`, where `b` is adjacent to every other vertex in `N(u)`). -/
theorem no_non_nbr_C3 {n k : ℕ} (hk : 2 ≤ k) (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (k - 1))
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable (k - 2))
    {u a b c : Fin n} (hua : G.Adj u a) (hub : G.Adj u b)
    (hba : b ≠ a) (hnab : ¬ G.Adj a b) (hnac : ¬ G.Adj a c)
    (hb_all : ∀ z : Fin n, G.Adj u z → z ≠ a → z ≠ b → z ≠ c → G.Adj b z) : False :=
  no_nbr_dominates_common_nbrs hk G hnot hdbl hua hub.ne.symm hba
    (fun z huz haz => hb_all z huz haz.ne.symm (fun h => hnab (h ▸ haz)) (fun h => hnac (h ▸ haz)))


/-! ## Part 2 — `ℕ`-valued colourings, common colours and length-`3` colour paths -/

/-- An `ℕ`-valued proper colouring with values `< m` gives `G.Colorable m`. -/
lemma colorable_of_nat {n m : ℕ} (G : SimpleGraph (Fin n)) (d : Fin n → ℕ)
    (hd : ∀ z, d z < m) (hv : ∀ z w, G.Adj z w → d z ≠ d w) : G.Colorable m :=
  ⟨Coloring.mk (fun z => ⟨d z, hd z⟩) (fun {z w} h heq => hv z w h (Fin.mk.inj heq))⟩

/-- Any `(k - 2)`-colouring of `G - a - b`, as an `ℕ`-valued function. -/
lemma nat_coloring_of_edge {n k : ℕ} (G : SimpleGraph (Fin n))
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable (k - 2))
    {a b : Fin n} (hab : G.Adj a b) :
    ∃ col : Fin n → ℕ, (∀ z, z ≠ a → z ≠ b → col z < k - 2) ∧
      (∀ z w, z ≠ a → z ≠ b → w ≠ a → w ≠ b → G.Adj z w → col z ≠ col w) := by
  obtain ⟨c⟩ := hdbl hab
  have hmem : ∀ z, z ≠ a → z ≠ b → z ∈ ({a, b} : Set (Fin n))ᶜ := fun z h1 h2 => by
    simp [h1, h2]
  refine ⟨fun z => if h : z ∈ ({a, b} : Set (Fin n))ᶜ then (c ⟨z, h⟩).val else 0, ?_, ?_⟩
  · intro z h1 h2
    simp only [dif_pos (hmem z h1 h2)]
    exact (c _).isLt
  · intro z w hza hzb hwa hwb hzw
    simp only [dif_pos (hmem z hza hzb), dif_pos (hmem w hwa hwb)]
    intro hval
    exact c.valid (show (G.induce ({a, b} : Set (Fin n))ᶜ).Adj ⟨z, hmem z hza hzb⟩
      ⟨w, hmem w hwa hwb⟩ from hzw) (Fin.ext hval)

/-- **KPT common colour (`ℕ` form)**: every colour `i < k - 2` of a colouring of `G - x - y`
appears on a common neighbour of `x` and `y`. -/
lemma common_color_nat {n k : ℕ} (hk : 2 ≤ k) (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (k - 1)) {x y : Fin n} (hxy : G.Adj x y) (col : Fin n → ℕ)
    (h1 : ∀ z, z ≠ x → z ≠ y → col z < k - 2)
    (h2 : ∀ z w, z ≠ x → z ≠ y → w ≠ x → w ≠ y → G.Adj z w → col z ≠ col w)
    (i : ℕ) (hi : i < k - 2) : ∃ z, G.Adj x z ∧ G.Adj y z ∧ col z = i := by
  by_contra hno
  push Not at hno
  apply hnot
  have hxy' : x ≠ y := hxy.ne
  obtain ⟨d, hdx, hdy, hdo⟩ : ∃ d : Fin n → ℕ, d x = i ∧ d y = k - 2 ∧
      ∀ z, z ≠ x → z ≠ y → d z = if col z = i ∧ G.Adj x z then k - 2 else col z :=
    ⟨fun z => if z = x then i else if z = y then k - 2
      else if col z = i ∧ G.Adj x z then k - 2 else col z,
     by simp, by simp [hxy'.symm], fun z hzx hzy => by simp [hzx, hzy]⟩
  refine colorable_of_nat G d (fun z => ?_) (fun z w hzw => ?_)
  · by_cases hzx : z = x
    · rw [hzx, hdx]; omega
    · by_cases hzy : z = y
      · rw [hzy, hdy]; omega
      · rw [hdo z hzx hzy]; split_ifs
        · omega
        · have := h1 z hzx hzy; omega
  · have keyx : ∀ z, G.Adj x z → z ≠ x → z ≠ y → d z ≠ d x := by
      intro z hxz hzx hzy
      rw [hdx, hdo z hzx hzy]
      split_ifs with hc
      · omega
      · intro he; exact hc ⟨he, hxz⟩
    have keyy : ∀ z, G.Adj y z → z ≠ x → z ≠ y → d z ≠ d y := by
      intro z hyz hzx hzy
      rw [hdy, hdo z hzx hzy]
      split_ifs with hc
      · intro _; exact hno z hc.2 hyz hc.1
      · have := h1 z hzx hzy; omega
    by_cases hzx : z = x
    · subst hzx
      by_cases hwy : w = y
      · subst hwy; rw [hdx, hdy]; omega
      · exact fun h => keyx w hzw hzw.ne' hwy h.symm
    · by_cases hzy : z = y
      · subst hzy
        by_cases hwx : w = x
        · subst hwx; rw [hdx, hdy]; omega
        · exact fun h => keyy w hzw hwx hzw.ne' h.symm
      · by_cases hwx : w = x
        · subst hwx; exact keyx z hzw.symm hzx hzy
        · by_cases hwy : w = y
          · subst hwy; exact keyy z hzw.symm hzx hzy
          · rw [hdo z hzx hzy, hdo w hwx hwy]
            have hcz := h1 z hzx hzy
            have hcw := h1 w hwx hwy
            have hne := h2 z w hzx hzy hwx hwy hzw
            split_ifs with ha hb hb
            · exact fun _ => hne (ha.1.trans hb.1.symm)
            · omega
            · omega
            · exact hne

/-- **KPT colour path (`ℕ` form, Rolek–Song Prop. 2.1(b), length `3`)**: for any colours
`i ≠ j < k - 2` there is a path `x - s - w - y` with `col s = j`, `col w = i`. -/
lemma path_color_nat {n k : ℕ} (hk : 2 ≤ k) (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (k - 1)) {x y : Fin n} (hxy : G.Adj x y) (col : Fin n → ℕ)
    (h1 : ∀ z, z ≠ x → z ≠ y → col z < k - 2)
    (h2 : ∀ z w, z ≠ x → z ≠ y → w ≠ x → w ≠ y → G.Adj z w → col z ≠ col w)
    (i j : ℕ) (hi : i < k - 2) (hj : j < k - 2) (hij : i ≠ j) :
    ∃ s w, G.Adj x s ∧ G.Adj y w ∧ G.Adj s w ∧ s ≠ y ∧ w ≠ x ∧ col s = j ∧ col w = i := by
  by_contra hno
  push Not at hno
  apply hnot
  have hxy' : x ≠ y := hxy.ne
  obtain ⟨d, hdx, hdy, hdo⟩ : ∃ d : Fin n → ℕ, d x = j ∧ d y = i ∧
      ∀ z, z ≠ x → z ≠ y → d z =
        if (col z = j ∧ G.Adj x z) ∨ (col z = i ∧ G.Adj y z) then k - 2 else col z :=
    ⟨fun z => if z = x then j else if z = y then i
      else if (col z = j ∧ G.Adj x z) ∨ (col z = i ∧ G.Adj y z) then k - 2 else col z,
     by simp, by simp [hxy'.symm], fun z hzx hzy => by simp [hzx, hzy]⟩
  refine colorable_of_nat G d (fun z => ?_) (fun z w hzw => ?_)
  · by_cases hzx : z = x
    · rw [hzx, hdx]; omega
    · by_cases hzy : z = y
      · rw [hzy, hdy]; omega
      · rw [hdo z hzx hzy]; split_ifs
        · omega
        · have := h1 z hzx hzy; omega
  · -- `z` an ordinary vertex adjacent to `x` (resp. `y`)
    have keyx : ∀ z, G.Adj x z → z ≠ x → z ≠ y → d z ≠ d x := by
      intro z hxz hzx hzy
      rw [hdx, hdo z hzx hzy]
      split_ifs with hc
      · omega
      · intro he; exact hc (Or.inl ⟨he, hxz⟩)
    have keyy : ∀ z, G.Adj y z → z ≠ x → z ≠ y → d z ≠ d y := by
      intro z hyz hzx hzy
      rw [hdy, hdo z hzx hzy]
      split_ifs with hc
      · omega
      · intro he; exact hc (Or.inr ⟨he, hyz⟩)
    by_cases hzx : z = x
    · subst hzx
      by_cases hwy : w = y
      · subst hwy; rw [hdx, hdy]; exact fun h => hij h.symm
      · exact fun h => keyx w hzw hzw.ne' hwy h.symm
    · by_cases hzy : z = y
      · subst hzy
        by_cases hwx : w = x
        · subst hwx; rw [hdx, hdy]; exact hij
        · exact fun h => keyy w hzw hwx hzw.ne' h.symm
      · by_cases hwx : w = x
        · subst hwx; exact keyx z hzw.symm hzx hzy
        · by_cases hwy : w = y
          · subst hwy; exact keyy z hzw.symm hzx hzy
          · rw [hdo z hzx hzy, hdo w hwx hwy]
            have hcz := h1 z hzx hzy
            have hcw := h1 w hwx hwy
            have hne := h2 z w hzx hzy hwx hwy hzw
            split_ifs with ha hb hb
            · intro _
              rcases ha with ⟨hzj, hxz⟩ | ⟨hzi, hyz⟩ <;> rcases hb with ⟨hwj, hxw⟩ | ⟨hwi, hyw⟩
              · exact hne (hzj.trans hwj.symm)
              · exact hno z w hxz hyw hzw hzy hwx hzj hwi
              · exact hno w z hxw hyz hzw.symm hwy hzx hwj hzi
              · exact hne (hzi.trans hwi.symm)
            · omega
            · omega
            · exact hne

/-- **Rolek–Song Lemma 2.4(a) (`ℕ` form)**: if every common neighbour of `x, y` of colour `i` is
anticomplete to the colour-`j` part of `N(x) - y`, then `y` has a colour-`i` neighbour outside
`N[x]`. -/
lemma cover_of_anticomplete {n k : ℕ} (hk : 2 ≤ k) (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (k - 1)) {x y : Fin n} (hxy : G.Adj x y) (col : Fin n → ℕ)
    (h1 : ∀ z, z ≠ x → z ≠ y → col z < k - 2)
    (h2 : ∀ z w, z ≠ x → z ≠ y → w ≠ x → w ≠ y → G.Adj z w → col z ≠ col w)
    (i j : ℕ) (hi : i < k - 2) (hj : j < k - 2) (hij : i ≠ j)
    (hanti : ∀ z, G.Adj x z → G.Adj y z → col z = i →
      ∀ s, G.Adj x s → s ≠ y → col s = j → ¬ G.Adj z s) :
    ∃ w, G.Adj y w ∧ ¬ G.Adj x w ∧ w ≠ x ∧ col w = i := by
  obtain ⟨s, w, hxs, hyw, hsw, hsy, hwx, hcs, hcw⟩ :=
    path_color_nat hk G hnot hxy col h1 h2 i j hi hj hij
  exact ⟨w, hyw, fun hxw => hanti w hxw hyw hcw s hxs hsy hcs hsw.symm, hwx, hcw⟩

/-! ## Part 3 — Finset helpers -/

lemma three_le_card {α : Type*} [DecidableEq α] {s : Finset α} {a b c : α}
    (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    3 ≤ s.card := by
  have hsub : ({a, b, c} : Finset α) ⊆ s := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl <;> assumption
  calc 3 = ({a, b, c} : Finset α).card := (Finset.card_eq_three.mpr ⟨a, b, c, hab, hac, hbc, rfl⟩).symm
    _ ≤ s.card := Finset.card_le_card hsub

/-- A fibre of a proper colouring inside a set with no independent triple has size `≤ 2`. -/
lemma fiber_le_two {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (f : Fin n → ℕ)
    (hprop : ∀ p ∈ S, ∀ q ∈ S, G.Adj p q → f p ≠ f q)
    (htri : ∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, p ≠ q → p ≠ r → q ≠ r →
      ¬ G.Adj p q → ¬ G.Adj p r → ¬ G.Adj q r → False)
    (c : ℕ) : (S.filter (fun z => f z = c)).card ≤ 2 := by
  by_contra h3
  obtain ⟨T, hTS, hT⟩ := Finset.exists_subset_card_eq (show 3 ≤ (S.filter (fun z => f z = c)).card by omega)
  obtain ⟨p, q, r, hpq, hpr, hqr, rfl⟩ := Finset.card_eq_three.mp hT
  have hp := Finset.mem_filter.mp (hTS (show p ∈ ({p, q, r} : Finset (Fin n)) by simp))
  have hq := Finset.mem_filter.mp (hTS (show q ∈ ({p, q, r} : Finset (Fin n)) by simp))
  have hr := Finset.mem_filter.mp (hTS (show r ∈ ({p, q, r} : Finset (Fin n)) by simp))
  exact htri p hp.1 q hq.1 r hr.1 hpq hpr hqr
    (fun h => hprop p hp.1 q hq.1 h (hp.2.trans hq.2.symm))
    (fun h => hprop p hp.1 r hr.1 h (hp.2.trans hr.2.symm))
    (fun h => hprop q hq.1 r hr.1 h (hq.2.trans hr.2.symm))

/-! ## Part 4 — Main theorem: neighbours of a degree-`(k + 1)` vertex have degree `≥ k + 3` -/

/-- **Main Theorem (`dc_deg_kp1_nbr_deg_ge_kp3`, Rolek–Song 2017 Thm 1.4 / Cor 1.5, all `k ≥ 4`)**:
in a `k`-chromatic double-critical graph without isolated vertices, if `deg(x) = k + 1` and `x`
is not an apex, then **every neighbour `y` of `x` has `deg(y) ≥ k + 3`**. In particular no vertex of
degree `k + 1` is adjacent to a vertex of degree `k + 1` or `k + 2` (no claw-freeness needed). -/
theorem dc_deg_kp1_nbr_deg_ge_kp3 {n k : ℕ} (hk : 4 ≤ k) (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (k - 1))
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable (k - 2))
    (hno_iso : ∀ v : Fin n, ∃ w : Fin n, G.Adj v w)
    {x y : Fin n} (hxy : G.Adj x y)
    (hdx : (Finset.univ.filter (fun z : Fin n => G.Adj x z)).card = k + 1)
    (hnon_apex : ∃ b : Fin n, b ≠ x ∧ ¬ G.Adj x b) :
    k + 3 ≤ (Finset.univ.filter (fun z : Fin n => G.Adj y z)).card := by
  ------------------------------------------------------------------ non-neighbour sets
  obtain ⟨non, hnon⟩ : ∃ non : Fin n → Finset (Fin n),
      ∀ z s, s ∈ non z ↔ G.Adj x s ∧ s ≠ z ∧ ¬ G.Adj z s :=
    ⟨fun z => Finset.univ.filter (fun s : Fin n => G.Adj x s ∧ s ≠ z ∧ ¬ G.Adj z s),
     fun z s => by simp⟩
  have hnon_eq : ∀ z, non z = Finset.univ.filter (fun s : Fin n => G.Adj x s ∧ s ≠ z ∧ ¬ G.Adj z s) :=
    fun z => Finset.ext fun s => by rw [hnon]; simp
  have hle2 : ∀ z, G.Adj x z → (non z).card ≤ 2 := fun z hxz => by
    rw [hnon_eq]; exact non_nbr_deg_le_two (by omega) G hnot hdbl hdx hxz
  have hne1 : ∀ z, G.Adj x z → (non z).card ≠ 1 := fun z hxz h1 => by
    obtain ⟨s, hs⟩ := Finset.card_eq_one.mp h1
    have hsm : s ∈ non z := by rw [hs]; simp
    obtain ⟨hxs, hsz, hnzs⟩ := (hnon z s).mp hsm
    refine no_non_nbr_deg_one (by omega) G hnot hdbl hxs hxz hsz.symm (fun h => hnzs h.symm) ?_
    intro w hxw hwz hws
    by_contra hzw
    have : w ∈ non z := (hnon z w).mpr ⟨hxw, hwz, hzw⟩
    rw [hs] at this
    exact hws (Finset.mem_singleton.mp this)
  have hcard2 : ∀ z, G.Adj x z → (non z).Nonempty → (non z).card = 2 := fun z hxz hne => by
    have := hle2 z hxz; have := hne1 z hxz; have := hne.card_pos; omega
  -- No independent triple inside `N(x)`.
  have htriple : ∀ p q r, G.Adj x p → G.Adj x q → G.Adj x r → p ≠ q → p ≠ r → q ≠ r →
      ¬ G.Adj p q → ¬ G.Adj p r → ¬ G.Adj q r → False := by
    intro p q r hp hq hr hpq hpr hqr npq npr nqr
    refine no_non_nbr_C3 (by omega) G hnot hdbl (u := x) (a := q) (b := r) (c := p) hq hr
      hqr.symm nqr (fun h => npq h.symm) ?_
    intro z hxz hzq hzr hzp
    by_contra hrz
    have h3 := three_le_card ((hnon r p).mpr ⟨hp, hpr, fun h => npr h.symm⟩)
      ((hnon r q).mpr ⟨hq, hqr, fun h => nqr h.symm⟩) ((hnon r z).mpr ⟨hxz, hzr, hrz⟩)
      hpq (fun h => hzp h.symm) (fun h => hzq h.symm)
    have := hle2 r hr; omega
  ------------------------------------------------------------------ an edge outside `N[x]`
  obtain ⟨b0, hb0x, hnb0⟩ := hnon_apex
  have hedge : ∃ b2, G.Adj b0 b2 ∧ b2 ≠ x ∧ ¬ G.Adj x b2 := by
    by_contra hno
    push Not at hno
    obtain ⟨w, hb0w⟩ := hno_iso b0
    obtain ⟨col0, hc1, hc2⟩ := nat_coloring_of_edge G hdbl hb0w
    have hxw : x ≠ w := fun h => hnb0 (by rw [h]; exact hb0w.symm)
    obtain ⟨z, hb0z, hwz, hcz⟩ := common_color_nat (by omega) G hnot hb0w col0 hc1 hc2 (col0 x)
      (hc1 x hb0x.symm hxw)
    have hzx : z ≠ x := fun h => hnb0 (by rw [← h]; exact hb0z.symm)
    exact hc2 x z hb0x.symm hxw hb0z.ne' hwz.ne' (hno z hb0z hzx) hcz.symm
  obtain ⟨b2, hb0b2, hb2x, hnb2⟩ := hedge
  ------------------------------------------------------------------ `≥ 8` non-isolated vertices
  set Nx := Finset.univ.filter (fun z : Fin n => G.Adj x z) with hNx
  have hmemNx : ∀ z, z ∈ Nx ↔ G.Adj x z := fun z => by simp [hNx]
  set NI := Nx.filter (fun z => (non z).Nonempty) with hNI
  have hNI8 : 8 ≤ NI.card := by
    obtain ⟨col', hc1', hc2'⟩ := nat_coloring_of_edge G hdbl hb0b2
    have hdom : ∀ z, G.Adj x z → z ≠ b0 ∧ z ≠ b2 := fun z h =>
      ⟨fun e => hnb0 (by rw [← e]; exact h), fun e => hnb2 (by rw [← e]; exact h)⟩
    have hne_x : ∀ z, G.Adj x z → col' z ≠ col' x := fun z h =>
      (hc2' x z hb0x.symm hb2x.symm (hdom z h).1 (hdom z h).2 h).symm
    set Pd := Nx.filter (fun z => ∃ z' ∈ Nx, z' ≠ z ∧ col' z' = col' z) with hPd
    set Qd := Nx.filter (fun z => ¬ ∃ z' ∈ Nx, z' ≠ z ∧ col' z' = col' z) with hQd
    have hPQ : Pd.card + Qd.card = k + 1 := by
      rw [hPd, hQd, Finset.card_filter_add_card_filter_not]; exact hdx
    have himg_le : (Nx.image col').card ≤ k - 3 := by
      have hsub : Nx.image col' ⊆ (Finset.range (k - 2)).erase (col' x) := by
        intro c hc
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hc
        have hxz := (hmemNx z).mp hz
        exact Finset.mem_erase.mpr ⟨hne_x z hxz,
          Finset.mem_range.mpr (hc1' z (hdom z hxz).1 (hdom z hxz).2)⟩
      have := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_range.mpr (hc1' x hb0x.symm hb2x.symm)),
        Finset.card_range] at this
      omega
    have himg_split : Nx.image col' = Pd.image col' ∪ Qd.image col' := by
      rw [← Finset.image_union, hPd, hQd, Finset.filter_union_filter_not_eq]
    have hdisj : Disjoint (Pd.image col') (Qd.image col') := by
      rw [Finset.disjoint_left]
      intro c hcP hcQ
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hcP
      obtain ⟨q, hq, hqp⟩ := Finset.mem_image.mp hcQ
      have hp' := Finset.mem_filter.mp hp
      have hq' := Finset.mem_filter.mp hq
      have hpq : p ≠ q := by
        intro h; subst h; exact hq'.2 hp'.2
      exact hq'.2 ⟨p, hp'.1, hpq, hqp.symm⟩
    have hQinj : (Qd.image col').card = Qd.card := by
      refine Finset.card_image_of_injOn (fun q1 hq1 q2 hq2 he => ?_)
      by_contra hne
      exact (Finset.mem_filter.mp (Finset.mem_coe.mp hq1)).2
        ⟨q2, (Finset.mem_filter.mp (Finset.mem_coe.mp hq2)).1, fun h => hne h.symm, he.symm⟩
    have hPfib : Pd.card ≤ 2 * (Pd.image col').card := by
      refine Finset.card_le_mul_card_image Pd 2 (fun c _ => ?_)
      refine fiber_le_two G Pd col' (fun p hp q hq hpq => ?_) (fun p hp q hq r hr => ?_) c
      · have hxp := (hmemNx p).mp (Finset.mem_filter.mp hp).1
        have hxq := (hmemNx q).mp (Finset.mem_filter.mp hq).1
        exact hc2' p q (hdom p hxp).1 (hdom p hxp).2 (hdom q hxq).1 (hdom q hxq).2 hpq
      · exact htriple p q r ((hmemNx p).mp (Finset.mem_filter.mp hp).1)
          ((hmemNx q).mp (Finset.mem_filter.mp hq).1) ((hmemNx r).mp (Finset.mem_filter.mp hr).1)
    have hcard_union : (Nx.image col').card = (Pd.image col').card + (Qd.image col').card := by
      rw [himg_split, Finset.card_union_of_disjoint hdisj]
    have hPd8 : 8 ≤ Pd.card := by omega
    have hPd_NI : Pd ⊆ NI := by
      intro z hz
      obtain ⟨hzN, z', hz'N, hz'z, hcol⟩ := Finset.mem_filter.mp hz
      have hxz := (hmemNx z).mp hzN
      have hxz' := (hmemNx z').mp hz'N
      refine Finset.mem_filter.mpr ⟨hzN, ⟨z', (hnon z z').mpr ⟨hxz', hz'z, fun h => ?_⟩⟩⟩
      exact hc2' z z' (hdom z hxz).1 (hdom z hxz).2 (hdom z' hxz').1 (hdom z' hxz').2 h hcol.symm
    exact hPd8.trans (Finset.card_le_card hPd_NI)
  ------------------------------------------------------------------ degree decomposition of `y`
  set cn := Finset.univ.filter (fun z : Fin n => G.Adj x z ∧ G.Adj y z) with hcn
  set R := Finset.univ.filter (fun w : Fin n => G.Adj y w ∧ ¬ G.Adj x w ∧ w ≠ x) with hR
  have hmemcn : ∀ z, z ∈ cn ↔ G.Adj x z ∧ G.Adj y z := fun z => by simp [hcn]
  have hmemR : ∀ w, w ∈ R ↔ G.Adj y w ∧ ¬ G.Adj x w ∧ w ≠ x := fun w => by simp [hR]
  have hdegy : 1 + cn.card + R.card ≤ (Finset.univ.filter (fun z : Fin n => G.Adj y z)).card := by
    have hdisj : Disjoint cn R := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      exact ((hmemR z).mp hz2).2.1 ((hmemcn z).mp hz1).1
    have hxnot : x ∉ cn ∪ R := by
      intro h
      rcases Finset.mem_union.mp h with h | h
      · exact G.loopless.irrefl x ((hmemcn x).mp h).1
      · exact ((hmemR x).mp h).2.2 rfl
    have hsub : insert x (cn ∪ R) ⊆ Finset.univ.filter (fun z : Fin n => G.Adj y z) := by
      intro z hz
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rcases Finset.mem_insert.mp hz with h | h
      · rw [h]; exact hxy.symm
      · rcases Finset.mem_union.mp h with h | h
        · exact ((hmemcn z).mp h).2
        · exact ((hmemR z).mp h).1
    have := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hxnot, Finset.card_union_of_disjoint hdisj] at this
    omega
  have hcn_non : cn.card + (non y).card = k := by
    have hpart : cn ∪ non y = Nx.erase y := by
      ext z
      rw [Finset.mem_union, hmemcn, hnon, Finset.mem_erase, hmemNx]
      constructor
      · rintro (⟨hxz, hyz⟩ | ⟨hxz, hzy, _⟩)
        · exact ⟨hyz.ne', hxz⟩
        · exact ⟨hzy, hxz⟩
      · rintro ⟨hzy, hxz⟩
        by_cases hyz : G.Adj y z
        · exact Or.inl ⟨hxz, hyz⟩
        · exact Or.inr ⟨hxz, hzy, hyz⟩
    have hdisj : Disjoint cn (non y) := by
      rw [Finset.disjoint_left]
      intro z h1 h2
      exact ((hnon y z).mp h2).2.2 ((hmemcn z).mp h1).2
    have h1 := congrArg Finset.card hpart
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem ((hmemNx y).mpr hxy)] at h1
    omega
  ------------------------------------------------------------------ the colouring of `G - x - y`
  obtain ⟨col, h1, h2⟩ := nat_coloring_of_edge G hdbl hxy
  have hF1 := common_color_nat (by omega) G hnot hxy col h1 h2
  have hcov := cover_of_anticomplete (by omega) G hnot hxy col h1 h2
  have hR_ge : ∀ Gd : Finset (Fin n), Set.InjOn col ↑Gd →
      (∀ z ∈ Gd, ∃ w ∈ R, col w = col z) → Gd.card ≤ R.card := by
    intro Gd hinj hcovd
    have hsub : Gd.image col ⊆ R.image col := by
      intro c hc
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hc
      obtain ⟨w, hw, hcw⟩ := hcovd z hz
      exact Finset.mem_image.mpr ⟨w, hw, hcw⟩
    calc Gd.card = (Gd.image col).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (R.image col).card := Finset.card_le_card hsub
      _ ≤ R.card := Finset.card_image_le
  have hne_xy : ∀ z, G.Adj x z → G.Adj y z → z ≠ x ∧ z ≠ y := fun z hxz hyz => ⟨hxz.ne', hyz.ne'⟩
  have hnon_y : (non y).card = 0 ∨ (non y).card = 2 := by
    have := hle2 y hxy; have := hne1 y hxy; omega
  rcases hnon_y with h0 | h2y
  · ---------------------------------------------------------------- Case 2: `y` local apex
    have hall_y : ∀ s, G.Adj x s → s ≠ y → G.Adj y s := by
      intro s hxs hsy
      by_contra hys
      have : s ∈ non y := (hnon y s).mpr ⟨hxs, hsy, hys⟩
      rw [Finset.card_eq_zero.mp h0] at this
      simp at this
    have hcn_card : cn.card = k := by omega
    set D := cn.filter (fun z => ∃ z', G.Adj x z' ∧ G.Adj y z' ∧ z' ≠ z ∧ col z' = col z) with hD
    set S := cn.filter (fun z => ¬ ∃ z', G.Adj x z' ∧ G.Adj y z' ∧ z' ≠ z ∧ col z' = col z) with hS
    have hmemD : ∀ z, z ∈ D ↔ (G.Adj x z ∧ G.Adj y z) ∧
        ∃ z', G.Adj x z' ∧ G.Adj y z' ∧ z' ≠ z ∧ col z' = col z := fun z => by
      rw [hD, Finset.mem_filter, hmemcn]
    have hmemS : ∀ z, z ∈ S ↔ (G.Adj x z ∧ G.Adj y z) ∧
        ¬ ∃ z', G.Adj x z' ∧ G.Adj y z' ∧ z' ≠ z ∧ col z' = col z := fun z => by
      rw [hS, Finset.mem_filter, hmemcn]
    have hDS : D.card + S.card = k := by
      rw [hD, hS, Finset.card_filter_add_card_filter_not]; exact hcn_card
    have himg : (cn.image col).card = k - 2 := by
      have heq : cn.image col = Finset.range (k - 2) := by
        ext c
        rw [Finset.mem_image, Finset.mem_range]
        constructor
        · rintro ⟨z, hz, rfl⟩
          obtain ⟨hxz, hyz⟩ := (hmemcn z).mp hz
          exact h1 z hxz.ne' hyz.ne'
        · intro hc
          obtain ⟨z, hxz, hyz, hcz⟩ := hF1 c hc
          exact ⟨z, (hmemcn z).mpr ⟨hxz, hyz⟩, hcz⟩
      rw [heq, Finset.card_range]
    have himg_split : cn.image col = D.image col ∪ S.image col := by
      rw [← Finset.image_union, hD, hS, Finset.filter_union_filter_not_eq]
    have hdisj : Disjoint (D.image col) (S.image col) := by
      rw [Finset.disjoint_left]
      intro c hcD hcS
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hcD
      obtain ⟨q, hq, hqp⟩ := Finset.mem_image.mp hcS
      have hp' := (hmemD p).mp hp
      have hq' := (hmemS q).mp hq
      have hpq : p ≠ q := by intro h; subst h; exact hq'.2 hp'.2
      exact hq'.2 ⟨p, hp'.1.1, hp'.1.2, hpq, hqp.symm⟩
    have hSinj : Set.InjOn col ↑S := by
      intro q1 hq1 q2 hq2 he
      by_contra hne
      have hq1' := (hmemS q1).mp (Finset.mem_coe.mp hq1)
      have hq2' := (hmemS q2).mp (Finset.mem_coe.mp hq2)
      exact hq1'.2 ⟨q2, hq2'.1.1, hq2'.1.2, fun h => hne h.symm, he.symm⟩
    have hSimg : (S.image col).card = S.card := Finset.card_image_of_injOn hSinj
    have hprop_cn : ∀ p ∈ cn, ∀ q ∈ cn, G.Adj p q → col p ≠ col q := by
      intro p hp q hq hpq
      obtain ⟨hxp, hyp⟩ := (hmemcn p).mp hp
      obtain ⟨hxq, hyq⟩ := (hmemcn q).mp hq
      exact h2 p q hxp.ne' hyp.ne' hxq.ne' hyq.ne' hpq
    have htri_cn : ∀ p ∈ cn, ∀ q ∈ cn, ∀ r ∈ cn, p ≠ q → p ≠ r → q ≠ r →
        ¬ G.Adj p q → ¬ G.Adj p r → ¬ G.Adj q r → False := fun p hp q hq r hr =>
      htriple p q r ((hmemcn p).mp hp).1 ((hmemcn q).mp hq).1 ((hmemcn r).mp hr).1
    have hDsub : D ⊆ cn := Finset.filter_subset _ _
    have hDfib_le : D.card ≤ 2 * (D.image col).card := by
      refine Finset.card_le_mul_card_image D 2 (fun c _ => ?_)
      exact fiber_le_two G D col (fun p hp q hq => hprop_cn p (hDsub hp) q (hDsub hq))
        (fun p hp q hq r hr => htri_cn p (hDsub hp) q (hDsub hq) r (hDsub hr)) c
    have hDfib_ge : 2 * (D.image col).card ≤ D.card := by
      rw [Finset.card_eq_sum_card_image col D]
      calc 2 * (D.image col).card = ∑ _c ∈ D.image col, 2 := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
        _ ≤ ∑ c ∈ D.image col, (D.filter (fun z => col z = c)).card := by
          refine Finset.sum_le_sum (fun c hc => ?_)
          obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hc
          obtain ⟨hzc, z', hxz', hyz', hz'z, hcz'⟩ := (hmemD z).mp hz
          have hz'D : z' ∈ D := (hmemD z').mpr ⟨⟨hxz', hyz'⟩, z, hzc.1, hzc.2, hz'z.symm, hcz'.symm⟩
          have hsub2 : ({z, z'} : Finset (Fin n)) ⊆ D.filter (fun w => col w = col z) := by
            intro t ht
            simp only [Finset.mem_insert, Finset.mem_singleton] at ht
            rcases ht with rfl | rfl
            · exact Finset.mem_filter.mpr ⟨hz, rfl⟩
            · exact Finset.mem_filter.mpr ⟨hz'D, hcz'⟩
          have := Finset.card_le_card hsub2
          rwa [Finset.card_pair hz'z.symm] at this
    have hcard_union : (cn.image col).card = (D.image col).card + (S.image col).card := by
      rw [himg_split, Finset.card_union_of_disjoint hdisj]
    have hD4 : D.card = 4 := by omega
    have hDimg2 : (D.image col).card = 2 := by omega
    -- non-isolated singletons
    set NS := S.filter (fun z => (non z).Nonempty) with hNS
    have hNS4 : 4 ≤ NS.card := by
      have hsub : NI ⊆ D ∪ NS := by
        intro z hz
        obtain ⟨hzN, hne⟩ := Finset.mem_filter.mp hz
        have hxz := (hmemNx z).mp hzN
        have hzy : z ≠ y := by
          intro h; rw [h, Finset.card_eq_zero.mp h0] at hne; exact Finset.not_nonempty_empty hne
        have hzcn : z ∈ cn := (hmemcn z).mpr ⟨hxz, hall_y z hxz hzy⟩
        by_cases hzD : z ∈ D
        · exact Finset.mem_union.mpr (Or.inl hzD)
        · refine Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨?_, hne⟩))
          rw [hS]; rw [hD] at hzD
          exact Finset.mem_filter.mpr ⟨hzcn, fun h => hzD (Finset.mem_filter.mpr ⟨hzcn, h⟩)⟩
      have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      omega
    set Good2 := S.filter (fun z => ∃ s ∈ S, s ≠ z ∧ ¬ G.Adj z s) with hGood2
    have hGood2_le : Good2.card ≤ R.card := by
      refine hR_ge Good2 (hSinj.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))) ?_
      intro z hz
      obtain ⟨hzS, s, hsS, hsz, hnzs⟩ := Finset.mem_filter.mp hz
      have hzS' := (hmemS z).mp hzS
      have hsS' := (hmemS s).mp hsS
      have hczs : col z ≠ col s := fun he => hzS'.2 ⟨s, hsS'.1.1, hsS'.1.2, hsz, he.symm⟩
      obtain ⟨w, hyw, hnxw, hwx, hcw⟩ := hcov (col z) (col s)
        (h1 z hzS'.1.1.ne' hzS'.1.2.ne') (h1 s hsS'.1.1.ne' hsS'.1.2.ne') hczs (by
          intro z' hxz' hyz' hcz' s' hxs' hs'y hcs'
          have hz'z : z' = z := by
            by_contra hne; exact hzS'.2 ⟨z', hxz', hyz', hne, hcz'⟩
          have hs's : s' = s := by
            by_contra hne
            exact hsS'.2 ⟨s', hxs', hall_y s' hxs' hs'y, hne, hcs'⟩
          rw [hz'z, hs's]; exact hnzs)
      exact ⟨w, (hmemR w).mpr ⟨hyw, hnxw, hwx⟩, hcw⟩
    -- at most two bad non-isolated singletons
    obtain ⟨d1, hd1⟩ : D.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨⟨hxd1, hyd1⟩, d1', hxd1', hyd1', hd1'd1, hcd1'⟩ := (hmemD d1).mp hd1
    have hd1'D : d1' ∈ D := (hmemD d1').mpr ⟨⟨hxd1', hyd1'⟩, d1, hxd1, hyd1, hd1'd1.symm, hcd1'.symm⟩
    have hnadj_d1 : ¬ G.Adj d1 d1' := fun h =>
      h2 d1 d1' hxd1.ne' hyd1.ne' hxd1'.ne' hyd1'.ne' h hcd1'.symm
    have hSD : ∀ z, z ∈ S → z ∉ D := fun z hzS hzD => ((hmemS z).mp hzS).2 ((hmemD z).mp hzD).2
    have hbad : NS.filter (fun z => z ∉ Good2) ⊆
        ((non d1).filter (fun z => z ∈ S)) ∪ ((non d1').filter (fun z => z ∈ S)) := by
      intro z hz
      obtain ⟨hzNS, hzG⟩ := Finset.mem_filter.mp hz
      obtain ⟨hzS, hne⟩ := Finset.mem_filter.mp hzNS
      have hzS' := (hmemS z).mp hzS
      have hxz := hzS'.1.1
      have hyz := hzS'.1.2
      have hc2 := hcard2 z hxz hne
      -- every non-neighbour of `z` lies in `D`
      have hnonD : ∀ s ∈ non z, s ∈ D := by
        intro s hs
        obtain ⟨hxs, hsz, hnzs⟩ := (hnon z s).mp hs
        have hsy : s ≠ y := fun h => hnzs (h ▸ hyz.symm)
        have hscn : s ∈ cn := (hmemcn s).mpr ⟨hxs, hall_y s hxs hsy⟩
        by_contra hsD
        have hsS : s ∈ S := by
          rw [hS]; rw [hD] at hsD
          exact Finset.mem_filter.mpr ⟨hscn, fun h => hsD (Finset.mem_filter.mpr ⟨hscn, h⟩)⟩
        exact hzG (Finset.mem_filter.mpr ⟨hzS, s, hsS, hsz, hnzs⟩)
      by_contra hnot_in
      have hzd1 : z ≠ d1 := fun h => hSD z hzS (by rw [h]; exact hd1)
      have hzd1' : z ≠ d1' := fun h => hSD z hzS (by rw [h]; exact hd1'D)
      have had1 : G.Adj d1 z := by
        by_contra h
        exact hnot_in (Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨(hnon d1 z).mpr ⟨hxz, hzd1, h⟩, hzS⟩)))
      have had1' : G.Adj d1' z := by
        by_contra h
        exact hnot_in (Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨(hnon d1' z).mpr ⟨hxz, hzd1', h⟩, hzS⟩)))
      obtain ⟨s1, s2, hs12, hnz⟩ := Finset.card_eq_two.mp hc2
      have hs1 : s1 ∈ non z := by rw [hnz]; simp
      have hs2 : s2 ∈ non z := by rw [hnz]; simp
      obtain ⟨hxs1, hs1z, hnzs1⟩ := (hnon z s1).mp hs1
      obtain ⟨hxs2, hs2z, hnzs2⟩ := (hnon z s2).mp hs2
      have hs1D := hnonD s1 hs1
      have hs2D := hnonD s2 hs2
      have hys1 := ((hmemD s1).mp hs1D).1.2
      have hys2 := ((hmemD s2).mp hs2D).1.2
      -- colours of `s1, s2` differ from `col d1`
      have hcol_ne : ∀ s ∈ non z, s ∈ D → col s ≠ col d1 := by
        intro s hs hsD he
        obtain ⟨hxs, hsz, hnzs⟩ := (hnon z s).mp hs
        have hys := ((hmemD s).mp hsD).1.2
        have hsd1 : s ≠ d1 := fun h => hnzs (h ▸ had1.symm)
        have hsd1' : s ≠ d1' := fun h => hnzs (h ▸ had1'.symm)
        exact htriple s d1 d1' hxs hxd1 hxd1' hsd1 hsd1' hd1'd1.symm
          (fun h => h2 s d1 hxs.ne' hys.ne' hxd1.ne' hyd1.ne' h he)
          (fun h => h2 s d1' hxs.ne' hys.ne' hxd1'.ne' hyd1'.ne' h (he.trans hcd1'.symm))
          hnadj_d1
      have hmem_er : ∀ s ∈ non z, col s ∈ (D.image col).erase (col d1) := fun s hs =>
        Finset.mem_erase.mpr ⟨hcol_ne s hs (hnonD s hs), Finset.mem_image.mpr ⟨s, hnonD s hs, rfl⟩⟩
      have hcard_er : ((D.image col).erase (col d1)).card = 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_image.mpr ⟨d1, hd1, rfl⟩), hDimg2]
      have hcs12 : col s1 = col s2 :=
        Finset.card_le_one.mp (le_of_eq hcard_er) _ (hmem_er s1 hs1) _ (hmem_er s2 hs2)
      exact htriple z s1 s2 hxz hxs1 hxs2 hs1z.symm hs2z.symm hs12 hnzs1 hnzs2
        (fun h => h2 s1 s2 hxs1.ne' hys1.ne' hxs2.ne' hys2.ne' h hcs12)
    have hle1 : ∀ d d', G.Adj x d → d' ∈ non d → d' ∉ S →
        ((non d).filter (fun z => z ∈ S)).card ≤ 1 := by
      intro d d' hxd hd' hd'S
      have hsub : (non d).filter (fun z => z ∈ S) ⊆ (non d).erase d' := by
        intro z hz
        obtain ⟨hz1, hz2⟩ := Finset.mem_filter.mp hz
        exact Finset.mem_erase.mpr ⟨fun h => hd'S (h ▸ hz2), hz1⟩
      have := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hd'] at this
      have := hle2 d hxd
      omega
    have hb1 := hle1 d1 d1' hxd1 ((hnon d1 d1').mpr ⟨hxd1', hd1'd1, hnadj_d1⟩)
      (fun h => hSD d1' h hd1'D)
    have hb2 := hle1 d1' d1 hxd1' ((hnon d1' d1).mpr ⟨hxd1, hd1'd1.symm, fun h => hnadj_d1 h.symm⟩)
      (fun h => hSD d1 h hd1)
    have hbad_le : (NS.filter (fun z => z ∉ Good2)).card ≤ 2 :=
      ((Finset.card_le_card hbad).trans (Finset.card_union_le _ _)).trans (by omega)
    have hgood_sub : NS.filter (fun z => z ∈ Good2) ⊆ Good2 := fun z hz => (Finset.mem_filter.mp hz).2
    have hsplitNS := Finset.card_filter_add_card_filter_not (s := NS) (fun z => z ∈ Good2)
    have := Finset.card_le_card hgood_sub
    omega
  · ---------------------------------------------------------------- Case 1: `y` has two non-neighbours
    have hcn_card : cn.card = k - 2 := by omega
    obtain ⟨a, b, hab_ne, hnon_ab⟩ := Finset.card_eq_two.mp h2y
    have ha := (hnon y a).mp (by rw [hnon_ab]; simp)
    have hb := (hnon y b).mp (by rw [hnon_ab]; simp)
    have hxa := ha.1
    have hxb := hb.1
    have hab : G.Adj a b := by
      by_contra h
      exact htriple y a b hxy hxa hxb ha.2.1.symm hb.2.1.symm hab_ne ha.2.2 hb.2.2 h
    have hsplit : ∀ s, G.Adj x s → s ≠ y → G.Adj y s ∨ s = a ∨ s = b := by
      intro s hxs hsy
      by_cases hys : G.Adj y s
      · exact Or.inl hys
      · have : s ∈ non y := (hnon y s).mpr ⟨hxs, hsy, hys⟩
        rw [hnon_ab] at this
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        exact Or.inr this
    have hca := h1 a hxa.ne' ha.2.1
    have hcb := h1 b hxb.ne' hb.2.1
    -- injectivity of `col` on `cn`
    have hinj : Set.InjOn col ↑cn := by
      have hrange : Finset.range (k - 2) ⊆ cn.image col := fun i hi => by
        obtain ⟨z, hxz, hyz, hcz⟩ := hF1 i (Finset.mem_range.mp hi)
        exact Finset.mem_image.mpr ⟨z, (hmemcn z).mpr ⟨hxz, hyz⟩, hcz⟩
      have hcard_img : (cn.image col).card = cn.card := by
        refine le_antisymm Finset.card_image_le ?_
        have := Finset.card_le_card hrange
        rw [Finset.card_range] at this
        omega
      exact Finset.card_image_iff.mp hcard_img
    have hinj' : ∀ z z', G.Adj x z → G.Adj y z → G.Adj x z' → G.Adj y z' → col z = col z' → z = z' :=
      fun z z' hxz hyz hxz' hyz' he =>
        hinj (Finset.mem_coe.mpr ((hmemcn z).mpr ⟨hxz, hyz⟩))
          (Finset.mem_coe.mpr ((hmemcn z').mpr ⟨hxz', hyz'⟩)) he
    obtain ⟨va, hxva, hyva, hcva⟩ := hF1 (col a) hca
    obtain ⟨vb, hxvb, hyvb, hcvb⟩ := hF1 (col b) hcb
    have hnava : ¬ G.Adj a va := fun h => h2 a va hxa.ne' ha.2.1 hxva.ne' hyva.ne' h hcva.symm
    have hnbvb : ¬ G.Adj b vb := fun h => h2 b vb hxb.ne' hb.2.1 hxvb.ne' hyvb.ne' h hcvb.symm
    have hcab : col a ≠ col b := h2 a b hxa.ne' ha.2.1 hxb.ne' hb.2.1 hab
    have hva_vb : va ≠ vb := fun h => hcab (by rw [← hcva, ← hcvb, h])
    have hva_a : va ≠ a := fun h => ha.2.2 (by rw [← h]; exact hyva)
    have hvb_b : vb ≠ b := fun h => hb.2.2 (by rw [← h]; exact hyvb)
    have hva_b : va ≠ b := fun h => hb.2.2 (by rw [← h]; exact hyva)
    have hvb_a : vb ≠ a := fun h => ha.2.2 (by rw [← h]; exact hyvb)
    have hya_ne : y ≠ va := hyva.ne
    have hyb_ne : y ≠ vb := hyvb.ne
    have hall_a : ∀ s, G.Adj x s → s ≠ a → s ≠ y → s ≠ va → G.Adj a s := by
      intro s hxs hsa hsy hsva
      by_contra has
      have h3 := three_le_card ((hnon a y).mpr ⟨hxy, ha.2.1.symm, fun h => ha.2.2 h.symm⟩)
        ((hnon a va).mpr ⟨hxva, hva_a, hnava⟩) ((hnon a s).mpr ⟨hxs, hsa, has⟩)
        hya_ne (fun h => hsy h.symm) (fun h => hsva h.symm)
      have := hle2 a hxa; omega
    have hall_b : ∀ s, G.Adj x s → s ≠ b → s ≠ y → s ≠ vb → G.Adj b s := by
      intro s hxs hsb hsy hsvb
      by_contra hbs
      have h3 := three_le_card ((hnon b y).mpr ⟨hxy, hb.2.1.symm, fun h => hb.2.2 h.symm⟩)
        ((hnon b vb).mpr ⟨hxvb, hvb_b, hnbvb⟩) ((hnon b s).mpr ⟨hxs, hsb, hbs⟩)
        hyb_ne (fun h => hsy h.symm) (fun h => hsvb h.symm)
      have := hle2 b hxb; omega
    -- `M` = non-isolated common neighbours; `|M| ≥ 5`
    set M := cn.filter (fun z => (non z).Nonempty) with hM
    have hmemM : ∀ z, z ∈ M ↔ (G.Adj x z ∧ G.Adj y z) ∧ (non z).Nonempty := fun z => by
      rw [hM, Finset.mem_filter, hmemcn]
    have hM5 : 5 ≤ M.card := by
      have hsub : NI ⊆ insert y (insert a (insert b M)) := by
        intro z hz
        obtain ⟨hzN, hne⟩ := Finset.mem_filter.mp hz
        have hxz := (hmemNx z).mp hzN
        by_cases hzy : z = y
        · exact Finset.mem_insert.mpr (Or.inl hzy)
        rcases hsplit z hxz hzy with hyz | rfl | rfl
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            ((hmemM z).mpr ⟨⟨hxz, hyz⟩, hne⟩)))
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      have h := Finset.card_le_card hsub
      have e1 := Finset.card_insert_le y (insert a (insert b M))
      have e2 := Finset.card_insert_le a (insert b M)
      have e3 := Finset.card_insert_le b M
      omega
    -- `Good` common neighbours: each yields a distinct colour of `N(y) \ N[x]`
    set Good := cn.filter (fun z => ∃ s, G.Adj x s ∧ G.Adj y s ∧ s ≠ z ∧ col s ≠ col a ∧
      col s ≠ col b ∧ ¬ G.Adj z s) with hGood
    have hmemGood : ∀ z, z ∈ Good ↔ (G.Adj x z ∧ G.Adj y z) ∧ ∃ s, G.Adj x s ∧ G.Adj y s ∧
        s ≠ z ∧ col s ≠ col a ∧ col s ≠ col b ∧ ¬ G.Adj z s := fun z => by
      rw [hGood, Finset.mem_filter, hmemcn]
    have hGood_le : Good.card ≤ R.card := by
      refine hR_ge Good (hinj.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))) ?_
      intro z hz
      obtain ⟨⟨hxz, hyz⟩, s, hxs, hys, hsz, hsa, hsb, hnzs⟩ := (hmemGood z).mp hz
      have hczs : col z ≠ col s := fun he => hsz (hinj' z s hxz hyz hxs hys he).symm
      obtain ⟨w, hyw, hnxw, hwx, hcw⟩ := hcov (col z) (col s) (h1 z hxz.ne' hyz.ne')
        (h1 s hxs.ne' hys.ne') hczs (by
          intro z' hxz' hyz' hcz' s' hxs' hs'y hcs'
          have hz'z : z' = z := hinj' z' z hxz' hyz' hxz hyz hcz'
          have hs's : s' = s := by
            rcases hsplit s' hxs' hs'y with hys' | rfl | rfl
            · exact hinj' s' s hxs' hys' hxs hys hcs'
            · exact absurd hcs'.symm hsa
            · exact absurd hcs'.symm hsb
          rw [hz'z, hs's]; exact hnzs)
      exact ⟨w, (hmemR w).mpr ⟨hyw, hnxw, hwx⟩, hcw⟩
    -- `T` = non-isolated common neighbours other than `va, vb`
    set T := M.filter (fun z => z ≠ va ∧ z ≠ vb) with hT
    have hmemT : ∀ z, z ∈ T ↔ ((G.Adj x z ∧ G.Adj y z) ∧ (non z).Nonempty) ∧ z ≠ va ∧ z ≠ vb :=
      fun z => by rw [hT, Finset.mem_filter, hmemM]
    have hT3 : M.card ≤ T.card + 2 := by
      have hsub : M ⊆ insert va (insert vb T) := by
        intro z hz
        by_cases h1' : z = va
        · exact Finset.mem_insert.mpr (Or.inl h1')
        by_cases h2' : z = vb
        · exact Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl h2'))
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          ((hmemT z).mpr ⟨(hmemM z).mp hz, h1', h2'⟩))
      have h := Finset.card_le_card hsub
      have e1 := Finset.card_insert_le va (insert vb T)
      have e2 := Finset.card_insert_le vb T
      omega
    have hz_ab : ∀ z, G.Adj x z → G.Adj y z → z ≠ va → z ≠ vb → G.Adj a z ∧ G.Adj b z :=
      fun z hxz hyz hzva hzvb =>
        ⟨hall_a z hxz (fun h => ha.2.2 (h ▸ hyz)) hyz.ne' hzva,
         hall_b z hxz (fun h => hb.2.2 (h ▸ hyz)) hyz.ne' hzvb⟩
    have hnon_cn : ∀ z, G.Adj y z → G.Adj a z → G.Adj b z → ∀ s ∈ non z, G.Adj y s := by
      intro z hyz haz hbz s hs
      obtain ⟨hxs, hsz, hnzs⟩ := (hnon z s).mp hs
      have hsy : s ≠ y := fun h => hnzs (h ▸ hyz.symm)
      rcases hsplit s hxs hsy with h | rfl | rfl
      · exact h
      · exact absurd haz.symm hnzs
      · exact absurd hbz.symm hnzs
    have hcol_ne_a : ∀ s, G.Adj x s → G.Adj y s → s ≠ va → col s ≠ col a := fun s hxs hys hsva he =>
      hsva (hinj' s va hxs hys hxva hyva (he.trans hcva.symm))
    have hcol_ne_b : ∀ s, G.Adj x s → G.Adj y s → s ≠ vb → col s ≠ col b := fun s hxs hys hsvb he =>
      hsvb (hinj' s vb hxs hys hxvb hyvb (he.trans hcvb.symm))
    have hGood4 : 4 ≤ Good.card := by
      by_cases hvab : G.Adj va vb
      · -- Case B: `va ∈ Good`, `vb ∈ Good`, at most one bad vertex in `T`
        have hab_va : G.Adj b va := hall_b va hxva hva_b hya_ne.symm hva_vb
        have hab_vb : G.Adj a vb := hall_a vb hxvb hvb_a hyb_ne.symm hva_vb.symm
        have hgood_v : ∀ v v' e, G.Adj x v → G.Adj y v → G.Adj x e → e ≠ v → ¬ G.Adj v e →
            G.Adj v v' → (∀ t, t ∈ non v → t ≠ e → t ≠ y ∧ t ≠ v' ∧ (t = a ∨ t = b → False)) →
            (∀ t, G.Adj x t → G.Adj y t → t ≠ v → t ≠ v' → col t ≠ col a ∧ col t ≠ col b) →
            v ∈ Good := by
          intro v v' e hxv hyv hxe hev hnve hvv' hprop hcolp
          have hc2 := hcard2 v hxv ⟨e, (hnon v e).mpr ⟨hxe, hev, hnve⟩⟩
          obtain ⟨t, ht, hte⟩ := Finset.exists_mem_ne (by omega : 1 < (non v).card) e
          obtain ⟨hxt, htv, hnvt⟩ := (hnon v t).mp ht
          obtain ⟨hty, htv', htab⟩ := hprop t ht hte
          have hyt : G.Adj y t := by
            rcases hsplit t hxt hty with h | h | h
            · exact h
            · exact absurd (Or.inl h) htab
            · exact absurd (Or.inr h) htab
          obtain ⟨hca', hcb'⟩ := hcolp t hxt hyt htv htv'
          exact (hmemGood v).mpr ⟨⟨hxv, hyv⟩, t, hxt, hyt, htv, hca', hcb', hnvt⟩
        have hva_good : va ∈ Good := by
          refine hgood_v va vb a hxva hyva hxa hva_a.symm (fun h => hnava h.symm) hvab ?_ ?_
          · intro t ht hta
            obtain ⟨hxt, htv, hnvt⟩ := (hnon va t).mp ht
            refine ⟨fun h => hnvt (h ▸ hyva.symm), fun h => hnvt (h ▸ hvab), ?_⟩
            rintro (h | h)
            · exact hta h
            · exact hnvt (h ▸ hab_va.symm)
          · intro t hxt hyt htva htvb
            exact ⟨hcol_ne_a t hxt hyt htva, hcol_ne_b t hxt hyt htvb⟩
        have hvb_good : vb ∈ Good := by
          refine hgood_v vb va b hxvb hyvb hxb hvb_b.symm (fun h => hnbvb h.symm) hvab.symm ?_ ?_
          · intro t ht htb
            obtain ⟨hxt, htv, hnvt⟩ := (hnon vb t).mp ht
            refine ⟨fun h => hnvt (h ▸ hyvb.symm), fun h => hnvt (h ▸ hvab.symm), ?_⟩
            rintro (h | h)
            · exact hnvt (h ▸ hab_vb.symm)
            · exact htb h
          · intro t hxt hyt htvb htva
            exact ⟨hcol_ne_a t hxt hyt htva, hcol_ne_b t hxt hyt htvb⟩
        have hbadT : T.filter (fun z => z ∉ Good) ⊆ (non va).erase a := by
          intro z hz
          obtain ⟨hzT, hzG⟩ := Finset.mem_filter.mp hz
          obtain ⟨⟨⟨hxz, hyz⟩, hne⟩, hzva, hzvb⟩ := (hmemT z).mp hzT
          obtain ⟨haz, hbz⟩ := hz_ab z hxz hyz hzva hzvb
          have hc2 := hcard2 z hxz hne
          have hall_nz : ∀ s ∈ non z, s = va ∨ s = vb := by
            intro s hs
            by_contra hno
            push Not at hno
            obtain ⟨hxs, hsz, hnzs⟩ := (hnon z s).mp hs
            have hys := hnon_cn z hyz haz hbz s hs
            exact hzG ((hmemGood z).mpr ⟨⟨hxz, hyz⟩, s, hxs, hys, hsz,
              hcol_ne_a s hxs hys hno.1, hcol_ne_b s hxs hys hno.2, hnzs⟩)
          have hva_nz : va ∈ non z := by
            by_contra hvn
            have hsub : non z ⊆ {vb} := by
              intro s hs
              rcases hall_nz s hs with h | h
              · exact absurd (h ▸ hs) hvn
              · exact Finset.mem_singleton.mpr h
            have := Finset.card_le_card hsub
            rw [Finset.card_singleton] at this
            omega
          obtain ⟨_, _, hnzva⟩ := (hnon z va).mp hva_nz
          exact Finset.mem_erase.mpr ⟨fun h => ha.2.2 (h ▸ hyz),
            (hnon va z).mpr ⟨hxz, hzva, fun h => hnzva h.symm⟩⟩
        have hbad_le : (T.filter (fun z => z ∉ Good)).card ≤ 1 := by
          have := Finset.card_le_card hbadT
          rw [Finset.card_erase_of_mem ((hnon va a).mpr ⟨hxa, hva_a.symm, fun h => hnava h.symm⟩)] at this
          have := hle2 va hxva
          omega
        have hsub : insert va (insert vb (T.filter (fun z => z ∈ Good))) ⊆ Good := by
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz
          · exact hva_good
          rcases Finset.mem_insert.mp hz with rfl | hz
          · exact hvb_good
          exact (Finset.mem_filter.mp hz).2
        have hvaT : va ∉ insert vb (T.filter (fun z => z ∈ Good)) := by
          intro h
          rcases Finset.mem_insert.mp h with h | h
          · exact hva_vb h
          · exact ((hmemT va).mp (Finset.mem_filter.mp h).1).2.1 rfl
        have hvbT : vb ∉ T.filter (fun z => z ∈ Good) := fun h =>
          ((hmemT vb).mp (Finset.mem_filter.mp h).1).2.2 rfl
        have hc := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hvaT, Finset.card_insert_of_notMem hvbT] at hc
        have hsplitT := Finset.card_filter_add_card_filter_not (s := T) (fun z => z ∈ Good)
        omega
      · -- Case A: `va ≁ vb`; then `T ⊆ Good` and `|T| ≥ 4`
        have hall_va : ∀ s, G.Adj x s → s ≠ va → s ≠ a → s ≠ vb → G.Adj va s := by
          intro s hxs hsva hsa hsvb
          by_contra hvs
          have h3 := three_le_card ((hnon va a).mpr ⟨hxa, hva_a.symm, fun h => hnava h.symm⟩)
            ((hnon va vb).mpr ⟨hxvb, hva_vb.symm, hvab⟩) ((hnon va s).mpr ⟨hxs, hsva, hvs⟩)
            hvb_a.symm (fun h => hsa h.symm) (fun h => hsvb h.symm)
          have := hle2 va hxva; omega
        have hall_vb : ∀ s, G.Adj x s → s ≠ vb → s ≠ b → s ≠ va → G.Adj vb s := by
          intro s hxs hsvb hsb hsva
          by_contra hvs
          have h3 := three_le_card ((hnon vb b).mpr ⟨hxb, hvb_b.symm, fun h => hnbvb h.symm⟩)
            ((hnon vb va).mpr ⟨hxva, hva_vb, fun h => hvab h.symm⟩) ((hnon vb s).mpr ⟨hxs, hsvb, hvs⟩)
            hva_b.symm (fun h => hsb h.symm) (fun h => hsva h.symm)
          have := hle2 vb hxvb; omega
        -- non-neighbours of a vertex of `T` lie in `T`
        have hnonT : ∀ z ∈ T, ∀ s ∈ non z, s ∈ T := by
          intro z hz s hs
          obtain ⟨⟨⟨hxz, hyz⟩, _⟩, hzva, hzvb⟩ := (hmemT z).mp hz
          obtain ⟨haz, hbz⟩ := hz_ab z hxz hyz hzva hzvb
          obtain ⟨hxs, hsz, hnzs⟩ := (hnon z s).mp hs
          have hys := hnon_cn z hyz haz hbz s hs
          have hsva : s ≠ va := fun h => hnzs (h ▸ (hall_va z hxz hzva
            (fun h' => ha.2.2 (h' ▸ hyz)) hzvb).symm)
          have hsvb : s ≠ vb := fun h => hnzs (h ▸ (hall_vb z hxz hzvb
            (fun h' => hb.2.2 (h' ▸ hyz)) hzva).symm)
          exact (hmemT s).mpr ⟨⟨⟨hxs, hys⟩, ⟨z, (hnon s z).mpr ⟨hxz, hsz.symm, fun h => hnzs h.symm⟩⟩⟩,
            hsva, hsvb⟩
        have hTGood : T ⊆ Good := by
          intro z hz
          obtain ⟨⟨⟨hxz, hyz⟩, hne⟩, hzva, hzvb⟩ := (hmemT z).mp hz
          obtain ⟨s, hs⟩ := hne
          obtain ⟨hxs, hsz, hnzs⟩ := (hnon z s).mp hs
          obtain ⟨⟨⟨_, hys⟩, _⟩, hsva, hsvb⟩ := (hmemT s).mp (hnonT z hz s hs)
          exact (hmemGood z).mpr ⟨⟨hxz, hyz⟩, s, hxs, hys, hsz, hcol_ne_a s hxs hys hsva,
            hcol_ne_b s hxs hys hsvb, hnzs⟩
        have hT4 : 4 ≤ T.card := by
          by_contra hlt
          have hT3' : T.card = 3 := by omega
          obtain ⟨p, q, r, hpq, hpr, hqr, hTeq⟩ := Finset.card_eq_three.mp hT3'
          have hpT : p ∈ T := by rw [hTeq]; simp
          have hqT : q ∈ T := by rw [hTeq]; simp
          have hrT : r ∈ T := by rw [hTeq]; simp
          have hfull : ∀ z ∈ T, non z = T.erase z := by
            intro z hz
            have hsub : non z ⊆ T.erase z := fun s hs =>
              Finset.mem_erase.mpr ⟨((hnon z s).mp hs).2.1, hnonT z hz s hs⟩
            obtain ⟨⟨⟨hxz, _⟩, hne⟩, _, _⟩ := (hmemT z).mp hz
            refine Finset.eq_of_subset_of_card_le hsub ?_
            rw [Finset.card_erase_of_mem hz, hT3', hcard2 z hxz hne]
          have hq_np : q ∈ non p := by rw [hfull p hpT]; exact Finset.mem_erase.mpr ⟨hpq.symm, hqT⟩
          have hr_np : r ∈ non p := by rw [hfull p hpT]; exact Finset.mem_erase.mpr ⟨hpr.symm, hrT⟩
          have hr_nq : r ∈ non q := by rw [hfull q hqT]; exact Finset.mem_erase.mpr ⟨hqr.symm, hrT⟩
          exact htriple p q r ((hmemT p).mp hpT).1.1.1 ((hmemT q).mp hqT).1.1.1 ((hmemT r).mp hrT).1.1.1
            hpq hpr hqr ((hnon p q).mp hq_np).2.2 ((hnon p r).mp hr_np).2.2 ((hnon q r).mp hr_nq).2.2
        exact hT4.trans (Finset.card_le_card hTGood)
    omega

/-! ## Part 5 — Corollaries -/

/-- **Corollary 1 (`dc_no_adj_deg_kp1_kp2`)**: no degree-`(k + 1)` non-apex vertex is adjacent to a
vertex of degree `k + 1` or `k + 2` (all `k ≥ 4`, all `n`). -/
theorem dc_no_adj_deg_kp1_kp2 {n k : ℕ} (hk : 4 ≤ k) (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (k - 1))
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable (k - 2))
    (hno_iso : ∀ v : Fin n, ∃ w : Fin n, G.Adj v w)
    {x y : Fin n} (hxy : G.Adj x y)
    (hdx : (Finset.univ.filter (fun z : Fin n => G.Adj x z)).card = k + 1)
    (hnon_apex : ∃ b : Fin n, b ≠ x ∧ ¬ G.Adj x b)
    (hdy : (Finset.univ.filter (fun z : Fin n => G.Adj y z)).card = k + 1 ∨
      (Finset.univ.filter (fun z : Fin n => G.Adj y z)).card = k + 2) : False := by
  have := dc_deg_kp1_nbr_deg_ge_kp3 hk G hnot hdbl hno_iso hxy hdx hnon_apex
  omega

/-- **Corollary 2 (`dc_k8_claw_free_is_10_regular`, Rolek–Song 2017 Claim 1)**: an `8`-chromatic
double-critical graph without isolated vertices, with no apex vertex and all degrees in `{9, 10}`
(exactly the output of `dc_k8_claw_free_no_apex_and_deg_9_10` for claw-free `K_8`-free graphs), is
**`10`-regular**. -/
theorem dc_k8_claw_free_is_10_regular {n : ℕ} (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable 7)
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable 6)
    (hno_iso : ∀ v : Fin n, ∃ w : Fin n, G.Adj v w)
    (hno_apex : ∀ u : Fin n, ∃ b : Fin n, b ≠ u ∧ ¬ G.Adj u b)
    (hdeg : ∀ u : Fin n, (Finset.univ.filter (fun v : Fin n => G.Adj u v)).card = 9 ∨
      (Finset.univ.filter (fun v : Fin n => G.Adj u v)).card = 10) :
    ∀ u : Fin n, (Finset.univ.filter (fun v : Fin n => G.Adj u v)).card = 10 := by
  intro u
  rcases hdeg u with h9 | h10
  · exfalso
    obtain ⟨y, huy⟩ := hno_iso u
    have h := dc_deg_kp1_nbr_deg_ge_kp3 (k := 8) (by omega) G hnot hdbl hno_iso huy h9 (hno_apex u)
    rcases hdeg y with h | h <;> omega
  · exact h10


/-! ## Part 6 — Local lemmas for `10`-regular claw-free `8`-chromatic double-critical graphs -/

lemma four_le_card {α : Type*} [DecidableEq α] {s : Finset α} {p1 p2 p3 p4 : α}
    (h1 : p1 ∈ s) (h2 : p2 ∈ s) (h3 : p3 ∈ s) (h4 : p4 ∈ s) (h12 : p1 ≠ p2) (h13 : p1 ≠ p3)
    (h14 : p1 ≠ p4) (h23 : p2 ≠ p3) (h24 : p2 ≠ p4) (h34 : p3 ≠ p4) : 4 ≤ s.card := by
  have hsub : ({p1, p2, p3, p4} : Finset α) ⊆ s := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> assumption
  have hcard : ({p1, p2, p3, p4} : Finset α).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [h12, h13, h14]),
      Finset.card_insert_of_notMem (by simp [h23, h24]), Finset.card_pair h34]
  rw [← hcard]; exact Finset.card_le_card hsub

/-- `N(u) = {z} ⊔ (N(u) ∩ N(z)) ⊔ (N(u) \ N[z])` for an edge `uz`. -/
lemma card_cn_add_non {n : ℕ} (G : SimpleGraph (Fin n)) {u z : Fin n} (huz : G.Adj u z) :
    (Finset.univ.filter (fun s : Fin n => G.Adj u s ∧ G.Adj z s)).card +
      (Finset.univ.filter (fun s : Fin n => G.Adj u s ∧ s ≠ z ∧ ¬ G.Adj z s)).card + 1 =
    (Finset.univ.filter (fun v : Fin n => G.Adj u v)).card := by
  have hdisj : Disjoint (Finset.univ.filter (fun s : Fin n => G.Adj u s ∧ G.Adj z s))
      (Finset.univ.filter (fun s : Fin n => G.Adj u s ∧ s ≠ z ∧ ¬ G.Adj z s)) := by
    rw [Finset.disjoint_left]
    intro s h1 h2
    exact (Finset.mem_filter.mp h2).2.2.2 (Finset.mem_filter.mp h1).2.2
  have hz : z ∉ Finset.univ.filter (fun s : Fin n => G.Adj u s ∧ G.Adj z s) ∪
      Finset.univ.filter (fun s : Fin n => G.Adj u s ∧ s ≠ z ∧ ¬ G.Adj z s) := by
    intro h
    rcases Finset.mem_union.mp h with h | h
    · exact G.loopless.irrefl z (Finset.mem_filter.mp h).2.2
    · exact (Finset.mem_filter.mp h).2.2.1 rfl
  have heq : insert z (Finset.univ.filter (fun s : Fin n => G.Adj u s ∧ G.Adj z s) ∪
      Finset.univ.filter (fun s : Fin n => G.Adj u s ∧ s ≠ z ∧ ¬ G.Adj z s)) =
      Finset.univ.filter (fun v : Fin n => G.Adj u v) := by
    ext s
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (h | ⟨h, _⟩ | ⟨h, _⟩)
      · rw [h]; exact huz
      · exact h
      · exact h
    · intro hus
      by_cases hsz : s = z
      · exact Or.inl hsz
      · by_cases hzs : G.Adj z s
        · exact Or.inr (Or.inl ⟨hus, hzs⟩)
        · exact Or.inr (Or.inr ⟨hus, hsz, hzs⟩)
  rw [← heq, Finset.card_insert_of_notMem hz, Finset.card_union_of_disjoint hdisj]

/-- `1 + |N(x) ∩ N(y)| + |N(y) \ N[x]| ≤ deg(y)`. -/
lemma card_R_le {n : ℕ} (G : SimpleGraph (Fin n)) {x y : Fin n} (hxy : G.Adj x y) :
    1 + (Finset.univ.filter (fun z : Fin n => G.Adj x z ∧ G.Adj y z)).card +
      (Finset.univ.filter (fun w : Fin n => G.Adj y w ∧ ¬ G.Adj x w ∧ w ≠ x)).card ≤
    (Finset.univ.filter (fun z : Fin n => G.Adj y z)).card := by
  have hdisj : Disjoint (Finset.univ.filter (fun z : Fin n => G.Adj x z ∧ G.Adj y z))
      (Finset.univ.filter (fun w : Fin n => G.Adj y w ∧ ¬ G.Adj x w ∧ w ≠ x)) := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    exact (Finset.mem_filter.mp hz2).2.2.1 (Finset.mem_filter.mp hz1).2.1
  have hxnot : x ∉ Finset.univ.filter (fun z : Fin n => G.Adj x z ∧ G.Adj y z) ∪
      Finset.univ.filter (fun w : Fin n => G.Adj y w ∧ ¬ G.Adj x w ∧ w ≠ x) := by
    intro h
    rcases Finset.mem_union.mp h with h | h
    · exact G.loopless.irrefl x (Finset.mem_filter.mp h).2.1
    · exact (Finset.mem_filter.mp h).2.2.2 rfl
  have hsub : insert x (Finset.univ.filter (fun z : Fin n => G.Adj x z ∧ G.Adj y z) ∪
      Finset.univ.filter (fun w : Fin n => G.Adj y w ∧ ¬ G.Adj x w ∧ w ≠ x)) ⊆
      Finset.univ.filter (fun z : Fin n => G.Adj y z) := by
    intro z hz
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases Finset.mem_insert.mp hz with h | h
    · rw [h]; exact hxy.symm
    · rcases Finset.mem_union.mp h with h | h
      · exact (Finset.mem_filter.mp h).2.2
      · exact (Finset.mem_filter.mp h).2.1
  have := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hxnot, Finset.card_union_of_disjoint hdisj] at this
  omega

/-- In a `10`-regular `8`-chromatic double-critical graph every vertex `z ∈ N(u)` has at most `3`
non-neighbours in `N(u)`. -/
lemma non_le_three {n : ℕ} (G : SimpleGraph (Fin n)) (hnot : ¬ G.Colorable 7)
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable 6)
    (hreg : ∀ u : Fin n, (Finset.univ.filter (fun v : Fin n => G.Adj u v)).card = 10)
    {u z : Fin n} (huz : G.Adj u z) :
    (Finset.univ.filter (fun s : Fin n => G.Adj u s ∧ s ≠ z ∧ ¬ G.Adj z s)).card ≤ 3 := by
  have h1 := card_cn_add_non G huz
  have h2 := common_nbrs_ge (k := 8) (by norm_num) G hnot hdbl huz
  rw [hreg u] at h1
  omega

/-- Claw-freeness: no independent triple inside a neighbourhood. -/
lemma no_indep_triple {n : ℕ} (G : SimpleGraph (Fin n))
    (hclaw : ∀ u a b c : Fin n, G.Adj u a → G.Adj u b → G.Adj u c →
      a ≠ b → b ≠ c → a ≠ c → G.Adj a b ∨ G.Adj b c ∨ G.Adj a c)
    {x p q r : Fin n} (hp : G.Adj x p) (hq : G.Adj x q) (hr : G.Adj x r)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (npq : ¬ G.Adj p q) (npr : ¬ G.Adj p r) (nqr : ¬ G.Adj q r) : False := by
  rcases hclaw x p q r hp hq hr hpq hqr hpr with h | h | h
  · exact npq h
  · exact nqr h
  · exact npr h

/-- **Key Lemma (partner colours are never good)**: let `xy` be an edge, `col` a `6`-colouring of
`G - x - y`, `u ∈ N(x) \ N[y]` and `v ∈ N(x) ∩ N(y)` of the same colour. Then for every other colour
`j`, `v` has a neighbour of colour `j` in `N(x) - y`.  (Otherwise Rolek–Song Lemma 2.4(a) gives
`w ∈ N(y) \ N[x]` of colour `col v`; claw-freeness makes `w` non-adjacent to the `≥ 2` common
neighbours of `x, y` seeing both `u` and `v`, so `w` has `4` non-neighbours in `N(y)`.) -/
lemma partner_colour_not_good {n : ℕ} (G : SimpleGraph (Fin n)) (hnot : ¬ G.Colorable 7)
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable 6)
    (hclaw : ∀ u a b c : Fin n, G.Adj u a → G.Adj u b → G.Adj u c →
      a ≠ b → b ≠ c → a ≠ c → G.Adj a b ∨ G.Adj b c ∨ G.Adj a c)
    (hreg : ∀ u : Fin n, (Finset.univ.filter (fun v : Fin n => G.Adj u v)).card = 10)
    {x y : Fin n} (hxy : G.Adj x y) (col : Fin n → ℕ)
    (h1 : ∀ z, z ≠ x → z ≠ y → col z < 6)
    (h2 : ∀ z w, z ≠ x → z ≠ y → w ≠ x → w ≠ y → G.Adj z w → col z ≠ col w)
    {u v : Fin n} (hxu : G.Adj x u) (hyu : ¬ G.Adj y u) (huy : u ≠ y)
    (hxv : G.Adj x v) (hyv : G.Adj y v) (hcol : col u = col v)
    (j : ℕ) (hj : j < 6) (hjv : j ≠ col v)
    (hanti : ∀ s, G.Adj x s → s ≠ y → col s = j → ¬ G.Adj v s) : False := by
  have hux : u ≠ x := hxu.ne'
  have hvx : v ≠ x := hxv.ne'
  have hvy : v ≠ y := hyv.ne'
  have huv : u ≠ v := fun h => hyu (by rw [h]; exact hyv)
  have hnuv : ¬ G.Adj u v := fun h => h2 u v hux huy hvx hvy h hcol
  have huniq : ∀ z, G.Adj x z → G.Adj y z → col z = col v → z = v := by
    intro z hxz hyz hcz
    by_contra hzv
    have huz : u ≠ z := fun h => hyu (by rw [h]; exact hyz)
    exact no_indep_triple G hclaw hxu hxv hxz huv huz (fun h => hzv h.symm) hnuv
      (fun h => h2 u z hux huy hxz.ne' hyz.ne' h (hcol.trans hcz.symm))
      (fun h => h2 v z hvx hvy hxz.ne' hyz.ne' h hcz.symm)
  obtain ⟨w, hyw, hnxw, hwx, hcw⟩ := cover_of_anticomplete (k := 8) (by norm_num) G hnot hxy col
    h1 h2 (col v) j (h1 v hvx hvy) hj (fun h => hjv h.symm) (by
      intro z hxz hyz hcz s hxs hsy hcs
      rw [huniq z hxz hyz hcz]
      exact hanti s hxs hsy hcs)
  have hwy : w ≠ y := hyw.ne'
  have hvw : v ≠ w := fun h => hnxw (by rw [← h]; exact hxv)
  have huw : u ≠ w := fun h => hnxw (by rw [← h]; exact hxu)
  have hnvw : ¬ G.Adj v w := fun h => h2 v w hvx hvy hwx hwy h hcw.symm
  have hnuw : ¬ G.Adj u w := fun h => h2 u w hux huy hwx hwy h (hcol.trans hcw.symm)
  have hclawt : ∀ t, G.Adj t v → G.Adj t u → ¬ G.Adj t w := by
    intro t htv htu htw
    rcases hclaw t v u w htv htu htw huv.symm huw hvw with h | h | h
    · exact hnuv h.symm
    · exact hnuw h
    · exact hnvw h
  set cn := Finset.univ.filter (fun s : Fin n => G.Adj x s ∧ G.Adj y s) with hcn
  have hcn6 : 6 ≤ cn.card := by
    have := common_nbrs_ge (k := 8) (by norm_num) G hnot hdbl hxy
    rw [← hcn] at this; omega
  set nonv := Finset.univ.filter (fun s : Fin n => G.Adj x s ∧ s ≠ v ∧ ¬ G.Adj v s) with hnonv
  set nonu := Finset.univ.filter (fun s : Fin n => G.Adj x s ∧ s ≠ u ∧ ¬ G.Adj u s) with hnonu
  have hnv3 : nonv.card ≤ 3 := non_le_three G hnot hdbl hreg hxv
  have hnu3 : nonu.card ≤ 3 := non_le_three G hnot hdbl hreg hxu
  have hu_nv : u ∈ nonv :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxu, huv, fun h => hnuv h.symm⟩
  have hy_nu : y ∈ nonu :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy, huy.symm, fun h => hyu h.symm⟩
  have hv_nu : v ∈ nonu.erase y :=
    Finset.mem_erase.mpr ⟨hvy, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxv, huv.symm, hnuv⟩⟩
  have hBad : cn.filter (fun t => ¬ (t ≠ v ∧ G.Adj v t ∧ G.Adj u t)) ⊆
      insert v (nonv.erase u ∪ (nonu.erase y).erase v) := by
    intro t ht
    obtain ⟨htcn, hbad⟩ := Finset.mem_filter.mp ht
    obtain ⟨_, hxt, hyt⟩ := Finset.mem_filter.mp htcn
    by_cases htv : t = v
    · exact Finset.mem_insert.mpr (Or.inl htv)
    refine Finset.mem_insert_of_mem (Finset.mem_union.mpr ?_)
    have htu : t ≠ u := fun h => hyu (by rw [← h]; exact hyt)
    by_cases hvt : G.Adj v t
    · have hut : ¬ G.Adj u t := fun h => hbad ⟨htv, hvt, h⟩
      refine Or.inr (Finset.mem_erase.mpr ⟨htv, Finset.mem_erase.mpr ⟨hyt.ne', ?_⟩⟩)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxt, htu, hut⟩
    · refine Or.inl (Finset.mem_erase.mpr ⟨htu, ?_⟩)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxt, htv, hvt⟩
  have hcardBad : (cn.filter (fun t => ¬ (t ≠ v ∧ G.Adj v t ∧ G.Adj u t))).card ≤ 4 := by
    have h := Finset.card_le_card hBad
    have e1 := Finset.card_insert_le v (nonv.erase u ∪ (nonu.erase y).erase v)
    have e2 := Finset.card_union_le (nonv.erase u) ((nonu.erase y).erase v)
    have e3 := Finset.card_erase_of_mem hu_nv
    have e4 := Finset.card_erase_of_mem hv_nu
    have e5 := Finset.card_erase_of_mem hy_nu
    omega
  have hsplit : (cn.filter (fun t => t ≠ v ∧ G.Adj v t ∧ G.Adj u t)).card +
      (cn.filter (fun t => ¬ (t ≠ v ∧ G.Adj v t ∧ G.Adj u t))).card = cn.card :=
    Finset.card_filter_add_card_filter_not _
  obtain ⟨t1, ht1, t2, ht2, ht12⟩ := Finset.one_lt_card.mp
    (show 1 < (cn.filter (fun t => t ≠ v ∧ G.Adj v t ∧ G.Adj u t)).card by omega)
  obtain ⟨ht1cn, ht1v, hvt1, hut1⟩ := Finset.mem_filter.mp ht1
  obtain ⟨ht2cn, ht2v, hvt2, hut2⟩ := Finset.mem_filter.mp ht2
  obtain ⟨_, hxt1, hyt1⟩ := Finset.mem_filter.mp ht1cn
  obtain ⟨_, hxt2, hyt2⟩ := Finset.mem_filter.mp ht2cn
  have hw3 := non_le_three G hnot hdbl hreg hyw
  have h4 := four_le_card
    (s := Finset.univ.filter (fun s : Fin n => G.Adj y s ∧ s ≠ w ∧ ¬ G.Adj w s))
    (p1 := x) (p2 := v) (p3 := t1) (p4 := t2)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy.symm, hwx.symm, fun h => hnxw h.symm⟩)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyv, hvw, fun h => hnvw h.symm⟩)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyt1, fun h => hnxw (by rw [← h]; exact hxt1),
      fun h => hclawt t1 hvt1.symm hut1.symm h.symm⟩)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyt2, fun h => hnxw (by rw [← h]; exact hxt2),
      fun h => hclawt t2 hvt2.symm hut2.symm h.symm⟩)
    hxv.ne hxt1.ne hxt2.ne (fun h => ht1v h.symm) (fun h => ht2v h.symm) ht12
  omega

/-- **Structure Lemma (degree-`3` vertices of `H = complement of G[N(x)]`)**: if `y ∈ N(x)` has
exactly `3` non-neighbours in `N(x)` and `col` is a `6`-colouring of `G - x - y`, then `col` is
injective on `W = N(x) ∩ N(y)`, the `3` "partner" vertices `B ⊆ W` (same colour as a vertex of
`A = N(x) \ N[y]`) are **complete** to the `3` remaining vertices `C = W \ B`. -/
lemma struct_deg3 {n : ℕ} (G : SimpleGraph (Fin n)) (hnot : ¬ G.Colorable 7)
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable 6)
    (hclaw : ∀ u a b c : Fin n, G.Adj u a → G.Adj u b → G.Adj u c →
      a ≠ b → b ≠ c → a ≠ c → G.Adj a b ∨ G.Adj b c ∨ G.Adj a c)
    (hreg : ∀ u : Fin n, (Finset.univ.filter (fun v : Fin n => G.Adj u v)).card = 10)
    {x y : Fin n} (hxy : G.Adj x y)
    (h3 : (Finset.univ.filter (fun s : Fin n => G.Adj x s ∧ s ≠ y ∧ ¬ G.Adj y s)).card = 3)
    (col : Fin n → ℕ) (h1 : ∀ z, z ≠ x → z ≠ y → col z < 6)
    (h2 : ∀ z w, z ≠ x → z ≠ y → w ≠ x → w ≠ y → G.Adj z w → col z ≠ col w) :
    (∀ z z', G.Adj x z → G.Adj y z → G.Adj x z' → G.Adj y z' → col z = col z' → z = z') ∧
    (∀ v c, G.Adj x v → G.Adj y v → G.Adj x c → G.Adj y c →
      (∃ a, G.Adj x a ∧ a ≠ y ∧ ¬ G.Adj y a ∧ col a = col v) →
      (¬ ∃ a, G.Adj x a ∧ a ≠ y ∧ ¬ G.Adj y a ∧ col a = col c) → G.Adj v c) ∧
    ((Finset.univ.filter (fun s : Fin n => G.Adj x s ∧ G.Adj y s)).filter
        (fun v => ∃ a, G.Adj x a ∧ a ≠ y ∧ ¬ G.Adj y a ∧ col a = col v)).card = 3 ∧
    ((Finset.univ.filter (fun s : Fin n => G.Adj x s ∧ G.Adj y s)).filter
        (fun v => ¬ ∃ a, G.Adj x a ∧ a ≠ y ∧ ¬ G.Adj y a ∧ col a = col v)).card = 3 := by
  set A := Finset.univ.filter (fun s : Fin n => G.Adj x s ∧ s ≠ y ∧ ¬ G.Adj y s) with hA
  set cn := Finset.univ.filter (fun s : Fin n => G.Adj x s ∧ G.Adj y s) with hcn
  have hmemA : ∀ s, s ∈ A ↔ G.Adj x s ∧ s ≠ y ∧ ¬ G.Adj y s := fun s => by simp [hA]
  have hmemcn : ∀ s, s ∈ cn ↔ G.Adj x s ∧ G.Adj y s := fun s => by simp [hcn]
  have hcn6 : cn.card = 6 := by
    have := card_cn_add_non G hxy
    rw [hreg x, ← hcn, ← hA, h3] at this
    omega
  have hF1 := common_color_nat (k := 8) (by norm_num) G hnot hxy col h1 h2
  have hinj : Set.InjOn col ↑cn := by
    have hrange : Finset.range 6 ⊆ cn.image col := fun i hi => by
      obtain ⟨z, hxz, hyz, hcz⟩ := hF1 i (Finset.mem_range.mp hi)
      exact Finset.mem_image.mpr ⟨z, (hmemcn z).mpr ⟨hxz, hyz⟩, hcz⟩
    have hcard_img : (cn.image col).card = cn.card := by
      refine le_antisymm Finset.card_image_le ?_
      have := Finset.card_le_card hrange
      rw [Finset.card_range] at this
      omega
    exact Finset.card_image_iff.mp hcard_img
  have hinj' : ∀ z z', G.Adj x z → G.Adj y z → G.Adj x z' → G.Adj y z' → col z = col z' →
      z = z' := fun z z' hxz hyz hxz' hyz' he =>
    hinj (Finset.mem_coe.mpr ((hmemcn z).mpr ⟨hxz, hyz⟩))
      (Finset.mem_coe.mpr ((hmemcn z').mpr ⟨hxz', hyz'⟩)) he
  have hBC : ∀ v c, G.Adj x v → G.Adj y v → G.Adj x c → G.Adj y c →
      (∃ a, G.Adj x a ∧ a ≠ y ∧ ¬ G.Adj y a ∧ col a = col v) →
      (¬ ∃ a, G.Adj x a ∧ a ≠ y ∧ ¬ G.Adj y a ∧ col a = col c) → G.Adj v c := by
    intro v c hxv hyv hxc hyc hb hnc
    obtain ⟨a, hxa, hay, hya, hca⟩ := hb
    by_contra hvc
    refine partner_colour_not_good G hnot hdbl hclaw hreg hxy col h1 h2 hxa hya hay hxv hyv hca
      (col c) (h1 c hxc.ne' hyc.ne') (fun h => hnc ⟨a, hxa, hay, hya, hca.trans h.symm⟩) ?_
    intro s hxs hsy hcs
    by_cases hys : G.Adj y s
    · rw [hinj' s c hxs hys hxc hyc hcs]; exact hvc
    · exact absurd ⟨s, hxs, hsy, hys, hcs⟩ hnc
  have hAinj : Set.InjOn col ↑A := by
    intro a ha a' ha' he
    by_contra hne
    have ha1 := (hmemA a).mp (Finset.mem_coe.mp ha)
    have ha2 := (hmemA a').mp (Finset.mem_coe.mp ha')
    have hadj : G.Adj a a' := by
      by_contra h
      exact no_indep_triple G hclaw hxy ha1.1 ha2.1 ha1.2.1.symm ha2.2.1.symm hne ha1.2.2 ha2.2.2 h
    exact h2 a a' ha1.1.ne' ha1.2.1 ha2.1.ne' ha2.2.1 hadj he
  have hBimg : (cn.filter (fun v => ∃ a, G.Adj x a ∧ a ≠ y ∧ ¬ G.Adj y a ∧ col a = col v)).image col
      = A.image col := by
    ext i
    rw [Finset.mem_image, Finset.mem_image]
    constructor
    · rintro ⟨v, hv, rfl⟩
      obtain ⟨_, a, hxa, hay, hya, hca⟩ := Finset.mem_filter.mp hv
      exact ⟨a, (hmemA a).mpr ⟨hxa, hay, hya⟩, hca⟩
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨hxa, hay, hya⟩ := (hmemA a).mp ha
      obtain ⟨z, hxz, hyz, hcz⟩ := hF1 (col a) (h1 a hxa.ne' hay)
      exact ⟨z, Finset.mem_filter.mpr ⟨(hmemcn z).mpr ⟨hxz, hyz⟩, a, hxa, hay, hya, hcz.symm⟩, hcz⟩
  have hB3 : (cn.filter (fun v => ∃ a, G.Adj x a ∧ a ≠ y ∧ ¬ G.Adj y a ∧ col a = col v)).card = 3 := by
    have e1 : ((cn.filter (fun v => ∃ a, G.Adj x a ∧ a ≠ y ∧ ¬ G.Adj y a ∧ col a = col v)).image
        col).card = (cn.filter (fun v => ∃ a, G.Adj x a ∧ a ≠ y ∧ ¬ G.Adj y a ∧ col a = col v)).card :=
      Finset.card_image_of_injOn (hinj.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)))
    have e2 : (A.image col).card = A.card := Finset.card_image_of_injOn hAinj
    rw [hBimg] at e1
    omega
  have hsplit : (cn.filter (fun v => ∃ a, G.Adj x a ∧ a ≠ y ∧ ¬ G.Adj y a ∧ col a = col v)).card +
      (cn.filter (fun v => ¬ ∃ a, G.Adj x a ∧ a ≠ y ∧ ¬ G.Adj y a ∧ col a = col v)).card = cn.card :=
    Finset.card_filter_add_card_filter_not _
  exact ⟨hinj', hBC, hB3, by omega⟩

/-- **No `4`-vertex path of non-edges in `W`**: if `y ∈ N(x)` has exactly `3` non-neighbours in
`N(x)`, then `W = N(x) ∩ N(y)` contains no four distinct vertices `z₁, z₂, z₃, z₄` with
`z₁ ≁ z₂ ≁ z₃ ≁ z₄` (they would all lie in `B` or all in `C`, both of size `3`). -/
lemma no_path4 {n : ℕ} (G : SimpleGraph (Fin n)) (hnot : ¬ G.Colorable 7)
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable 6)
    (hclaw : ∀ u a b c : Fin n, G.Adj u a → G.Adj u b → G.Adj u c →
      a ≠ b → b ≠ c → a ≠ c → G.Adj a b ∨ G.Adj b c ∨ G.Adj a c)
    (hreg : ∀ u : Fin n, (Finset.univ.filter (fun v : Fin n => G.Adj u v)).card = 10)
    {x y : Fin n} (hxy : G.Adj x y)
    (h3 : (Finset.univ.filter (fun s : Fin n => G.Adj x s ∧ s ≠ y ∧ ¬ G.Adj y s)).card = 3)
    {z1 z2 z3 z4 : Fin n}
    (hx1 : G.Adj x z1) (hy1 : G.Adj y z1) (hx2 : G.Adj x z2) (hy2 : G.Adj y z2)
    (hx3 : G.Adj x z3) (hy3 : G.Adj y z3) (hx4 : G.Adj x z4) (hy4 : G.Adj y z4)
    (h12 : z1 ≠ z2) (h13 : z1 ≠ z3) (h14 : z1 ≠ z4) (h23 : z2 ≠ z3) (h24 : z2 ≠ z4) (h34 : z3 ≠ z4)
    (n12 : ¬ G.Adj z1 z2) (n23 : ¬ G.Adj z2 z3) (n34 : ¬ G.Adj z3 z4) : False := by
  obtain ⟨col, h1, h2⟩ := nat_coloring_of_edge (k := 8) G hdbl hxy
  obtain ⟨_, hBC, hB3, hC3⟩ := struct_deg3 G hnot hdbl hclaw hreg hxy h3 col h1 h2
  by_cases hb1 : ∃ a, G.Adj x a ∧ a ≠ y ∧ ¬ G.Adj y a ∧ col a = col z1
  · have hb2 : ∃ a, G.Adj x a ∧ a ≠ y ∧ ¬ G.Adj y a ∧ col a = col z2 := by
      by_contra h; exact n12 (hBC z1 z2 hx1 hy1 hx2 hy2 hb1 h)
    have hb3 : ∃ a, G.Adj x a ∧ a ≠ y ∧ ¬ G.Adj y a ∧ col a = col z3 := by
      by_contra h; exact n23 (hBC z2 z3 hx2 hy2 hx3 hy3 hb2 h)
    have hb4 : ∃ a, G.Adj x a ∧ a ≠ y ∧ ¬ G.Adj y a ∧ col a = col z4 := by
      by_contra h; exact n34 (hBC z3 z4 hx3 hy3 hx4 hy4 hb3 h)
    have := four_le_card (s := (Finset.univ.filter (fun s : Fin n => G.Adj x s ∧ G.Adj y s)).filter
        (fun v => ∃ a, G.Adj x a ∧ a ≠ y ∧ ¬ G.Adj y a ∧ col a = col v))
      (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx1, hy1⟩, hb1⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx2, hy2⟩, hb2⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx3, hy3⟩, hb3⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx4, hy4⟩, hb4⟩) h12 h13 h14 h23 h24 h34
    omega
  · have hb2 : ¬ ∃ a, G.Adj x a ∧ a ≠ y ∧ ¬ G.Adj y a ∧ col a = col z2 := fun h =>
      n12 (hBC z2 z1 hx2 hy2 hx1 hy1 h hb1).symm
    have hb3 : ¬ ∃ a, G.Adj x a ∧ a ≠ y ∧ ¬ G.Adj y a ∧ col a = col z3 := fun h =>
      n23 (hBC z3 z2 hx3 hy3 hx2 hy2 h hb2).symm
    have hb4 : ¬ ∃ a, G.Adj x a ∧ a ≠ y ∧ ¬ G.Adj y a ∧ col a = col z4 := fun h =>
      n34 (hBC z4 z3 hx4 hy4 hx3 hy3 h hb3).symm
    have := four_le_card (s := (Finset.univ.filter (fun s : Fin n => G.Adj x s ∧ G.Adj y s)).filter
        (fun v => ¬ ∃ a, G.Adj x a ∧ a ≠ y ∧ ¬ G.Adj y a ∧ col a = col v))
      (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx1, hy1⟩, hb1⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx2, hy2⟩, hb2⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx3, hy3⟩, hb3⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx4, hy4⟩, hb4⟩) h12 h13 h14 h23 h24 h34
    omega

/-- **Every vertex of `N(x)` has a non-neighbour in `N(x)`** (`x` non-apex, claw-free): colour
`G - b₀ - b₂` for an edge `b₀b₂` of `G - N[x]`; `N(x)` uses `≤ 5` colours with fibres of size `≤ 2`,
so a vertex alone in its fibre forces `|N(x)| ≤ 1 + 2·4 = 9`. -/
lemma non_nonempty {n : ℕ} (G : SimpleGraph (Fin n)) (hnot : ¬ G.Colorable 7)
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable 6)
    (hclaw : ∀ u a b c : Fin n, G.Adj u a → G.Adj u b → G.Adj u c →
      a ≠ b → b ≠ c → a ≠ c → G.Adj a b ∨ G.Adj b c ∨ G.Adj a c)
    (hreg : ∀ u : Fin n, (Finset.univ.filter (fun v : Fin n => G.Adj u v)).card = 10)
    (hno_iso : ∀ v : Fin n, ∃ w : Fin n, G.Adj v w)
    {x : Fin n} (hapex : ∃ b : Fin n, b ≠ x ∧ ¬ G.Adj x b)
    {z : Fin n} (hxz : G.Adj x z) : ∃ s, G.Adj x s ∧ s ≠ z ∧ ¬ G.Adj z s := by
  obtain ⟨b0, hb0x, hnb0⟩ := hapex
  have hedge : ∃ b2, G.Adj b0 b2 ∧ b2 ≠ x ∧ ¬ G.Adj x b2 := by
    by_contra hno
    push Not at hno
    obtain ⟨w, hb0w⟩ := hno_iso b0
    obtain ⟨col0, hc1, hc2⟩ := nat_coloring_of_edge (k := 8) G hdbl hb0w
    have hxw : x ≠ w := fun h => hnb0 (by rw [h]; exact hb0w.symm)
    obtain ⟨z', hb0z, hwz, hcz⟩ := common_color_nat (k := 8) (by norm_num) G hnot hb0w col0 hc1 hc2
      (col0 x) (hc1 x hb0x.symm hxw)
    have hzx : z' ≠ x := fun h => hnb0 (by rw [← h]; exact hb0z.symm)
    exact hc2 x z' hb0x.symm hxw hb0z.ne' hwz.ne' (hno z' hb0z hzx) hcz.symm
  obtain ⟨b2, hb0b2, hb2x, hnb2⟩ := hedge
  obtain ⟨col', hc1', hc2'⟩ := nat_coloring_of_edge (k := 8) G hdbl hb0b2
  by_contra hno
  push Not at hno
  have hdom : ∀ s, G.Adj x s → s ≠ b0 ∧ s ≠ b2 := fun s h =>
    ⟨fun e => hnb0 (by rw [← e]; exact h), fun e => hnb2 (by rw [← e]; exact h)⟩
  set S := (Finset.univ.filter (fun s : Fin n => G.Adj x s)).erase z with hS
  have hmemS : ∀ s, s ∈ S ↔ s ≠ z ∧ G.Adj x s := fun s => by simp [hS]
  have hS9 : S.card = 9 := by
    rw [hS, Finset.card_erase_of_mem (by simp [hxz]), hreg x]
  have hcx := hc1' x hb0x.symm hb2x.symm
  have hcz := hc1' z (hdom z hxz).1 (hdom z hxz).2
  have hczx : col' z ≠ col' x :=
    (hc2' x z hb0x.symm hb2x.symm (hdom z hxz).1 (hdom z hxz).2 hxz).symm
  have himg : S.image col' ⊆ ((Finset.range 6).erase (col' x)).erase (col' z) := by
    intro c hc
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨hsz, hxs⟩ := (hmemS s).mp hs
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, Finset.mem_range.mpr
      (hc1' s (hdom s hxs).1 (hdom s hxs).2)⟩⟩
    · exact (hc2' z s (hdom z hxz).1 (hdom z hxz).2 (hdom s hxs).1 (hdom s hxs).2
        (hno s hxs hsz)).symm
    · exact (hc2' x s hb0x.symm hb2x.symm (hdom s hxs).1 (hdom s hxs).2 hxs).symm
  have himg4 : (S.image col').card ≤ 4 := by
    have := Finset.card_le_card himg
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hczx, Finset.mem_range.mpr (by
      simpa using hcz)⟩), Finset.card_erase_of_mem (Finset.mem_range.mpr (by simpa using hcx)),
      Finset.card_range] at this
    omega
  have hfib : S.card ≤ 2 * (S.image col').card := by
    refine Finset.card_le_mul_card_image S 2 (fun c _ => ?_)
    refine fiber_le_two G S col' (fun p hp q hq hpq => ?_) (fun p hp q hq r hr => ?_) c
    · have hxp := ((hmemS p).mp hp).2
      have hxq := ((hmemS q).mp hq).2
      exact hc2' p q (hdom p hxp).1 (hdom p hxp).2 (hdom q hxq).1 (hdom q hxq).2 hpq
    · intro hpq hpr hqr npq npr nqr
      exact no_indep_triple G hclaw ((hmemS p).mp hp).2 ((hmemS q).mp hq).2 ((hmemS r).mp hr).2
        hpq hpr hqr npq npr nqr
  omega

/-- **Claim 3 (`H` is not `2`-regular)**: in a `10`-regular claw-free `8`-chromatic double-critical
graph, if every vertex of `N(x)` has `≥ 2` non-neighbours in `N(x)`, some has exactly `3`.
(If all have `2`: for `y ∈ N(x)` the `3` "single" colours of `W = N(x) ∩ N(y)` are all good, giving
`3` vertices in `N(y) \ N[x]`, but `|N(y) \ N[x]| ≤ 10 - 1 - 7 = 2`.) -/
lemma exists_non3 {n : ℕ} (G : SimpleGraph (Fin n)) (hnot : ¬ G.Colorable 7)
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable 6)
    (hclaw : ∀ u a b c : Fin n, G.Adj u a → G.Adj u b → G.Adj u c →
      a ≠ b → b ≠ c → a ≠ c → G.Adj a b ∨ G.Adj b c ∨ G.Adj a c)
    (hreg : ∀ u : Fin n, (Finset.univ.filter (fun v : Fin n => G.Adj u v)).card = 10)
    (hno_iso : ∀ v : Fin n, ∃ w : Fin n, G.Adj v w) {x : Fin n}
    (hge2 : ∀ z, G.Adj x z →
      2 ≤ (Finset.univ.filter (fun s : Fin n => G.Adj x s ∧ s ≠ z ∧ ¬ G.Adj z s)).card) :
    ∃ y, G.Adj x y ∧
      (Finset.univ.filter (fun s : Fin n => G.Adj x s ∧ s ≠ y ∧ ¬ G.Adj y s)).card = 3 := by
  by_contra hno
  push Not at hno
  have h2reg : ∀ z, G.Adj x z →
      (Finset.univ.filter (fun s : Fin n => G.Adj x s ∧ s ≠ z ∧ ¬ G.Adj z s)).card = 2 :=
    fun z hxz => by
      have := hge2 z hxz; have := non_le_three G hnot hdbl hreg hxz; have := hno z hxz; omega
  have hnon2 : ∀ z, G.Adj x z → ∀ s1 s2 s3, G.Adj x s1 → s1 ≠ z → ¬ G.Adj z s1 →
      G.Adj x s2 → s2 ≠ z → ¬ G.Adj z s2 → G.Adj x s3 → s3 ≠ z → ¬ G.Adj z s3 →
      s1 ≠ s2 → s1 ≠ s3 → s2 ≠ s3 → False := by
    intro z hxz s1 s2 s3 h11 h12 h13 h21 h22 h23 h31 h32 h33 d12 d13 d23
    have := three_le_card (s := Finset.univ.filter (fun s : Fin n => G.Adj x s ∧ s ≠ z ∧ ¬ G.Adj z s))
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h11, h12, h13⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h21, h22, h23⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h31, h32, h33⟩) d12 d13 d23
    have := h2reg z hxz
    omega
  obtain ⟨y, hxy⟩ := hno_iso x
  obtain ⟨col, h1, h2⟩ := nat_coloring_of_edge (k := 8) G hdbl hxy
  have hF1 := common_color_nat (k := 8) (by norm_num) G hnot hxy col h1 h2
  have hsame3 : ∀ s1 s2 s3, G.Adj x s1 → G.Adj x s2 → G.Adj x s3 → s1 ≠ y → s2 ≠ y → s3 ≠ y →
      s1 ≠ s2 → s1 ≠ s3 → s2 ≠ s3 → col s1 = col s2 → col s2 = col s3 → False := by
    intro s1 s2 s3 g1 g2 g3 hy1 hy2 hy3 d12 d13 d23 e12 e23
    exact no_indep_triple G hclaw g1 g2 g3 d12 d13 d23
      (fun h => h2 s1 s2 g1.ne' hy1 g2.ne' hy2 h e12)
      (fun h => h2 s1 s3 g1.ne' hy1 g3.ne' hy3 h (e12.trans e23))
      (fun h => h2 s2 s3 g2.ne' hy2 g3.ne' hy3 h e23)
  -- `non(y) = {a, b}`
  obtain ⟨a, b, hab_ne, hAeq⟩ := Finset.card_eq_two.mp (h2reg y hxy)
  have hmemA : ∀ s, s ∈ Finset.univ.filter (fun s : Fin n => G.Adj x s ∧ s ≠ y ∧ ¬ G.Adj y s) ↔
      G.Adj x s ∧ s ≠ y ∧ ¬ G.Adj y s := fun s => by simp
  obtain ⟨hxa, hay, hya⟩ := (hmemA a).mp (by rw [hAeq]; simp)
  obtain ⟨hxb, hby, hyb⟩ := (hmemA b).mp (by rw [hAeq]; simp)
  have hAcases : ∀ s, G.Adj x s → s ≠ y → ¬ G.Adj y s → s = a ∨ s = b := by
    intro s hxs hsy hys
    have : s ∈ ({a, b} : Finset (Fin n)) := by rw [← hAeq]; exact (hmemA s).mpr ⟨hxs, hsy, hys⟩
    simpa using this
  have hab : G.Adj a b := by
    by_contra h
    exact no_indep_triple G hclaw hxy hxa hxb hay.symm hby.symm hab_ne hya hyb h
  have hcab : col a ≠ col b := h2 a b hxa.ne' hay hxb.ne' hby hab
  obtain ⟨va, hxva, hyva, hcva⟩ := hF1 (col a) (h1 a hxa.ne' hay)
  obtain ⟨vb, hxvb, hyvb, hcvb⟩ := hF1 (col b) (h1 b hxb.ne' hby)
  have hnava : ¬ G.Adj a va := fun h => h2 a va hxa.ne' hay hxva.ne' hyva.ne' h hcva.symm
  have hnbvb : ¬ G.Adj b vb := fun h => h2 b vb hxb.ne' hby hxvb.ne' hyvb.ne' h hcvb.symm
  have hva_a : va ≠ a := fun h => hya (by rw [← h]; exact hyva)
  have hvb_b : vb ≠ b := fun h => hyb (by rw [← h]; exact hyvb)
  have hva_vb : va ≠ vb := fun h => hcab (by rw [← hcva, ← hcvb, h])
  have hnona : ∀ s, G.Adj x s → s ≠ a → ¬ G.Adj a s → s = y ∨ s = va := by
    intro s hxs hsa has
    by_contra hne
    push Not at hne
    exact hnon2 a hxa y va s hxy hay.symm (fun h => hya h.symm) hxva hva_a hnava hxs hsa has
      hyva.ne (fun h => hne.1 h.symm) (fun h => hne.2 h.symm)
  have hnonb : ∀ s, G.Adj x s → s ≠ b → ¬ G.Adj b s → s = y ∨ s = vb := by
    intro s hxs hsb hbs
    by_contra hne
    push Not at hne
    exact hnon2 b hxb y vb s hxy hby.symm (fun h => hyb h.symm) hxvb hvb_b hnbvb hxs hsb hbs
      hyvb.ne (fun h => hne.1 h.symm) (fun h => hne.2 h.symm)
  -- `W = N(x) ∩ N(y)` has `7` vertices
  set cn := Finset.univ.filter (fun s : Fin n => G.Adj x s ∧ G.Adj y s) with hcn
  have hmemcn : ∀ s, s ∈ cn ↔ G.Adj x s ∧ G.Adj y s := fun s => by simp [hcn]
  have hcn7 : cn.card = 7 := by
    have := card_cn_add_non G hxy
    rw [hreg x, h2reg y hxy, ← hcn] at this
    omega
  -- a repeated colour `col p = col q` inside `W`
  obtain ⟨p, hp, q, hq, hpq, hcpq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (t := Finset.range 6) (show (Finset.range 6).card < cn.card by rw [Finset.card_range, hcn7]; norm_num)
    (f := col) (fun z hz => Finset.mem_range.mpr
      (h1 z ((hmemcn z).mp hz).1.ne' ((hmemcn z).mp hz).2.ne'))
  obtain ⟨hxp, hyp⟩ := (hmemcn p).mp hp
  obtain ⟨hxq, hyq⟩ := (hmemcn q).mp hq
  have hpa : p ≠ a := fun h => hya (by rw [← h]; exact hyp)
  have hqa : q ≠ a := fun h => hya (by rw [← h]; exact hyq)
  have hpb : p ≠ b := fun h => hyb (by rw [← h]; exact hyp)
  have hqb : q ≠ b := fun h => hyb (by rw [← h]; exact hyq)
  have hp_va : p ≠ va := fun h => hsame3 a va q hxa hxva hxq hay hyva.ne' hyq.ne' hva_a.symm
    hqa.symm (fun e => hpq (h.trans e)) hcva.symm (by rw [← h]; exact hcpq)
  have hq_va : q ≠ va := fun h => hsame3 a va p hxa hxva hxp hay hyva.ne' hyp.ne' hva_a.symm
    hpa.symm (fun e => hpq (h.trans e).symm) hcva.symm (by rw [← h]; exact hcpq.symm)
  have hp_vb : p ≠ vb := fun h => hsame3 b vb q hxb hxvb hxq hby hyvb.ne' hyq.ne' hvb_b.symm
    hqb.symm (fun e => hpq (h.trans e)) hcvb.symm (by rw [← h]; exact hcpq)
  have hq_vb : q ≠ vb := fun h => hsame3 b vb p hxb hxvb hxp hby hyvb.ne' hyp.ne' hvb_b.symm
    hpb.symm (fun e => hpq (h.trans e).symm) hcvb.symm (by rw [← h]; exact hcpq.symm)
  -- the three "single" vertices `C = W \ {p, q, va, vb}`
  set C := cn.filter (fun c => c ≠ p ∧ c ≠ q ∧ c ≠ va ∧ c ≠ vb) with hC
  have hmemC : ∀ c, c ∈ C ↔ (G.Adj x c ∧ G.Adj y c) ∧ c ≠ p ∧ c ≠ q ∧ c ≠ va ∧ c ≠ vb :=
    fun c => by rw [hC, Finset.mem_filter, hmemcn]
  have hC3 : C.card = 3 := by
    have hsplit : C.card + (cn.filter (fun c => ¬ (c ≠ p ∧ c ≠ q ∧ c ≠ va ∧ c ≠ vb))).card =
        cn.card := Finset.card_filter_add_card_filter_not _
    have hsub : cn.filter (fun c => ¬ (c ≠ p ∧ c ≠ q ∧ c ≠ va ∧ c ≠ vb)) ⊆ {p, q, va, vb} := by
      intro c hc
      have h := (Finset.mem_filter.mp hc).2
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    have hle := (Finset.card_le_card hsub).trans (Finset.card_le_four)
    have hge := four_le_card (s := cn.filter (fun c => ¬ (c ≠ p ∧ c ≠ q ∧ c ≠ va ∧ c ≠ vb)))
      (Finset.mem_filter.mpr ⟨hp, by tauto⟩) (Finset.mem_filter.mpr ⟨hq, by tauto⟩)
      (Finset.mem_filter.mpr ⟨(hmemcn va).mpr ⟨hxva, hyva⟩, by tauto⟩)
      (Finset.mem_filter.mpr ⟨(hmemcn vb).mpr ⟨hxvb, hyvb⟩, by tauto⟩)
      hpq hp_va hp_vb hq_va hq_vb hva_vb
    omega
  -- colours of `C`
  have hCp : ∀ c ∈ C, col c ≠ col p := fun c hc he => by
    obtain ⟨⟨hxc, hyc⟩, hcp, hcq, _, _⟩ := (hmemC c).mp hc
    exact hsame3 c p q hxc hxp hxq hyc.ne' hyp.ne' hyq.ne' hcp hcq hpq he hcpq
  have hCa : ∀ c ∈ C, col c ≠ col a := fun c hc he => by
    obtain ⟨⟨hxc, hyc⟩, _, _, hcva', _⟩ := (hmemC c).mp hc
    exact hsame3 c va a hxc hxva hxa hyc.ne' hyva.ne' hay hcva'
      (fun h => hya (by rw [← h]; exact hyc)) hva_a (he.trans hcva.symm) hcva
  have hCb : ∀ c ∈ C, col c ≠ col b := fun c hc he => by
    obtain ⟨⟨hxc, hyc⟩, _, _, _, hcvb'⟩ := (hmemC c).mp hc
    exact hsame3 c vb b hxc hxvb hxb hyc.ne' hyvb.ne' hby hcvb'
      (fun h => hyb (by rw [← h]; exact hyc)) hvb_b (he.trans hcvb.symm) hcvb
  have hCinj : Set.InjOn col ↑C := by
    have hrange : Finset.range 6 ⊆ insert (col p) (insert (col a) (insert (col b) (C.image col))) := by
      intro i hi
      obtain ⟨z, hxz, hyz, hcz⟩ := hF1 i (Finset.mem_range.mp hi)
      simp only [Finset.mem_insert, Finset.mem_image]
      by_cases hzC : z ∈ C
      · exact Or.inr (Or.inr (Or.inr ⟨z, hzC, hcz⟩))
      · have : ¬ (z ≠ p ∧ z ≠ q ∧ z ≠ va ∧ z ≠ vb) := fun h =>
          hzC ((hmemC z).mpr ⟨⟨hxz, hyz⟩, h⟩)
        push Not at this
        by_cases h1' : z = p
        · exact Or.inl (by rw [← hcz, h1'])
        by_cases h2' : z = q
        · exact Or.inl (by rw [← hcz, h2', hcpq])
        by_cases h3' : z = va
        · exact Or.inr (Or.inl (by rw [← hcz, h3', hcva]))
        · exact Or.inr (Or.inr (Or.inl (by rw [← hcz, this h1' h2' h3', hcvb])))
    have hcardR := Finset.card_le_card hrange
    rw [Finset.card_range] at hcardR
    have e1 := Finset.card_insert_le (col p) (insert (col a) (insert (col b) (C.image col)))
    have e2 := Finset.card_insert_le (col a) (insert (col b) (C.image col))
    have e3 := Finset.card_insert_le (col b) (C.image col)
    have e4 : (C.image col).card ≤ C.card := Finset.card_image_le
    exact Finset.card_image_iff.mp (by omega)
  -- singles: the only vertex of `N(x) - y` with colour `col c` is `c`
  have hsing : ∀ c ∈ C, ∀ s, G.Adj x s → s ≠ y → col s = col c → s = c := by
    intro c hc s hxs hsy hcs
    by_cases hys : G.Adj y s
    · by_cases hsC : s ∈ C
      · exact hCinj (Finset.mem_coe.mpr hsC) (Finset.mem_coe.mpr hc) hcs
      · have : ¬ (s ≠ p ∧ s ≠ q ∧ s ≠ va ∧ s ≠ vb) := fun h =>
          hsC ((hmemC s).mpr ⟨⟨hxs, hys⟩, h⟩)
        push Not at this
        exfalso
        by_cases h1' : s = p
        · exact hCp c hc (by rw [← hcs, h1'])
        by_cases h2' : s = q
        · exact hCp c hc (by rw [← hcs, h2', hcpq])
        by_cases h3' : s = va
        · exact hCa c hc (by rw [← hcs, h3', hcva])
        · exact hCb c hc (by rw [← hcs, this h1' h2' h3', hcvb])
    · exfalso
      rcases hAcases s hxs hsy hys with rfl | rfl
      · exact hCa c hc hcs.symm
      · exact hCb c hc hcs.symm
  -- `va, vb, a, b` are complete to `C`
  have hvaC : ∀ c ∈ C, G.Adj va c := by
    intro c hc
    by_contra hvc
    obtain ⟨⟨hxc, hyc⟩, _, _, _, _⟩ := (hmemC c).mp hc
    refine partner_colour_not_good G hnot hdbl hclaw hreg hxy col h1 h2 hxa hya hay hxva hyva
      hcva.symm (col c) (h1 c hxc.ne' hyc.ne') (fun h => hCa c hc (h.trans hcva)) ?_
    intro s hxs hsy hcs
    rw [hsing c hc s hxs hsy hcs]; exact hvc
  have hvbC : ∀ c ∈ C, G.Adj vb c := by
    intro c hc
    by_contra hvc
    obtain ⟨⟨hxc, hyc⟩, _, _, _, _⟩ := (hmemC c).mp hc
    refine partner_colour_not_good G hnot hdbl hclaw hreg hxy col h1 h2 hxb hyb hby hxvb hyvb
      hcvb.symm (col c) (h1 c hxc.ne' hyc.ne') (fun h => hCb c hc (h.trans hcvb)) ?_
    intro s hxs hsy hcs
    rw [hsing c hc s hxs hsy hcs]; exact hvc
  have haC : ∀ c ∈ C, G.Adj a c := by
    intro c hc
    by_contra hac
    obtain ⟨⟨hxc, hyc⟩, _, _, hcva', _⟩ := (hmemC c).mp hc
    rcases hnona c hxc (fun h => hya (by rw [← h]; exact hyc)) hac with h | h
    · exact hyc.ne' h
    · exact hcva' h
  have hbC : ∀ c ∈ C, G.Adj b c := by
    intro c hc
    by_contra hbc
    obtain ⟨⟨hxc, hyc⟩, _, _, _, hcvb'⟩ := (hmemC c).mp hc
    rcases hnonb c hxc (fun h => hyb (by rw [← h]; exact hyc)) hbc with h | h
    · exact hyc.ne' h
    · exact hcvb' h
  -- every `c ∈ C` has a non-neighbour in `C`
  have hCnon : ∀ c ∈ C, ∃ c' ∈ C, c' ≠ c ∧ ¬ G.Adj c c' := by
    intro c hc
    by_contra hno'
    push Not at hno'
    obtain ⟨⟨hxc, hyc⟩, hcp, hcq, hcva', hcvb'⟩ := (hmemC c).mp hc
    have hpq_only : ∀ s, G.Adj x s → s ≠ c → ¬ G.Adj c s → s = p ∨ s = q := by
      intro s hxs hsc hcs
      have hsy : s ≠ y := fun h => hcs (by rw [h]; exact hyc.symm)
      have hys : G.Adj y s := by
        by_contra hys
        rcases hAcases s hxs hsy hys with rfl | rfl
        · exact hcs (haC c hc).symm
        · exact hcs (hbC c hc).symm
      by_contra hpq'
      push Not at hpq'
      have hsva : s ≠ va := fun h => hcs (by rw [h]; exact (hvaC c hc).symm)
      have hsvb : s ≠ vb := fun h => hcs (by rw [h]; exact (hvbC c hc).symm)
      exact hcs (hno' s ((hmemC s).mpr ⟨⟨hxs, hys⟩, hpq'.1, hpq'.2, hsva, hsvb⟩) hsc)
    obtain ⟨s1, hs1, s2, hs2, hs12⟩ := Finset.one_lt_card.mp
      (show 1 < (Finset.univ.filter (fun s : Fin n => G.Adj x s ∧ s ≠ c ∧ ¬ G.Adj c s)).card by
        rw [h2reg c hxc]; norm_num)
    obtain ⟨_, hx1, hs1c, hcs1⟩ := Finset.mem_filter.mp hs1
    obtain ⟨_, hx2, hs2c, hcs2⟩ := Finset.mem_filter.mp hs2
    have hncp : ¬ G.Adj c p := by
      intro hcp'
      rcases hpq_only s1 hx1 hs1c hcs1 with h1'' | h1''
      · exact hcs1 (by rw [h1'']; exact hcp')
      rcases hpq_only s2 hx2 hs2c hcs2 with h2'' | h2''
      · exact hcs2 (by rw [h2'']; exact hcp')
      exact hs12 (h1''.trans h2''.symm)
    have hncq : ¬ G.Adj c q := by
      intro hcq'
      rcases hpq_only s1 hx1 hs1c hcs1 with h1'' | h1''
      · rcases hpq_only s2 hx2 hs2c hcs2 with h2'' | h2''
        · exact hs12 (h1''.trans h2''.symm)
        · exact hcs2 (by rw [h2'']; exact hcq')
      · exact hcs1 (by rw [h1'']; exact hcq')
    exact no_indep_triple G hclaw hxc hxp hxq (fun h => hcp h) (fun h => hcq h) hpq hncp hncq
      (fun h => h2 p q hxp.ne' hyp.ne' hxq.ne' hyq.ne' h hcpq)
  -- each single colour is good: a vertex of `N(y) \ N[x]` of that colour
  have hgood : ∀ c ∈ C, ∃ w, G.Adj y w ∧ ¬ G.Adj x w ∧ w ≠ x ∧ col w = col c := by
    intro c hc
    obtain ⟨c', hc', hc'c, hncc'⟩ := hCnon c hc
    obtain ⟨⟨hxc, hyc⟩, _, _, _, _⟩ := (hmemC c).mp hc
    obtain ⟨⟨hxc', hyc'⟩, _, _, _, _⟩ := (hmemC c').mp hc'
    refine cover_of_anticomplete (k := 8) (by norm_num) G hnot hxy col h1 h2 (col c) (col c')
      (h1 c hxc.ne' hyc.ne') (h1 c' hxc'.ne' hyc'.ne')
      (fun h => hc'c (hCinj (Finset.mem_coe.mpr hc') (Finset.mem_coe.mpr hc) h.symm)) ?_
    intro z hxz hyz hcz s hxs hsy hcs
    rw [hsing c hc z hxz hyz.ne' hcz, hsing c' hc' s hxs hsy hcs]
    exact hncc'
  obtain ⟨c1, c2, c3, h12, h13, h23, hCeq⟩ := Finset.card_eq_three.mp hC3
  have hc1 : c1 ∈ C := by rw [hCeq]; simp
  have hc2 : c2 ∈ C := by rw [hCeq]; simp
  have hc3 : c3 ∈ C := by rw [hCeq]; simp
  obtain ⟨w1, hy1, hnx1, hw1x, hcw1⟩ := hgood c1 hc1
  obtain ⟨w2, hy2, hnx2, hw2x, hcw2⟩ := hgood c2 hc2
  obtain ⟨w3, hy3, hnx3, hw3x, hcw3⟩ := hgood c3 hc3
  have hne : ∀ ci cj wi wj, ci ∈ C → cj ∈ C → ci ≠ cj → col wi = col ci → col wj = col cj →
      wi ≠ wj := fun ci cj wi wj hci hcj hij hwi hwj h =>
    hij (hCinj (Finset.mem_coe.mpr hci) (Finset.mem_coe.mpr hcj) (by rw [← hwi, ← hwj, h]))
  have hR3 := three_le_card
    (s := Finset.univ.filter (fun w : Fin n => G.Adj y w ∧ ¬ G.Adj x w ∧ w ≠ x))
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy1, hnx1, hw1x⟩)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy2, hnx2, hw2x⟩)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy3, hnx3, hw3x⟩)
    (hne c1 c2 w1 w2 hc1 hc2 h12 hcw1 hcw2) (hne c1 c3 w1 w3 hc1 hc3 h13 hcw1 hcw3)
    (hne c2 c3 w2 w3 hc2 hc3 h23 hcw2 hcw3)
  have hRle := card_R_le G hxy
  rw [hreg y, ← hcn, hcn7] at hRle
  omega

/-- **Endgame**: no vertex `y ∈ N(x)` has exactly `3` non-neighbours in `N(x)`.
With `A = N(x) \ N[y]`, `B` (partners) and `C` as in `struct_deg3`: `B` is complete to `C`, so every
`c ∈ C` has its `≥ 2` non-neighbours in `A ∪ C`, while each `a ∈ A` misses at most one vertex of
`C`. Hence `C` contains a non-edge `c₁c₂` with `c₁ ≁ u ∈ A`, and the third vertex `c₃ ≁ u' ∈ A`,
`u' ≠ u`. Then `v(u) ≁ u ≁ c₁ ≁ c₂` is a `4`-vertex non-edge path inside `N(x) ∩ N(u')`,
contradicting `no_path4` at `u'`. -/
lemma no_non3 {n : ℕ} (G : SimpleGraph (Fin n)) (hnot : ¬ G.Colorable 7)
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable 6)
    (hclaw : ∀ u a b c : Fin n, G.Adj u a → G.Adj u b → G.Adj u c →
      a ≠ b → b ≠ c → a ≠ c → G.Adj a b ∨ G.Adj b c ∨ G.Adj a c)
    (hreg : ∀ u : Fin n, (Finset.univ.filter (fun v : Fin n => G.Adj u v)).card = 10)
    {x y : Fin n} (hxy : G.Adj x y)
    (h3 : (Finset.univ.filter (fun s : Fin n => G.Adj x s ∧ s ≠ y ∧ ¬ G.Adj y s)).card = 3)
    (hge2 : ∀ z, G.Adj x z →
      2 ≤ (Finset.univ.filter (fun s : Fin n => G.Adj x s ∧ s ≠ z ∧ ¬ G.Adj z s)).card) :
    False := by
  obtain ⟨col, h1, h2⟩ := nat_coloring_of_edge (k := 8) G hdbl hxy
  obtain ⟨hinj', hBC, hB3, hC3⟩ := struct_deg3 G hnot hdbl hclaw hreg hxy h3 col h1 h2
  have hF1 := common_color_nat (k := 8) (by norm_num) G hnot hxy col h1 h2
  have hle3 : ∀ z, G.Adj x z →
      (Finset.univ.filter (fun s : Fin n => G.Adj x s ∧ s ≠ z ∧ ¬ G.Adj z s)).card ≤ 3 :=
    fun z h => non_le_three G hnot hdbl hreg h
  have hpart : ∀ a, G.Adj x a → a ≠ y → ∃ v, G.Adj x v ∧ G.Adj y v ∧ col v = col a :=
    fun a hxa hay => hF1 (col a) (h1 a hxa.ne' hay)
  have hAcl : ∀ a a', G.Adj x a → a ≠ y → ¬ G.Adj y a → G.Adj x a' → a' ≠ y → ¬ G.Adj y a' →
      a ≠ a' → G.Adj a a' := by
    intro a a' hxa hay hya hxa' hay' hya' hne
    by_contra h
    exact no_indep_triple G hclaw hxy hxa hxa' hay.symm hay'.symm hne hya hya' h
  -- (E1) non-neighbours of `c ∈ C` lie in `A ∪ C`
  have hE1 : ∀ c, G.Adj x c → G.Adj y c →
      (¬ ∃ a, G.Adj x a ∧ a ≠ y ∧ ¬ G.Adj y a ∧ col a = col c) →
      ∀ s, G.Adj x s → s ≠ c → ¬ G.Adj c s →
      (s ≠ y ∧ ¬ G.Adj y s) ∨ (G.Adj y s ∧ ¬ ∃ a, G.Adj x a ∧ a ≠ y ∧ ¬ G.Adj y a ∧ col a = col s) := by
    intro c hxc hyc hc s hxs hsc hcs
    have hsy : s ≠ y := fun h => hcs (by rw [h]; exact hyc.symm)
    by_cases hys : G.Adj y s
    · exact Or.inr ⟨hys, fun hb => hcs (hBC s c hxs hys hxc hyc hb hc).symm⟩
    · exact Or.inl ⟨hsy, hys⟩
  -- (E2) each `a ∈ A` misses at most one vertex of `C`
  have hE2 : ∀ a, G.Adj x a → a ≠ y → ¬ G.Adj y a → ∀ c c', G.Adj x c → G.Adj y c →
      (¬ ∃ a', G.Adj x a' ∧ a' ≠ y ∧ ¬ G.Adj y a' ∧ col a' = col c) →
      G.Adj x c' → G.Adj y c' →
      (¬ ∃ a', G.Adj x a' ∧ a' ≠ y ∧ ¬ G.Adj y a' ∧ col a' = col c') →
      ¬ G.Adj a c → ¬ G.Adj a c' → c = c' := by
    intro a hxa hay hya c c' hxc hyc hc hxc' hyc' hc' hac hac'
    by_contra hne
    obtain ⟨v, hxv, hyv, hcv⟩ := hpart a hxa hay
    have hav : ¬ G.Adj a v := fun h => h2 a v hxa.ne' hay hxv.ne' hyv.ne' h hcv.symm
    have h4 := four_le_card
      (s := Finset.univ.filter (fun s : Fin n => G.Adj x s ∧ s ≠ a ∧ ¬ G.Adj a s))
      (p1 := y) (p2 := v) (p3 := c) (p4 := c')
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy, hay.symm, fun h => hya h.symm⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxv, fun h => hya (by rw [← h]; exact hyv), hav⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxc, fun h => hya (by rw [← h]; exact hyc), hac⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxc', fun h => hya (by rw [← h]; exact hyc'), hac'⟩)
      hyv.ne hyc.ne hyc'.ne
      (fun h => hc ⟨a, hxa, hay, hya, hcv.symm.trans (congrArg col h)⟩)
      (fun h => hc' ⟨a, hxa, hay, hya, hcv.symm.trans (congrArg col h)⟩) hne
    have := hle3 a hxa
    omega
  -- the final contradiction from a configuration
  have hfinish : ∀ u u' c1 c2 c3,
      G.Adj x u → u ≠ y → ¬ G.Adj y u → G.Adj x u' → u' ≠ y → ¬ G.Adj y u' → u ≠ u' →
      G.Adj x c1 → G.Adj y c1 → (¬ ∃ a, G.Adj x a ∧ a ≠ y ∧ ¬ G.Adj y a ∧ col a = col c1) →
      G.Adj x c2 → G.Adj y c2 → (¬ ∃ a, G.Adj x a ∧ a ≠ y ∧ ¬ G.Adj y a ∧ col a = col c2) →
      G.Adj x c3 → G.Adj y c3 → (¬ ∃ a, G.Adj x a ∧ a ≠ y ∧ ¬ G.Adj y a ∧ col a = col c3) →
      c1 ≠ c2 → c1 ≠ c3 → c2 ≠ c3 →
      ¬ G.Adj u c1 → ¬ G.Adj c1 c2 → ¬ G.Adj u' c3 → False := by
    intro u u' c1 c2 c3 hxu huy hyu hxu' hu'y hyu' huu' hx1 hy1 hC1 hx2 hy2 hC2 hx3 hy3 hC3'
      h12 h13 h23 hnu1 hn12 hnu3
    obtain ⟨v, hxv, hyv, hcv⟩ := hpart u hxu huy
    obtain ⟨v', hxv', hyv', hcv'⟩ := hpart u' hxu' hu'y
    have huu'adj : G.Adj u u' := hAcl u u' hxu huy hyu hxu' hu'y hyu' huu'
    have hcuu' : col u ≠ col u' := h2 u u' hxu.ne' huy hxu'.ne' hu'y huu'adj
    have huv : ¬ G.Adj u v := fun h => h2 u v hxu.ne' huy hxv.ne' hyv.ne' h hcv.symm
    have hu'v' : ¬ G.Adj u' v' := fun h => h2 u' v' hxu'.ne' hu'y hxv'.ne' hyv'.ne' h hcv'.symm
    have hvC : ∀ c, (¬ ∃ a, G.Adj x a ∧ a ≠ y ∧ ¬ G.Adj y a ∧ col a = col c) → v ≠ c :=
      fun c hc h => hc ⟨u, hxu, huy, hyu, hcv.symm.trans (congrArg col h)⟩
    have hv'C : ∀ c, (¬ ∃ a, G.Adj x a ∧ a ≠ y ∧ ¬ G.Adj y a ∧ col a = col c) → v' ≠ c :=
      fun c hc h => hc ⟨u', hxu', hu'y, hyu', hcv'.symm.trans (congrArg col h)⟩
    have hvv' : v ≠ v' := fun h => hcuu' (hcv.symm.trans ((congrArg col h).trans hcv'))
    have hmy : y ∈ Finset.univ.filter (fun s : Fin n => G.Adj x s ∧ s ≠ u' ∧ ¬ G.Adj u' s) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy, hu'y.symm, fun h => hyu' h.symm⟩
    have hmv' : v' ∈ Finset.univ.filter (fun s : Fin n => G.Adj x s ∧ s ≠ u' ∧ ¬ G.Adj u' s) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxv', fun h => hyu' (by rw [← h]; exact hyv'), hu'v'⟩
    have hmc3 : c3 ∈ Finset.univ.filter (fun s : Fin n => G.Adj x s ∧ s ≠ u' ∧ ¬ G.Adj u' s) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx3, fun h => hyu' (by rw [← h]; exact hy3), hnu3⟩
    have hN3 : (Finset.univ.filter (fun s : Fin n => G.Adj x s ∧ s ≠ u' ∧ ¬ G.Adj u' s)).card = 3 :=
      le_antisymm (hle3 u' hxu') (three_le_card hmy hmv' hmc3 hyv'.ne hy3.ne (hv'C c3 hC3'))
    have hu'v : G.Adj u' v := by
      by_contra h
      have := four_le_card hmy hmv' hmc3
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxv, fun e => hyu' (by rw [← e]; exact hyv), h⟩)
        hyv'.ne hy3.ne hyv.ne (hv'C c3 hC3') (fun e => hvv' e.symm) (fun e => hvC c3 hC3' e.symm)
      omega
    have hu'c1 : G.Adj u' c1 := by
      by_contra h
      exact h13 (hE2 u' hxu' hu'y hyu' c1 c3 hx1 hy1 hC1 hx3 hy3 hC3' h hnu3)
    have hu'c2 : G.Adj u' c2 := by
      by_contra h
      exact h23 (hE2 u' hxu' hu'y hyu' c2 c3 hx2 hy2 hC2 hx3 hy3 hC3' h hnu3)
    have hvu : v ≠ u := fun h => hyu (by rw [← h]; exact hyv)
    have hu1 : u ≠ c1 := fun h => hyu (by rw [h]; exact hy1)
    have hu2 : u ≠ c2 := fun h => hyu (by rw [h]; exact hy2)
    exact no_path4 G hnot hdbl hclaw hreg hxu' hN3 (z1 := v) (z2 := u) (z3 := c1) (z4 := c2)
      hxv hu'v hxu huu'adj.symm hx1 hu'c1 hx2 hu'c2 hvu (hvC c1 hC1) (hvC c2 hC2) hu1 hu2 h12
      (fun h => huv h.symm) hnu1 hn12
  -- `C = {p, q, r}`
  obtain ⟨p, q, r, hpq, hpr, hqr, hCeq⟩ := Finset.card_eq_three.mp hC3
  have hmemC : ∀ s, s ∈ (Finset.univ.filter (fun s : Fin n => G.Adj x s ∧ G.Adj y s)).filter
      (fun v => ¬ ∃ a, G.Adj x a ∧ a ≠ y ∧ ¬ G.Adj y a ∧ col a = col v) ↔
      (G.Adj x s ∧ G.Adj y s) ∧ ¬ ∃ a, G.Adj x a ∧ a ≠ y ∧ ¬ G.Adj y a ∧ col a = col s :=
    fun s => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hCm : ∀ s, G.Adj x s → G.Adj y s →
      (¬ ∃ a, G.Adj x a ∧ a ≠ y ∧ ¬ G.Adj y a ∧ col a = col s) → s = p ∨ s = q ∨ s = r := by
    intro s hxs hys hs
    have : s ∈ ({p, q, r} : Finset (Fin n)) := by rw [← hCeq]; exact (hmemC s).mpr ⟨⟨hxs, hys⟩, hs⟩
    simpa using this
  obtain ⟨⟨hxp, hyp⟩, hCp⟩ := (hmemC p).mp (by rw [hCeq]; simp)
  obtain ⟨⟨hxq, hyq⟩, hCq⟩ := (hmemC q).mp (by rw [hCeq]; simp)
  obtain ⟨⟨hxr, hyr⟩, hCr⟩ := (hmemC r).mp (by rw [hCeq]; simp)
  -- `A`-non-neighbour of an end vertex
  have hAnon : ∀ c c' c'', G.Adj x c → G.Adj y c →
      (¬ ∃ a, G.Adj x a ∧ a ≠ y ∧ ¬ G.Adj y a ∧ col a = col c) →
      (∀ s, G.Adj x s → G.Adj y s →
        (¬ ∃ a, G.Adj x a ∧ a ≠ y ∧ ¬ G.Adj y a ∧ col a = col s) → s = c ∨ s = c' ∨ s = c'') →
      G.Adj c c'' → ∃ a, G.Adj x a ∧ a ≠ y ∧ ¬ G.Adj y a ∧ ¬ G.Adj c a := by
    intro c c' c'' hxc hyc hc hCm' hcc''
    by_contra hno
    push Not at hno
    have hsub : Finset.univ.filter (fun s : Fin n => G.Adj x s ∧ s ≠ c ∧ ¬ G.Adj c s) ⊆ {c'} := by
      intro s hs
      obtain ⟨_, hxs, hsc, hcs⟩ := Finset.mem_filter.mp hs
      rcases hE1 c hxc hyc hc s hxs hsc hcs with ⟨hsy, hys⟩ | ⟨hys, hsC⟩
      · exact absurd (hno s hxs hsy hys) hcs
      · rcases hCm' s hxs hys hsC with h | h | h
        · exact absurd h hsc
        · rw [h]; exact Finset.mem_singleton_self _
        · exact absurd (by rw [h]; exact hcc'') hcs
    have := Finset.card_le_card hsub
    rw [Finset.card_singleton] at this
    have := hge2 c hxc
    omega
  -- configuration from an edge `c₁c₃` of `G[C]`
  have hconf : ∀ c1 c2 c3, G.Adj x c1 → G.Adj y c1 →
      (¬ ∃ a, G.Adj x a ∧ a ≠ y ∧ ¬ G.Adj y a ∧ col a = col c1) →
      G.Adj x c2 → G.Adj y c2 → (¬ ∃ a, G.Adj x a ∧ a ≠ y ∧ ¬ G.Adj y a ∧ col a = col c2) →
      G.Adj x c3 → G.Adj y c3 → (¬ ∃ a, G.Adj x a ∧ a ≠ y ∧ ¬ G.Adj y a ∧ col a = col c3) →
      c1 ≠ c2 → c1 ≠ c3 → c2 ≠ c3 →
      (∀ s, G.Adj x s → G.Adj y s →
        (¬ ∃ a, G.Adj x a ∧ a ≠ y ∧ ¬ G.Adj y a ∧ col a = col s) → s = c1 ∨ s = c2 ∨ s = c3) →
      G.Adj c1 c3 → False := by
    intro c1 c2 c3 hx1 hy1 hC1 hx2 hy2 hC2 hx3 hy3 hC3' h12 h13 h23 hCm' h13adj
    obtain ⟨a1, hxa1, ha1y, hya1, hn1⟩ := hAnon c1 c2 c3 hx1 hy1 hC1 hCm' h13adj
    obtain ⟨a3, hxa3, ha3y, hya3, hn3⟩ := hAnon c3 c2 c1 hx3 hy3 hC3'
      (fun s hxs hys hs => by rcases hCm' s hxs hys hs with h | h | h <;> tauto) h13adj.symm
    have ha13 : a1 ≠ a3 := fun h => h13 (hE2 a1 hxa1 ha1y hya1 c1 c3 hx1 hy1 hC1 hx3 hy3 hC3'
      (fun e => hn1 e.symm) (fun e => hn3 (by rw [← h]; exact e.symm)))
    by_cases h12adj : G.Adj c1 c2
    · by_cases h32adj : G.Adj c3 c2
      · -- both end vertices see only `A`: four distinct vertices of `A`
        have hallA : ∀ c, G.Adj x c → G.Adj y c →
            (¬ ∃ a, G.Adj x a ∧ a ≠ y ∧ ¬ G.Adj y a ∧ col a = col c) →
            (∀ s, G.Adj x s → G.Adj y s →
              (¬ ∃ a, G.Adj x a ∧ a ≠ y ∧ ¬ G.Adj y a ∧ col a = col s) → s ≠ c → G.Adj c s) →
            ∃ s1 s2, s1 ≠ s2 ∧ (G.Adj x s1 ∧ s1 ≠ y ∧ ¬ G.Adj y s1 ∧ ¬ G.Adj c s1) ∧
              (G.Adj x s2 ∧ s2 ≠ y ∧ ¬ G.Adj y s2 ∧ ¬ G.Adj c s2) := by
          intro c hxc hyc hc hadjC
          obtain ⟨s1, hs1, s2, hs2, hs12⟩ := Finset.one_lt_card.mp
            (show 1 < (Finset.univ.filter (fun s : Fin n => G.Adj x s ∧ s ≠ c ∧ ¬ G.Adj c s)).card by
              have := hge2 c hxc; omega)
          obtain ⟨_, hx1', hs1c, hcs1⟩ := Finset.mem_filter.mp hs1
          obtain ⟨_, hx2', hs2c, hcs2⟩ := Finset.mem_filter.mp hs2
          refine ⟨s1, s2, hs12, ?_, ?_⟩
          · rcases hE1 c hxc hyc hc s1 hx1' hs1c hcs1 with ⟨hsy, hys⟩ | ⟨hys, hsC⟩
            · exact ⟨hx1', hsy, hys, hcs1⟩
            · exact absurd (hadjC s1 hx1' hys hsC hs1c) hcs1
          · rcases hE1 c hxc hyc hc s2 hx2' hs2c hcs2 with ⟨hsy, hys⟩ | ⟨hys, hsC⟩
            · exact ⟨hx2', hsy, hys, hcs2⟩
            · exact absurd (hadjC s2 hx2' hys hsC hs2c) hcs2
        obtain ⟨s1, s2, hs12, ⟨hxs1, hs1y, hys1, hn1'⟩, ⟨hxs2, hs2y, hys2, hn2'⟩⟩ :=
          hallA c1 hx1 hy1 hC1 (fun s hxs hys hs hsc => by
            rcases hCm' s hxs hys hs with h | h | h
            · exact absurd h hsc
            · rw [h]; exact h12adj
            · rw [h]; exact h13adj)
        obtain ⟨t1, t2, ht12, ⟨hxt1, ht1y, hyt1, hm1⟩, ⟨hxt2, ht2y, hyt2, hm2⟩⟩ :=
          hallA c3 hx3 hy3 hC3' (fun s hxs hys hs hsc => by
            rcases hCm' s hxs hys hs with h | h | h
            · rw [h]; exact h13adj.symm
            · rw [h]; exact h32adj
            · exact absurd h hsc)
        have hst : ∀ s t, G.Adj x s → s ≠ y → ¬ G.Adj y s → ¬ G.Adj c1 s → ¬ G.Adj c3 t →
            s ≠ t ∨ c1 = c3 := by
          intro s t hxs hsy hys hns hnt
          by_cases hst : s = t
          · right
            exact hE2 s hxs hsy hys c1 c3 hx1 hy1 hC1 hx3 hy3 hC3' (fun e => hns e.symm)
              (fun e => hnt (by rw [← hst]; exact e.symm))
          · exact Or.inl hst
        have d11 := (hst s1 t1 hxs1 hs1y hys1 hn1' hm1).resolve_right h13
        have d12 := (hst s1 t2 hxs1 hs1y hys1 hn1' hm2).resolve_right h13
        have d21 := (hst s2 t1 hxs2 hs2y hys2 hn2' hm1).resolve_right h13
        have d22 := (hst s2 t2 hxs2 hs2y hys2 hn2' hm2).resolve_right h13
        have h4 := four_le_card
          (s := Finset.univ.filter (fun s : Fin n => G.Adj x s ∧ s ≠ y ∧ ¬ G.Adj y s))
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxs1, hs1y, hys1⟩)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxs2, hs2y, hys2⟩)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxt1, ht1y, hyt1⟩)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxt2, ht2y, hyt2⟩)
          hs12 d11 d12 d21 d22 ht12
        omega
      · exact hfinish a3 a1 c3 c2 c1 hxa3 ha3y hya3 hxa1 ha1y hya1 (fun h => ha13 h.symm)
          hx3 hy3 hC3' hx2 hy2 hC2 hx1 hy1 hC1 (fun h => h23 h.symm) (fun h => h13 h.symm)
          (fun h => h12 h.symm) (fun h => hn3 h.symm) h32adj (fun h => hn1 h.symm)
    · exact hfinish a1 a3 c1 c2 c3 hxa1 ha1y hya1 hxa3 ha3y hya3 ha13
        hx1 hy1 hC1 hx2 hy2 hC2 hx3 hy3 hC3' h12 h13 h23 (fun h => hn1 h.symm) h12adj
        (fun h => hn3 h.symm)
  -- `G[C]` has an edge (no independent triple)
  rcases hclaw x p q r hxp hxq hxr hpq hqr hpr with h | h | h
  · exact hconf p r q hxp hyp hCp hxr hyr hCr hxq hyq hCq hpr hpq (fun e => hqr e.symm)
      (fun s hxs hys hs => by rcases hCm s hxs hys hs with e | e | e <;> tauto) h
  · exact hconf q p r hxq hyq hCq hxp hyp hCp hxr hyr hCr (fun e => hpq e.symm) hqr hpr
      (fun s hxs hys hs => by rcases hCm s hxs hys hs with e | e | e <;> tauto) h
  · exact hconf p q r hxp hyp hCp hxq hyq hCq hxr hyr hCr hpq hpr hqr hCm h

/-- **Main Theorem (`dc_k8_claw_free_not_10_regular`, Rolek–Song 2017 Claims 2–6, simplified)**:
there is NO `10`-regular claw-free `8`-chromatic double-critical graph without apex vertices. -/
theorem dc_k8_claw_free_not_10_regular {n : ℕ} (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable 7)
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable 6)
    (hno_iso : ∀ v : Fin n, ∃ w : Fin n, G.Adj v w)
    (hno_apex : ∀ u : Fin n, ∃ b : Fin n, b ≠ u ∧ ¬ G.Adj u b)
    (hclaw : ∀ u a b c : Fin n, G.Adj u a → G.Adj u b → G.Adj u c →
      a ≠ b → b ≠ c → a ≠ c → G.Adj a b ∨ G.Adj b c ∨ G.Adj a c)
    (hreg : ∀ u : Fin n, (Finset.univ.filter (fun v : Fin n => G.Adj u v)).card = 10) : False := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    exact hnot (colorable_of_nat G (fun _ => 0) (fun z => z.elim0) (fun z => z.elim0))
  set x : Fin n := ⟨0, hn⟩
  have hge2 : ∀ z, G.Adj x z →
      2 ≤ (Finset.univ.filter (fun s : Fin n => G.Adj x s ∧ s ≠ z ∧ ¬ G.Adj z s)).card := by
    intro z hxz
    obtain ⟨s0, hxs0, hs0z, hzs0⟩ := non_nonempty G hnot hdbl hclaw hreg hno_iso (hno_apex x) hxz
    have hpos : 0 < (Finset.univ.filter (fun s : Fin n => G.Adj x s ∧ s ≠ z ∧ ¬ G.Adj z s)).card :=
      Finset.card_pos.mpr ⟨s0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxs0, hs0z, hzs0⟩⟩
    have hne1 : (Finset.univ.filter (fun s : Fin n => G.Adj x s ∧ s ≠ z ∧ ¬ G.Adj z s)).card ≠ 1 := by
      intro h1
      obtain ⟨s, hs⟩ := Finset.card_eq_one.mp h1
      have hsm : s ∈ Finset.univ.filter (fun s : Fin n => G.Adj x s ∧ s ≠ z ∧ ¬ G.Adj z s) := by
        rw [hs]; simp
      obtain ⟨_, hxs, hsz, hnzs⟩ := Finset.mem_filter.mp hsm
      refine no_non_nbr_deg_one (k := 8) (by norm_num) G hnot hdbl hxs hxz hsz.symm
        (fun h => hnzs h.symm) ?_
      intro w hxw hwz hws
      by_contra hzw
      have : w ∈ Finset.univ.filter (fun s : Fin n => G.Adj x s ∧ s ≠ z ∧ ¬ G.Adj z s) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxw, hwz, hzw⟩
      rw [hs] at this
      exact hws (Finset.mem_singleton.mp this)
    omega
  obtain ⟨y, hxy, h3⟩ := exists_non3 G hnot hdbl hclaw hreg hno_iso hge2
  exact no_non3 G hnot hdbl hclaw hreg hxy h3 hge2

/-- **Corollary (`dc_k8_claw_free_no_apex_deg_9_10_impossible`)**: combined with File #94, there is
NO claw-free `8`-chromatic double-critical graph without apex vertices whose degrees all lie in
`{9, 10}`. Together with `dc_k8_claw_free_no_apex_and_deg_9_10` this closes the `k = 8` claw-free
Double-Critical Graph Conjecture (Rolek–Song 2017, Thm 1.6). -/
theorem dc_k8_claw_free_no_apex_deg_9_10_impossible {n : ℕ} (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable 7)
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable 6)
    (hno_iso : ∀ v : Fin n, ∃ w : Fin n, G.Adj v w)
    (hno_apex : ∀ u : Fin n, ∃ b : Fin n, b ≠ u ∧ ¬ G.Adj u b)
    (hclaw : ∀ u a b c : Fin n, G.Adj u a → G.Adj u b → G.Adj u c →
      a ≠ b → b ≠ c → a ≠ c → G.Adj a b ∨ G.Adj b c ∨ G.Adj a c)
    (hdeg : ∀ u : Fin n, (Finset.univ.filter (fun v : Fin n => G.Adj u v)).card = 9 ∨
      (Finset.univ.filter (fun v : Fin n => G.Adj u v)).card = 10) : False :=
  dc_k8_claw_free_not_10_regular G hnot hdbl hno_iso hno_apex hclaw
    (dc_k8_claw_free_is_10_regular G hnot hdbl hno_iso hno_apex hdeg)

end Erdos628K8ClawFree10Reg

namespace Erdos628K8ClawFreeComplete

open SimpleGraph

/-- **Capstone (`dc_k8_claw_free_impossible`, Rolek–Song 2017, `t = 8`, ALL `n ∈ ℕ`)**: NO
`K_8`-free `8`-chromatic double-critical graph without isolated vertices is claw-free. -/
theorem dc_k8_claw_free_impossible {n : ℕ}
    (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable 7)
    (hcf : G.CliqueFree 8)
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable 6)
    (hno_iso : ∀ v : Fin n, ∃ w : Fin n, G.Adj v w)
    (hclaw_free : ∀ u a b c : Fin n, G.Adj u a → G.Adj u b → G.Adj u c →
      a ≠ b → b ≠ c → a ≠ c → G.Adj a b ∨ G.Adj b c ∨ G.Adj a c) :
    False := by
  obtain ⟨hapex, hdeg⟩ := Erdos628DCK8ClawFreeNoApex.dc_k8_claw_free_no_apex_and_deg_9_10 G hnot
    hcf hdbl hno_iso hclaw_free
  exact Erdos628K8ClawFree10Reg.dc_k8_claw_free_no_apex_deg_9_10_impossible G hnot hdbl hno_iso
    hapex hclaw_free hdeg

end Erdos628K8ClawFreeComplete

open SimpleGraph Finset
open scoped Classical

namespace Erdos628DegKp1NbrsKp4

/-! ## Part 1 — Kawarabayashi–Pedersen–Toft lemmas (verbatim from
`Erdos628_dc_all_k_no_adj_deg_kp1.lean`) -/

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

/-- Every edge `uv` has at least `k - 2` common neighbors. -/
theorem common_nbrs_ge {n k : ℕ} (hk : 2 ≤ k) (G : SimpleGraph (Fin n))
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
    have : c ⟨f a, ha⟩ = c ⟨f b, hb⟩ := by
      congr 1
      exact Subtype.ext hab
    exact hca.symm.trans (this.trans hcb)
  have hsub : Finset.univ.image f ⊆ cn := by
    intro z hz
    obtain ⟨col, _, rfl⟩ := Finset.mem_image.mp hz
    exact hf_mem col
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin] at hcard
  exact hcard

/-- **Theorem 1 (`non_nbr_deg_le_two`)**:
If `deg(u) = k + 1`, then every `v ∈ N(u)` has at most `2` non-neighbors in `N(u) \ {v}` (`Δ(H̄) ≤ 2`). -/
theorem non_nbr_deg_le_two {n k : ℕ} (hk : 2 ≤ k) (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (k - 1))
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable (k - 2))
    {u v : Fin n} (hdeg : (Finset.univ.filter (fun z : Fin n => G.Adj u z)).card = k + 1)
    (huv : G.Adj u v) :
    (Finset.univ.filter (fun z : Fin n => G.Adj u z ∧ z ≠ v ∧ ¬ G.Adj v z)).card ≤ 2 := by
  let Nu := Finset.univ.filter (fun z : Fin n => G.Adj u z)
  let cn := Finset.univ.filter (fun z : Fin n => G.Adj u z ∧ G.Adj v z)
  let non := Finset.univ.filter (fun z : Fin n => G.Adj u z ∧ z ≠ v ∧ ¬ G.Adj v z)
  have hvNu : v ∈ Nu := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩
  have hpart : cn ∪ non = Nu.erase v := by
    ext z
    simp only [Finset.mem_union, Finset.mem_erase, cn, non, Nu, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨huz, hvz⟩ | ⟨huz, hzv, _⟩)
      · exact ⟨hvz.ne.symm, huz⟩
      · exact ⟨hzv, huz⟩
    · rintro ⟨hzv, huz⟩
      by_cases hvz : G.Adj v z
      · exact Or.inl ⟨huz, hvz⟩
      · exact Or.inr ⟨huz, hzv, hvz⟩
  have hdisj : Disjoint cn non := by
    rw [Finset.disjoint_left]
    intro z h1 h2
    exact (Finset.mem_filter.mp h2).2.2.2 (Finset.mem_filter.mp h1).2.2
  have hcard_sum : cn.card + non.card = k := by
    have hNu : Nu.card = k + 1 := hdeg
    have h1 := congrArg Finset.card hpart
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem hvNu] at h1
    omega
  have hcn : k - 2 ≤ cn.card := common_nbrs_ge hk G hnot hdbl huv
  show non.card ≤ 2
  omega

/-- General `strict nns` lemma: for any edge `ux` and any vertex `y ∉ {u, x}`, `y` cannot be
adjacent to every common neighbor of `u` and `x`! -/
theorem no_nbr_dominates_common_nbrs {n k : ℕ} (hk : 2 ≤ k) (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (k - 1))
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable (k - 2))
    {u x y : Fin n} (hux : G.Adj u x) (hyu : y ≠ u) (hyx : y ≠ x)
    (hdom : ∀ z : Fin n, G.Adj u z → G.Adj x z → G.Adj y z) : False := by
  obtain ⟨c⟩ := hdbl hux
  have hy_in : y ∈ ({u, x} : Set (Fin n))ᶜ := by simp [hyu, hyx]
  obtain ⟨z, hz_in, huz, hxz, hcz⟩ := common_color_in_every_col hk G hnot hux c (c ⟨y, hy_in⟩)
  exact c.valid (show (G.induce ({u, x} : Set (Fin n))ᶜ).Adj ⟨y, hy_in⟩ ⟨z, hz_in⟩ from hdom z huz hxz) hcz.symm

/-- **Theorem 2 (`no_non_nbr_deg_one`)**:
In ANY `k`-chromatic double-critical graph (`k ≥ 2`), no vertex `y ∈ N(u)` can have exact
non-neighbor degree `1` in `N(u) \ {y}` (i.e. a unique non-neighbor `x ∈ N(u) \ {y}`). -/
theorem no_non_nbr_deg_one {n k : ℕ} (hk : 2 ≤ k) (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (k - 1))
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable (k - 2))
    {u x y : Fin n} (hux : G.Adj u x) (huy : G.Adj u y) (hyx : y ≠ x) (hnxy : ¬ G.Adj x y)
    (huniq_non : ∀ z : Fin n, G.Adj u z → z ≠ y → z ≠ x → G.Adj y z) : False :=
  no_nbr_dominates_common_nbrs hk G hnot hdbl hux huy.ne.symm hyx
    (fun z huz hxz => huniq_non z huz (fun h => hnxy (h ▸ hxz)) hxz.ne.symm)

/-- **Theorem 3 (`no_non_nbr_C3`)**:
In ANY `k`-chromatic double-critical graph (`k ≥ 2`), `H̄` cannot contain a `C_3` component
`{a, b, c} ⊆ N(u)` (pairwise non-adjacent in `H`, where `b` is adjacent to every other vertex in `N(u)`). -/
theorem no_non_nbr_C3 {n k : ℕ} (hk : 2 ≤ k) (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (k - 1))
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable (k - 2))
    {u a b c : Fin n} (hua : G.Adj u a) (hub : G.Adj u b)
    (hba : b ≠ a) (hnab : ¬ G.Adj a b) (hnac : ¬ G.Adj a c)
    (hb_all : ∀ z : Fin n, G.Adj u z → z ≠ a → z ≠ b → z ≠ c → G.Adj b z) : False :=
  no_nbr_dominates_common_nbrs hk G hnot hdbl hua hub.ne.symm hba
    (fun z huz haz => hb_all z huz haz.ne.symm (fun h => hnab (h ▸ haz)) (fun h => hnac (h ▸ haz)))


/-! ## Part 2 — `ℕ`-valued colourings, common colours and length-`3` colour paths -/

/-- An `ℕ`-valued proper colouring with values `< m` gives `G.Colorable m`. -/
lemma colorable_of_nat {n m : ℕ} (G : SimpleGraph (Fin n)) (d : Fin n → ℕ)
    (hd : ∀ z, d z < m) (hv : ∀ z w, G.Adj z w → d z ≠ d w) : G.Colorable m :=
  ⟨Coloring.mk (fun z => ⟨d z, hd z⟩) (fun {z w} h heq => hv z w h (Fin.mk.inj heq))⟩

/-- Any `(k - 2)`-colouring of `G - a - b`, as an `ℕ`-valued function. -/
lemma nat_coloring_of_edge {n k : ℕ} (G : SimpleGraph (Fin n))
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable (k - 2))
    {a b : Fin n} (hab : G.Adj a b) :
    ∃ col : Fin n → ℕ, (∀ z, z ≠ a → z ≠ b → col z < k - 2) ∧
      (∀ z w, z ≠ a → z ≠ b → w ≠ a → w ≠ b → G.Adj z w → col z ≠ col w) := by
  obtain ⟨c⟩ := hdbl hab
  have hmem : ∀ z, z ≠ a → z ≠ b → z ∈ ({a, b} : Set (Fin n))ᶜ := fun z h1 h2 => by
    simp [h1, h2]
  refine ⟨fun z => if h : z ∈ ({a, b} : Set (Fin n))ᶜ then (c ⟨z, h⟩).val else 0, ?_, ?_⟩
  · intro z h1 h2
    simp only [dif_pos (hmem z h1 h2)]
    exact (c _).isLt
  · intro z w hza hzb hwa hwb hzw
    simp only [dif_pos (hmem z hza hzb), dif_pos (hmem w hwa hwb)]
    intro hval
    exact c.valid (show (G.induce ({a, b} : Set (Fin n))ᶜ).Adj ⟨z, hmem z hza hzb⟩
      ⟨w, hmem w hwa hwb⟩ from hzw) (Fin.ext hval)

/-- **KPT common colour (`ℕ` form)**: every colour `i < k - 2` of a colouring of `G - x - y`
appears on a common neighbour of `x` and `y`. -/
lemma common_color_nat {n k : ℕ} (hk : 2 ≤ k) (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (k - 1)) {x y : Fin n} (hxy : G.Adj x y) (col : Fin n → ℕ)
    (h1 : ∀ z, z ≠ x → z ≠ y → col z < k - 2)
    (h2 : ∀ z w, z ≠ x → z ≠ y → w ≠ x → w ≠ y → G.Adj z w → col z ≠ col w)
    (i : ℕ) (hi : i < k - 2) : ∃ z, G.Adj x z ∧ G.Adj y z ∧ col z = i := by
  by_contra hno
  push Not at hno
  apply hnot
  have hxy' : x ≠ y := hxy.ne
  obtain ⟨d, hdx, hdy, hdo⟩ : ∃ d : Fin n → ℕ, d x = i ∧ d y = k - 2 ∧
      ∀ z, z ≠ x → z ≠ y → d z = if col z = i ∧ G.Adj x z then k - 2 else col z :=
    ⟨fun z => if z = x then i else if z = y then k - 2
      else if col z = i ∧ G.Adj x z then k - 2 else col z,
     by simp, by simp [hxy'.symm], fun z hzx hzy => by simp [hzx, hzy]⟩
  refine colorable_of_nat G d (fun z => ?_) (fun z w hzw => ?_)
  · by_cases hzx : z = x
    · rw [hzx, hdx]; omega
    · by_cases hzy : z = y
      · rw [hzy, hdy]; omega
      · rw [hdo z hzx hzy]; split_ifs
        · omega
        · have := h1 z hzx hzy; omega
  · have keyx : ∀ z, G.Adj x z → z ≠ x → z ≠ y → d z ≠ d x := by
      intro z hxz hzx hzy
      rw [hdx, hdo z hzx hzy]
      split_ifs with hc
      · omega
      · intro he; exact hc ⟨he, hxz⟩
    have keyy : ∀ z, G.Adj y z → z ≠ x → z ≠ y → d z ≠ d y := by
      intro z hyz hzx hzy
      rw [hdy, hdo z hzx hzy]
      split_ifs with hc
      · intro _; exact hno z hc.2 hyz hc.1
      · have := h1 z hzx hzy; omega
    by_cases hzx : z = x
    · subst hzx
      by_cases hwy : w = y
      · subst hwy; rw [hdx, hdy]; omega
      · exact fun h => keyx w hzw hzw.ne' hwy h.symm
    · by_cases hzy : z = y
      · subst hzy
        by_cases hwx : w = x
        · subst hwx; rw [hdx, hdy]; omega
        · exact fun h => keyy w hzw hwx hzw.ne' h.symm
      · by_cases hwx : w = x
        · subst hwx; exact keyx z hzw.symm hzx hzy
        · by_cases hwy : w = y
          · subst hwy; exact keyy z hzw.symm hzx hzy
          · rw [hdo z hzx hzy, hdo w hwx hwy]
            have hcz := h1 z hzx hzy
            have hcw := h1 w hwx hwy
            have hne := h2 z w hzx hzy hwx hwy hzw
            split_ifs with ha hb hb
            · exact fun _ => hne (ha.1.trans hb.1.symm)
            · omega
            · omega
            · exact hne

/-- **KPT colour path (`ℕ` form, Rolek–Song Prop. 2.1(b), length `3`)**: for any colours
`i ≠ j < k - 2` there is a path `x - s - w - y` with `col s = j`, `col w = i`. -/
lemma path_color_nat {n k : ℕ} (hk : 2 ≤ k) (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (k - 1)) {x y : Fin n} (hxy : G.Adj x y) (col : Fin n → ℕ)
    (h1 : ∀ z, z ≠ x → z ≠ y → col z < k - 2)
    (h2 : ∀ z w, z ≠ x → z ≠ y → w ≠ x → w ≠ y → G.Adj z w → col z ≠ col w)
    (i j : ℕ) (hi : i < k - 2) (hj : j < k - 2) (hij : i ≠ j) :
    ∃ s w, G.Adj x s ∧ G.Adj y w ∧ G.Adj s w ∧ s ≠ y ∧ w ≠ x ∧ col s = j ∧ col w = i := by
  by_contra hno
  push Not at hno
  apply hnot
  have hxy' : x ≠ y := hxy.ne
  obtain ⟨d, hdx, hdy, hdo⟩ : ∃ d : Fin n → ℕ, d x = j ∧ d y = i ∧
      ∀ z, z ≠ x → z ≠ y → d z =
        if (col z = j ∧ G.Adj x z) ∨ (col z = i ∧ G.Adj y z) then k - 2 else col z :=
    ⟨fun z => if z = x then j else if z = y then i
      else if (col z = j ∧ G.Adj x z) ∨ (col z = i ∧ G.Adj y z) then k - 2 else col z,
     by simp, by simp [hxy'.symm], fun z hzx hzy => by simp [hzx, hzy]⟩
  refine colorable_of_nat G d (fun z => ?_) (fun z w hzw => ?_)
  · by_cases hzx : z = x
    · rw [hzx, hdx]; omega
    · by_cases hzy : z = y
      · rw [hzy, hdy]; omega
      · rw [hdo z hzx hzy]; split_ifs
        · omega
        · have := h1 z hzx hzy; omega
  · -- `z` an ordinary vertex adjacent to `x` (resp. `y`)
    have keyx : ∀ z, G.Adj x z → z ≠ x → z ≠ y → d z ≠ d x := by
      intro z hxz hzx hzy
      rw [hdx, hdo z hzx hzy]
      split_ifs with hc
      · omega
      · intro he; exact hc (Or.inl ⟨he, hxz⟩)
    have keyy : ∀ z, G.Adj y z → z ≠ x → z ≠ y → d z ≠ d y := by
      intro z hyz hzx hzy
      rw [hdy, hdo z hzx hzy]
      split_ifs with hc
      · omega
      · intro he; exact hc (Or.inr ⟨he, hyz⟩)
    by_cases hzx : z = x
    · subst hzx
      by_cases hwy : w = y
      · subst hwy; rw [hdx, hdy]; exact fun h => hij h.symm
      · exact fun h => keyx w hzw hzw.ne' hwy h.symm
    · by_cases hzy : z = y
      · subst hzy
        by_cases hwx : w = x
        · subst hwx; rw [hdx, hdy]; exact hij
        · exact fun h => keyy w hzw hwx hzw.ne' h.symm
      · by_cases hwx : w = x
        · subst hwx; exact keyx z hzw.symm hzx hzy
        · by_cases hwy : w = y
          · subst hwy; exact keyy z hzw.symm hzx hzy
          · rw [hdo z hzx hzy, hdo w hwx hwy]
            have hcz := h1 z hzx hzy
            have hcw := h1 w hwx hwy
            have hne := h2 z w hzx hzy hwx hwy hzw
            split_ifs with ha hb hb
            · intro _
              rcases ha with ⟨hzj, hxz⟩ | ⟨hzi, hyz⟩ <;> rcases hb with ⟨hwj, hxw⟩ | ⟨hwi, hyw⟩
              · exact hne (hzj.trans hwj.symm)
              · exact hno z w hxz hyw hzw hzy hwx hzj hwi
              · exact hno w z hxw hyz hzw.symm hwy hzx hwj hzi
              · exact hne (hzi.trans hwi.symm)
            · omega
            · omega
            · exact hne

/-- **Rolek–Song Lemma 2.4(a) (`ℕ` form)**: if every common neighbour of `x, y` of colour `i` is
anticomplete to the colour-`j` part of `N(x) - y`, then `y` has a colour-`i` neighbour outside
`N[x]`. -/
lemma cover_of_anticomplete {n k : ℕ} (hk : 2 ≤ k) (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (k - 1)) {x y : Fin n} (hxy : G.Adj x y) (col : Fin n → ℕ)
    (h1 : ∀ z, z ≠ x → z ≠ y → col z < k - 2)
    (h2 : ∀ z w, z ≠ x → z ≠ y → w ≠ x → w ≠ y → G.Adj z w → col z ≠ col w)
    (i j : ℕ) (hi : i < k - 2) (hj : j < k - 2) (hij : i ≠ j)
    (hanti : ∀ z, G.Adj x z → G.Adj y z → col z = i →
      ∀ s, G.Adj x s → s ≠ y → col s = j → ¬ G.Adj z s) :
    ∃ w, G.Adj y w ∧ ¬ G.Adj x w ∧ w ≠ x ∧ col w = i := by
  obtain ⟨s, w, hxs, hyw, hsw, hsy, hwx, hcs, hcw⟩ :=
    path_color_nat hk G hnot hxy col h1 h2 i j hi hj hij
  exact ⟨w, hyw, fun hxw => hanti w hxw hyw hcw s hxs hsy hcs hsw.symm, hwx, hcw⟩

/-! ## Part 3 — Finset helpers -/

lemma three_le_card {α : Type*} [DecidableEq α] {s : Finset α} {a b c : α}
    (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    3 ≤ s.card := by
  have hsub : ({a, b, c} : Finset α) ⊆ s := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl <;> assumption
  calc 3 = ({a, b, c} : Finset α).card := (Finset.card_eq_three.mpr ⟨a, b, c, hab, hac, hbc, rfl⟩).symm
    _ ≤ s.card := Finset.card_le_card hsub

/-- A fibre of a proper colouring inside a set with no independent triple has size `≤ 2`. -/
lemma fiber_le_two {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (f : Fin n → ℕ)
    (hprop : ∀ p ∈ S, ∀ q ∈ S, G.Adj p q → f p ≠ f q)
    (htri : ∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, p ≠ q → p ≠ r → q ≠ r →
      ¬ G.Adj p q → ¬ G.Adj p r → ¬ G.Adj q r → False)
    (c : ℕ) : (S.filter (fun z => f z = c)).card ≤ 2 := by
  by_contra h3
  obtain ⟨T, hTS, hT⟩ := Finset.exists_subset_card_eq (show 3 ≤ (S.filter (fun z => f z = c)).card by omega)
  obtain ⟨p, q, r, hpq, hpr, hqr, rfl⟩ := Finset.card_eq_three.mp hT
  have hp := Finset.mem_filter.mp (hTS (show p ∈ ({p, q, r} : Finset (Fin n)) by simp))
  have hq := Finset.mem_filter.mp (hTS (show q ∈ ({p, q, r} : Finset (Fin n)) by simp))
  have hr := Finset.mem_filter.mp (hTS (show r ∈ ({p, q, r} : Finset (Fin n)) by simp))
  exact htri p hp.1 q hq.1 r hr.1 hpq hpr hqr
    (fun h => hprop p hp.1 q hq.1 h (hp.2.trans hq.2.symm))
    (fun h => hprop p hp.1 r hr.1 h (hp.2.trans hr.2.symm))
    (fun h => hprop q hq.1 r hr.1 h (hq.2.trans hr.2.symm))

/-- **No `C_4` in the complement of `N(x)`**: if `z ∈ N(x)` misses exactly the adjacent pair
`a, b` of `N(x)`, and `a, b` both miss nothing in `N(x)` except `z` and one common vertex `w`, we
get a contradiction (colour `G - x - z`: the colour of `a` and of `b` must both sit on `w`). -/
lemma no_C4_nat {n k : ℕ} (hk : 2 ≤ k) (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (k - 1))
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable (k - 2))
    {x z a b w : Fin n} (hxz : G.Adj x z) (hxa : G.Adj x a) (hxb : G.Adj x b)
    (haz : a ≠ z) (hbz : b ≠ z) (hza : ¬ G.Adj z a) (hzb : ¬ G.Adj z b) (hab : G.Adj a b)
    (ha_all : ∀ s, G.Adj x s → s ≠ a → s ≠ z → s ≠ w → G.Adj a s)
    (hb_all : ∀ s, G.Adj x s → s ≠ b → s ≠ z → s ≠ w → G.Adj b s) : False := by
  obtain ⟨col, h1, h2⟩ := nat_coloring_of_edge G hdbl hxz
  have hax : a ≠ x := hxa.ne'
  have hbx : b ≠ x := hxb.ne'
  obtain ⟨v, hxv, hzv, hcv⟩ := common_color_nat hk G hnot hxz col h1 h2 (col a) (h1 a hax haz)
  obtain ⟨v', hxv', hzv', hcv'⟩ := common_color_nat hk G hnot hxz col h1 h2 (col b) (h1 b hbx hbz)
  have hvw : v = w := by
    by_contra hvw
    have hva : v ≠ a := fun h => hza (h ▸ hzv)
    exact h2 a v hax haz hxv.ne' hzv.ne' (ha_all v hxv hva hzv.ne' hvw) hcv.symm
  have hv'w : v' = w := by
    by_contra hvw
    have hva : v' ≠ b := fun h => hzb (h ▸ hzv')
    exact h2 b v' hbx hbz hxv'.ne' hzv'.ne' (hb_all v' hxv' hva hzv'.ne' hvw) hcv'.symm
  have : col a = col b := by rw [← hcv, ← hcv', hvw, hv'w]
  exact h2 a b hax haz hbx hbz hab this

/-! ## Part 4 — Main theorem: neighbours of a degree-`(k + 1)` vertex have degree `≥ k + 4` -/

/-- **Main Theorem (`dc_deg_kp1_nbr_deg_ge_kp4`, Rolek–Song 2017 Thm 1.4 / Cor 1.5, all `k ≥ 4`)**:
in a `k`-chromatic double-critical graph without isolated vertices, if `deg(x) = k + 1` and `x`
is not an apex, then **every neighbour `y` of `x` has `deg(y) ≥ k + 4`**. In particular no vertex of
degree `k + 1` is adjacent to a vertex of degree `k + 1` or `k + 2` (no claw-freeness needed). -/
theorem dc_deg_kp1_nbr_deg_ge_kp4 {n k : ℕ} (hk : 4 ≤ k) (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (k - 1))
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable (k - 2))
    (hno_iso : ∀ v : Fin n, ∃ w : Fin n, G.Adj v w)
    {x y : Fin n} (hxy : G.Adj x y)
    (hdx : (Finset.univ.filter (fun z : Fin n => G.Adj x z)).card = k + 1)
    (hnon_apex : ∃ b : Fin n, b ≠ x ∧ ¬ G.Adj x b) :
    k + 4 ≤ (Finset.univ.filter (fun z : Fin n => G.Adj y z)).card := by
  ------------------------------------------------------------------ non-neighbour sets
  obtain ⟨non, hnon⟩ : ∃ non : Fin n → Finset (Fin n),
      ∀ z s, s ∈ non z ↔ G.Adj x s ∧ s ≠ z ∧ ¬ G.Adj z s :=
    ⟨fun z => Finset.univ.filter (fun s : Fin n => G.Adj x s ∧ s ≠ z ∧ ¬ G.Adj z s),
     fun z s => by simp⟩
  have hnon_eq : ∀ z, non z = Finset.univ.filter (fun s : Fin n => G.Adj x s ∧ s ≠ z ∧ ¬ G.Adj z s) :=
    fun z => Finset.ext fun s => by rw [hnon]; simp
  have hle2 : ∀ z, G.Adj x z → (non z).card ≤ 2 := fun z hxz => by
    rw [hnon_eq]; exact non_nbr_deg_le_two (by omega) G hnot hdbl hdx hxz
  have hne1 : ∀ z, G.Adj x z → (non z).card ≠ 1 := fun z hxz h1 => by
    obtain ⟨s, hs⟩ := Finset.card_eq_one.mp h1
    have hsm : s ∈ non z := by rw [hs]; simp
    obtain ⟨hxs, hsz, hnzs⟩ := (hnon z s).mp hsm
    refine no_non_nbr_deg_one (by omega) G hnot hdbl hxs hxz hsz.symm (fun h => hnzs h.symm) ?_
    intro w hxw hwz hws
    by_contra hzw
    have : w ∈ non z := (hnon z w).mpr ⟨hxw, hwz, hzw⟩
    rw [hs] at this
    exact hws (Finset.mem_singleton.mp this)
  have hcard2 : ∀ z, G.Adj x z → (non z).Nonempty → (non z).card = 2 := fun z hxz hne => by
    have := hle2 z hxz; have := hne1 z hxz; have := hne.card_pos; omega
  -- No independent triple inside `N(x)`.
  have htriple : ∀ p q r, G.Adj x p → G.Adj x q → G.Adj x r → p ≠ q → p ≠ r → q ≠ r →
      ¬ G.Adj p q → ¬ G.Adj p r → ¬ G.Adj q r → False := by
    intro p q r hp hq hr hpq hpr hqr npq npr nqr
    refine no_non_nbr_C3 (by omega) G hnot hdbl (u := x) (a := q) (b := r) (c := p) hq hr
      hqr.symm nqr (fun h => npq h.symm) ?_
    intro z hxz hzq hzr hzp
    by_contra hrz
    have h3 := three_le_card ((hnon r p).mpr ⟨hp, hpr, fun h => npr h.symm⟩)
      ((hnon r q).mpr ⟨hq, hqr, fun h => nqr h.symm⟩) ((hnon r z).mpr ⟨hxz, hzr, hrz⟩)
      hpq (fun h => hzp h.symm) (fun h => hzq h.symm)
    have := hle2 r hr; omega
  ------------------------------------------------------------------ an edge outside `N[x]`
  obtain ⟨b0, hb0x, hnb0⟩ := hnon_apex
  have hedge : ∃ b2, G.Adj b0 b2 ∧ b2 ≠ x ∧ ¬ G.Adj x b2 := by
    by_contra hno
    push Not at hno
    obtain ⟨w, hb0w⟩ := hno_iso b0
    obtain ⟨col0, hc1, hc2⟩ := nat_coloring_of_edge G hdbl hb0w
    have hxw : x ≠ w := fun h => hnb0 (by rw [h]; exact hb0w.symm)
    obtain ⟨z, hb0z, hwz, hcz⟩ := common_color_nat (by omega) G hnot hb0w col0 hc1 hc2 (col0 x)
      (hc1 x hb0x.symm hxw)
    have hzx : z ≠ x := fun h => hnb0 (by rw [← h]; exact hb0z.symm)
    exact hc2 x z hb0x.symm hxw hb0z.ne' hwz.ne' (hno z hb0z hzx) hcz.symm
  obtain ⟨b2, hb0b2, hb2x, hnb2⟩ := hedge
  ------------------------------------------------------------------ `≥ 8` non-isolated vertices
  set Nx := Finset.univ.filter (fun z : Fin n => G.Adj x z) with hNx
  have hmemNx : ∀ z, z ∈ Nx ↔ G.Adj x z := fun z => by simp [hNx]
  set NI := Nx.filter (fun z => (non z).Nonempty) with hNI
  have hNI8 : 8 ≤ NI.card := by
    obtain ⟨col', hc1', hc2'⟩ := nat_coloring_of_edge G hdbl hb0b2
    have hdom : ∀ z, G.Adj x z → z ≠ b0 ∧ z ≠ b2 := fun z h =>
      ⟨fun e => hnb0 (by rw [← e]; exact h), fun e => hnb2 (by rw [← e]; exact h)⟩
    have hne_x : ∀ z, G.Adj x z → col' z ≠ col' x := fun z h =>
      (hc2' x z hb0x.symm hb2x.symm (hdom z h).1 (hdom z h).2 h).symm
    set Pd := Nx.filter (fun z => ∃ z' ∈ Nx, z' ≠ z ∧ col' z' = col' z) with hPd
    set Qd := Nx.filter (fun z => ¬ ∃ z' ∈ Nx, z' ≠ z ∧ col' z' = col' z) with hQd
    have hPQ : Pd.card + Qd.card = k + 1 := by
      rw [hPd, hQd, Finset.card_filter_add_card_filter_not]; exact hdx
    have himg_le : (Nx.image col').card ≤ k - 3 := by
      have hsub : Nx.image col' ⊆ (Finset.range (k - 2)).erase (col' x) := by
        intro c hc
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hc
        have hxz := (hmemNx z).mp hz
        exact Finset.mem_erase.mpr ⟨hne_x z hxz,
          Finset.mem_range.mpr (hc1' z (hdom z hxz).1 (hdom z hxz).2)⟩
      have := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_range.mpr (hc1' x hb0x.symm hb2x.symm)),
        Finset.card_range] at this
      omega
    have himg_split : Nx.image col' = Pd.image col' ∪ Qd.image col' := by
      rw [← Finset.image_union, hPd, hQd, Finset.filter_union_filter_not_eq]
    have hdisj : Disjoint (Pd.image col') (Qd.image col') := by
      rw [Finset.disjoint_left]
      intro c hcP hcQ
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hcP
      obtain ⟨q, hq, hqp⟩ := Finset.mem_image.mp hcQ
      have hp' := Finset.mem_filter.mp hp
      have hq' := Finset.mem_filter.mp hq
      have hpq : p ≠ q := by
        intro h; subst h; exact hq'.2 hp'.2
      exact hq'.2 ⟨p, hp'.1, hpq, hqp.symm⟩
    have hQinj : (Qd.image col').card = Qd.card := by
      refine Finset.card_image_of_injOn (fun q1 hq1 q2 hq2 he => ?_)
      by_contra hne
      exact (Finset.mem_filter.mp (Finset.mem_coe.mp hq1)).2
        ⟨q2, (Finset.mem_filter.mp (Finset.mem_coe.mp hq2)).1, fun h => hne h.symm, he.symm⟩
    have hPfib : Pd.card ≤ 2 * (Pd.image col').card := by
      refine Finset.card_le_mul_card_image Pd 2 (fun c _ => ?_)
      refine fiber_le_two G Pd col' (fun p hp q hq hpq => ?_) (fun p hp q hq r hr => ?_) c
      · have hxp := (hmemNx p).mp (Finset.mem_filter.mp hp).1
        have hxq := (hmemNx q).mp (Finset.mem_filter.mp hq).1
        exact hc2' p q (hdom p hxp).1 (hdom p hxp).2 (hdom q hxq).1 (hdom q hxq).2 hpq
      · exact htriple p q r ((hmemNx p).mp (Finset.mem_filter.mp hp).1)
          ((hmemNx q).mp (Finset.mem_filter.mp hq).1) ((hmemNx r).mp (Finset.mem_filter.mp hr).1)
    have hcard_union : (Nx.image col').card = (Pd.image col').card + (Qd.image col').card := by
      rw [himg_split, Finset.card_union_of_disjoint hdisj]
    have hPd8 : 8 ≤ Pd.card := by omega
    have hPd_NI : Pd ⊆ NI := by
      intro z hz
      obtain ⟨hzN, z', hz'N, hz'z, hcol⟩ := Finset.mem_filter.mp hz
      have hxz := (hmemNx z).mp hzN
      have hxz' := (hmemNx z').mp hz'N
      refine Finset.mem_filter.mpr ⟨hzN, ⟨z', (hnon z z').mpr ⟨hxz', hz'z, fun h => ?_⟩⟩⟩
      exact hc2' z z' (hdom z hxz).1 (hdom z hxz).2 (hdom z' hxz').1 (hdom z' hxz').2 h hcol.symm
    exact hPd8.trans (Finset.card_le_card hPd_NI)
  ------------------------------------------------------------------ degree decomposition of `y`
  set cn := Finset.univ.filter (fun z : Fin n => G.Adj x z ∧ G.Adj y z) with hcn
  set R := Finset.univ.filter (fun w : Fin n => G.Adj y w ∧ ¬ G.Adj x w ∧ w ≠ x) with hR
  have hmemcn : ∀ z, z ∈ cn ↔ G.Adj x z ∧ G.Adj y z := fun z => by simp [hcn]
  have hmemR : ∀ w, w ∈ R ↔ G.Adj y w ∧ ¬ G.Adj x w ∧ w ≠ x := fun w => by simp [hR]
  have hdegy : 1 + cn.card + R.card ≤ (Finset.univ.filter (fun z : Fin n => G.Adj y z)).card := by
    have hdisj : Disjoint cn R := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      exact ((hmemR z).mp hz2).2.1 ((hmemcn z).mp hz1).1
    have hxnot : x ∉ cn ∪ R := by
      intro h
      rcases Finset.mem_union.mp h with h | h
      · exact G.loopless.irrefl x ((hmemcn x).mp h).1
      · exact ((hmemR x).mp h).2.2 rfl
    have hsub : insert x (cn ∪ R) ⊆ Finset.univ.filter (fun z : Fin n => G.Adj y z) := by
      intro z hz
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rcases Finset.mem_insert.mp hz with h | h
      · rw [h]; exact hxy.symm
      · rcases Finset.mem_union.mp h with h | h
        · exact ((hmemcn z).mp h).2
        · exact ((hmemR z).mp h).1
    have := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hxnot, Finset.card_union_of_disjoint hdisj] at this
    omega
  have hcn_non : cn.card + (non y).card = k := by
    have hpart : cn ∪ non y = Nx.erase y := by
      ext z
      rw [Finset.mem_union, hmemcn, hnon, Finset.mem_erase, hmemNx]
      constructor
      · rintro (⟨hxz, hyz⟩ | ⟨hxz, hzy, _⟩)
        · exact ⟨hyz.ne', hxz⟩
        · exact ⟨hzy, hxz⟩
      · rintro ⟨hzy, hxz⟩
        by_cases hyz : G.Adj y z
        · exact Or.inl ⟨hxz, hyz⟩
        · exact Or.inr ⟨hxz, hzy, hyz⟩
    have hdisj : Disjoint cn (non y) := by
      rw [Finset.disjoint_left]
      intro z h1 h2
      exact ((hnon y z).mp h2).2.2 ((hmemcn z).mp h1).2
    have h1 := congrArg Finset.card hpart
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem ((hmemNx y).mpr hxy)] at h1
    omega
  ------------------------------------------------------------------ the colouring of `G - x - y`
  obtain ⟨col, h1, h2⟩ := nat_coloring_of_edge G hdbl hxy
  have hF1 := common_color_nat (by omega) G hnot hxy col h1 h2
  have hcov := cover_of_anticomplete (by omega) G hnot hxy col h1 h2
  have hR_ge : ∀ Gd : Finset (Fin n), Set.InjOn col ↑Gd →
      (∀ z ∈ Gd, ∃ w ∈ R, col w = col z) → Gd.card ≤ R.card := by
    intro Gd hinj hcovd
    have hsub : Gd.image col ⊆ R.image col := by
      intro c hc
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hc
      obtain ⟨w, hw, hcw⟩ := hcovd z hz
      exact Finset.mem_image.mpr ⟨w, hw, hcw⟩
    calc Gd.card = (Gd.image col).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (R.image col).card := Finset.card_le_card hsub
      _ ≤ R.card := Finset.card_image_le
  have hne_xy : ∀ z, G.Adj x z → G.Adj y z → z ≠ x ∧ z ≠ y := fun z hxz hyz => ⟨hxz.ne', hyz.ne'⟩
  have hnon_y : (non y).card = 0 ∨ (non y).card = 2 := by
    have := hle2 y hxy; have := hne1 y hxy; omega
  rcases hnon_y with h0 | h2y
  · ---------------------------------------------------------------- Case 2: `y` local apex
    have hall_y : ∀ s, G.Adj x s → s ≠ y → G.Adj y s := by
      intro s hxs hsy
      by_contra hys
      have : s ∈ non y := (hnon y s).mpr ⟨hxs, hsy, hys⟩
      rw [Finset.card_eq_zero.mp h0] at this
      simp at this
    have hcn_card : cn.card = k := by omega
    set D := cn.filter (fun z => ∃ z', G.Adj x z' ∧ G.Adj y z' ∧ z' ≠ z ∧ col z' = col z) with hD
    set S := cn.filter (fun z => ¬ ∃ z', G.Adj x z' ∧ G.Adj y z' ∧ z' ≠ z ∧ col z' = col z) with hS
    have hmemD : ∀ z, z ∈ D ↔ (G.Adj x z ∧ G.Adj y z) ∧
        ∃ z', G.Adj x z' ∧ G.Adj y z' ∧ z' ≠ z ∧ col z' = col z := fun z => by
      rw [hD, Finset.mem_filter, hmemcn]
    have hmemS : ∀ z, z ∈ S ↔ (G.Adj x z ∧ G.Adj y z) ∧
        ¬ ∃ z', G.Adj x z' ∧ G.Adj y z' ∧ z' ≠ z ∧ col z' = col z := fun z => by
      rw [hS, Finset.mem_filter, hmemcn]
    have hDS : D.card + S.card = k := by
      rw [hD, hS, Finset.card_filter_add_card_filter_not]; exact hcn_card
    have himg : (cn.image col).card = k - 2 := by
      have heq : cn.image col = Finset.range (k - 2) := by
        ext c
        rw [Finset.mem_image, Finset.mem_range]
        constructor
        · rintro ⟨z, hz, rfl⟩
          obtain ⟨hxz, hyz⟩ := (hmemcn z).mp hz
          exact h1 z hxz.ne' hyz.ne'
        · intro hc
          obtain ⟨z, hxz, hyz, hcz⟩ := hF1 c hc
          exact ⟨z, (hmemcn z).mpr ⟨hxz, hyz⟩, hcz⟩
      rw [heq, Finset.card_range]
    have himg_split : cn.image col = D.image col ∪ S.image col := by
      rw [← Finset.image_union, hD, hS, Finset.filter_union_filter_not_eq]
    have hdisj : Disjoint (D.image col) (S.image col) := by
      rw [Finset.disjoint_left]
      intro c hcD hcS
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hcD
      obtain ⟨q, hq, hqp⟩ := Finset.mem_image.mp hcS
      have hp' := (hmemD p).mp hp
      have hq' := (hmemS q).mp hq
      have hpq : p ≠ q := by intro h; subst h; exact hq'.2 hp'.2
      exact hq'.2 ⟨p, hp'.1.1, hp'.1.2, hpq, hqp.symm⟩
    have hSinj : Set.InjOn col ↑S := by
      intro q1 hq1 q2 hq2 he
      by_contra hne
      have hq1' := (hmemS q1).mp (Finset.mem_coe.mp hq1)
      have hq2' := (hmemS q2).mp (Finset.mem_coe.mp hq2)
      exact hq1'.2 ⟨q2, hq2'.1.1, hq2'.1.2, fun h => hne h.symm, he.symm⟩
    have hSimg : (S.image col).card = S.card := Finset.card_image_of_injOn hSinj
    have hprop_cn : ∀ p ∈ cn, ∀ q ∈ cn, G.Adj p q → col p ≠ col q := by
      intro p hp q hq hpq
      obtain ⟨hxp, hyp⟩ := (hmemcn p).mp hp
      obtain ⟨hxq, hyq⟩ := (hmemcn q).mp hq
      exact h2 p q hxp.ne' hyp.ne' hxq.ne' hyq.ne' hpq
    have htri_cn : ∀ p ∈ cn, ∀ q ∈ cn, ∀ r ∈ cn, p ≠ q → p ≠ r → q ≠ r →
        ¬ G.Adj p q → ¬ G.Adj p r → ¬ G.Adj q r → False := fun p hp q hq r hr =>
      htriple p q r ((hmemcn p).mp hp).1 ((hmemcn q).mp hq).1 ((hmemcn r).mp hr).1
    have hDsub : D ⊆ cn := Finset.filter_subset _ _
    have hDfib_le : D.card ≤ 2 * (D.image col).card := by
      refine Finset.card_le_mul_card_image D 2 (fun c _ => ?_)
      exact fiber_le_two G D col (fun p hp q hq => hprop_cn p (hDsub hp) q (hDsub hq))
        (fun p hp q hq r hr => htri_cn p (hDsub hp) q (hDsub hq) r (hDsub hr)) c
    have hDfib_ge : 2 * (D.image col).card ≤ D.card := by
      rw [Finset.card_eq_sum_card_image col D]
      calc 2 * (D.image col).card = ∑ _c ∈ D.image col, 2 := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
        _ ≤ ∑ c ∈ D.image col, (D.filter (fun z => col z = c)).card := by
          refine Finset.sum_le_sum (fun c hc => ?_)
          obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hc
          obtain ⟨hzc, z', hxz', hyz', hz'z, hcz'⟩ := (hmemD z).mp hz
          have hz'D : z' ∈ D := (hmemD z').mpr ⟨⟨hxz', hyz'⟩, z, hzc.1, hzc.2, hz'z.symm, hcz'.symm⟩
          have hsub2 : ({z, z'} : Finset (Fin n)) ⊆ D.filter (fun w => col w = col z) := by
            intro t ht
            simp only [Finset.mem_insert, Finset.mem_singleton] at ht
            rcases ht with rfl | rfl
            · exact Finset.mem_filter.mpr ⟨hz, rfl⟩
            · exact Finset.mem_filter.mpr ⟨hz'D, hcz'⟩
          have := Finset.card_le_card hsub2
          rwa [Finset.card_pair hz'z.symm] at this
    have hcard_union : (cn.image col).card = (D.image col).card + (S.image col).card := by
      rw [himg_split, Finset.card_union_of_disjoint hdisj]
    have hD4 : D.card = 4 := by omega
    have hDimg2 : (D.image col).card = 2 := by omega
    -- non-isolated singletons
    set NS := S.filter (fun z => (non z).Nonempty) with hNS
    have hNS4 : 4 ≤ NS.card := by
      have hsub : NI ⊆ D ∪ NS := by
        intro z hz
        obtain ⟨hzN, hne⟩ := Finset.mem_filter.mp hz
        have hxz := (hmemNx z).mp hzN
        have hzy : z ≠ y := by
          intro h; rw [h, Finset.card_eq_zero.mp h0] at hne; exact Finset.not_nonempty_empty hne
        have hzcn : z ∈ cn := (hmemcn z).mpr ⟨hxz, hall_y z hxz hzy⟩
        by_cases hzD : z ∈ D
        · exact Finset.mem_union.mpr (Or.inl hzD)
        · refine Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨?_, hne⟩))
          rw [hS]; rw [hD] at hzD
          exact Finset.mem_filter.mpr ⟨hzcn, fun h => hzD (Finset.mem_filter.mpr ⟨hzcn, h⟩)⟩
      have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      omega
    set Good2 := S.filter (fun z => ∃ s ∈ S, s ≠ z ∧ ¬ G.Adj z s) with hGood2
    have hGood2_le : Good2.card ≤ R.card := by
      refine hR_ge Good2 (hSinj.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))) ?_
      intro z hz
      obtain ⟨hzS, s, hsS, hsz, hnzs⟩ := Finset.mem_filter.mp hz
      have hzS' := (hmemS z).mp hzS
      have hsS' := (hmemS s).mp hsS
      have hczs : col z ≠ col s := fun he => hzS'.2 ⟨s, hsS'.1.1, hsS'.1.2, hsz, he.symm⟩
      obtain ⟨w, hyw, hnxw, hwx, hcw⟩ := hcov (col z) (col s)
        (h1 z hzS'.1.1.ne' hzS'.1.2.ne') (h1 s hsS'.1.1.ne' hsS'.1.2.ne') hczs (by
          intro z' hxz' hyz' hcz' s' hxs' hs'y hcs'
          have hz'z : z' = z := by
            by_contra hne; exact hzS'.2 ⟨z', hxz', hyz', hne, hcz'⟩
          have hs's : s' = s := by
            by_contra hne
            exact hsS'.2 ⟨s', hxs', hall_y s' hxs' hs'y, hne, hcs'⟩
          rw [hz'z, hs's]; exact hnzs)
      exact ⟨w, (hmemR w).mpr ⟨hyw, hnxw, hwx⟩, hcw⟩
    -- at most two bad non-isolated singletons
    obtain ⟨d1, hd1⟩ : D.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨⟨hxd1, hyd1⟩, d1', hxd1', hyd1', hd1'd1, hcd1'⟩ := (hmemD d1).mp hd1
    have hd1'D : d1' ∈ D := (hmemD d1').mpr ⟨⟨hxd1', hyd1'⟩, d1, hxd1, hyd1, hd1'd1.symm, hcd1'.symm⟩
    have hnadj_d1 : ¬ G.Adj d1 d1' := fun h =>
      h2 d1 d1' hxd1.ne' hyd1.ne' hxd1'.ne' hyd1'.ne' h hcd1'.symm
    have hSD : ∀ z, z ∈ S → z ∉ D := fun z hzS hzD => ((hmemS z).mp hzS).2 ((hmemD z).mp hzD).2
    have hbad_gen : ∀ d1 d1', d1 ∈ D → d1' ∈ D → d1' ≠ d1 → col d1' = col d1 →
        NS.filter (fun z => z ∉ Good2) ⊆
        ((non d1).filter (fun z => z ∈ S)) ∪ ((non d1').filter (fun z => z ∈ S)) := by
      intro d1 d1' hd1 hd1'D hd1'd1 hcd1'
      obtain ⟨hxd1, hyd1⟩ := ((hmemD d1).mp hd1).1
      obtain ⟨hxd1', hyd1'⟩ := ((hmemD d1').mp hd1'D).1
      have hnadj_d1 : ¬ G.Adj d1 d1' := fun h =>
        h2 d1 d1' hxd1.ne' hyd1.ne' hxd1'.ne' hyd1'.ne' h hcd1'.symm
      intro z hz
      obtain ⟨hzNS, hzG⟩ := Finset.mem_filter.mp hz
      obtain ⟨hzS, hne⟩ := Finset.mem_filter.mp hzNS
      have hzS' := (hmemS z).mp hzS
      have hxz := hzS'.1.1
      have hyz := hzS'.1.2
      have hc2 := hcard2 z hxz hne
      -- every non-neighbour of `z` lies in `D`
      have hnonD : ∀ s ∈ non z, s ∈ D := by
        intro s hs
        obtain ⟨hxs, hsz, hnzs⟩ := (hnon z s).mp hs
        have hsy : s ≠ y := fun h => hnzs (h ▸ hyz.symm)
        have hscn : s ∈ cn := (hmemcn s).mpr ⟨hxs, hall_y s hxs hsy⟩
        by_contra hsD
        have hsS : s ∈ S := by
          rw [hS]; rw [hD] at hsD
          exact Finset.mem_filter.mpr ⟨hscn, fun h => hsD (Finset.mem_filter.mpr ⟨hscn, h⟩)⟩
        exact hzG (Finset.mem_filter.mpr ⟨hzS, s, hsS, hsz, hnzs⟩)
      by_contra hnot_in
      have hzd1 : z ≠ d1 := fun h => hSD z hzS (by rw [h]; exact hd1)
      have hzd1' : z ≠ d1' := fun h => hSD z hzS (by rw [h]; exact hd1'D)
      have had1 : G.Adj d1 z := by
        by_contra h
        exact hnot_in (Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨(hnon d1 z).mpr ⟨hxz, hzd1, h⟩, hzS⟩)))
      have had1' : G.Adj d1' z := by
        by_contra h
        exact hnot_in (Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨(hnon d1' z).mpr ⟨hxz, hzd1', h⟩, hzS⟩)))
      obtain ⟨s1, s2, hs12, hnz⟩ := Finset.card_eq_two.mp hc2
      have hs1 : s1 ∈ non z := by rw [hnz]; simp
      have hs2 : s2 ∈ non z := by rw [hnz]; simp
      obtain ⟨hxs1, hs1z, hnzs1⟩ := (hnon z s1).mp hs1
      obtain ⟨hxs2, hs2z, hnzs2⟩ := (hnon z s2).mp hs2
      have hs1D := hnonD s1 hs1
      have hs2D := hnonD s2 hs2
      have hys1 := ((hmemD s1).mp hs1D).1.2
      have hys2 := ((hmemD s2).mp hs2D).1.2
      -- colours of `s1, s2` differ from `col d1`
      have hcol_ne : ∀ s ∈ non z, s ∈ D → col s ≠ col d1 := by
        intro s hs hsD he
        obtain ⟨hxs, hsz, hnzs⟩ := (hnon z s).mp hs
        have hys := ((hmemD s).mp hsD).1.2
        have hsd1 : s ≠ d1 := fun h => hnzs (h ▸ had1.symm)
        have hsd1' : s ≠ d1' := fun h => hnzs (h ▸ had1'.symm)
        exact htriple s d1 d1' hxs hxd1 hxd1' hsd1 hsd1' hd1'd1.symm
          (fun h => h2 s d1 hxs.ne' hys.ne' hxd1.ne' hyd1.ne' h he)
          (fun h => h2 s d1' hxs.ne' hys.ne' hxd1'.ne' hyd1'.ne' h (he.trans hcd1'.symm))
          hnadj_d1
      have hmem_er : ∀ s ∈ non z, col s ∈ (D.image col).erase (col d1) := fun s hs =>
        Finset.mem_erase.mpr ⟨hcol_ne s hs (hnonD s hs), Finset.mem_image.mpr ⟨s, hnonD s hs, rfl⟩⟩
      have hcard_er : ((D.image col).erase (col d1)).card = 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_image.mpr ⟨d1, hd1, rfl⟩), hDimg2]
      have hcs12 : col s1 = col s2 :=
        Finset.card_le_one.mp (le_of_eq hcard_er) _ (hmem_er s1 hs1) _ (hmem_er s2 hs2)
      exact htriple z s1 s2 hxz hxs1 hxs2 hs1z.symm hs2z.symm hs12 hnzs1 hnzs2
        (fun h => h2 s1 s2 hxs1.ne' hys1.ne' hxs2.ne' hys2.ne' h hcs12)
    have hbad := hbad_gen d1 d1' hd1 hd1'D hd1'd1 hcd1'
    have hle1 : ∀ d d', G.Adj x d → d' ∈ non d → d' ∉ S →
        ((non d).filter (fun z => z ∈ S)).card ≤ 1 := by
      intro d d' hxd hd' hd'S
      have hsub : (non d).filter (fun z => z ∈ S) ⊆ (non d).erase d' := by
        intro z hz
        obtain ⟨hz1, hz2⟩ := Finset.mem_filter.mp hz
        exact Finset.mem_erase.mpr ⟨fun h => hd'S (h ▸ hz2), hz1⟩
      have := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hd'] at this
      have := hle2 d hxd
      omega
    have hb1 := hle1 d1 d1' hxd1 ((hnon d1 d1').mpr ⟨hxd1', hd1'd1, hnadj_d1⟩)
      (fun h => hSD d1' h hd1'D)
    have hb2 := hle1 d1' d1 hxd1' ((hnon d1' d1).mpr ⟨hxd1, hd1'd1.symm, fun h => hnadj_d1 h.symm⟩)
      (fun h => hSD d1 h hd1)
    have hbad_le : (NS.filter (fun z => z ∉ Good2)).card ≤ 2 :=
      ((Finset.card_le_card hbad).trans (Finset.card_union_le _ _)).trans (by omega)
    have hgood_sub : NS.filter (fun z => z ∈ Good2) ⊆ Good2 := fun z hz => (Finset.mem_filter.mp hz).2
    have hsplitNS := Finset.card_filter_add_card_filter_not (s := NS) (fun z => z ∈ Good2)
    have hgsub := Finset.card_le_card hgood_sub
    have hGood3 : 3 ≤ Good2.card := by
      by_cases hb1 : (NS.filter (fun z => z ∉ Good2)).card ≤ 1
      · omega
      have hbad2 : (NS.filter (fun z => z ∉ Good2)).card = 2 := by omega
      obtain ⟨g, hg⟩ : (NS.filter (fun z => z ∈ Good2)).Nonempty := Finset.card_pos.mp (by omega)
      have hgG : g ∈ Good2 := (Finset.mem_filter.mp hg).2
      obtain ⟨hgS, s, hsS, hsg, hngs⟩ := Finset.mem_filter.mp hgG
      have hgS' := (hmemS g).mp hgS
      have hsS' := (hmemS s).mp hsS
      have hsG : s ∈ Good2 :=
        Finset.mem_filter.mpr ⟨hsS, g, hgS, hsg.symm, fun h => hngs h.symm⟩
      have hsnon : s ∈ non g := (hnon g s).mpr ⟨hsS'.1.1, hsg, hngs⟩
      have hc2g := hcard2 g hgS'.1.1 ⟨s, hsnon⟩
      obtain ⟨p, hp, hps⟩ := Finset.exists_mem_ne (by omega : 1 < (non g).card) s
      obtain ⟨hxp, hpg, hngp⟩ := (hnon g p).mp hp
      have hpy : p ≠ y := fun h => hngp (h ▸ hgS'.1.2.symm)
      have hpcn : p ∈ cn := (hmemcn p).mpr ⟨hxp, hall_y p hxp hpy⟩
      by_cases hpS : p ∈ S
      · have hpG : p ∈ Good2 :=
          Finset.mem_filter.mpr ⟨hpS, g, hgS, hpg.symm, fun h => hngp h.symm⟩
        exact three_le_card hgG hsG hpG hsg.symm hpg.symm hps.symm
      · have hpD : p ∈ D := by
          by_contra hpD
          apply hpS
          rw [hS]; rw [hD] at hpD
          exact Finset.mem_filter.mpr ⟨hpcn, fun h => hpD (Finset.mem_filter.mpr ⟨hpcn, h⟩)⟩
        obtain ⟨⟨hxp', hyp'⟩, p', hxp'', hyp'', hp'p, hcp'⟩ := (hmemD p).mp hpD
        have hp'D : p' ∈ D :=
          (hmemD p').mpr ⟨⟨hxp'', hyp''⟩, p, hxp', hyp', hp'p.symm, hcp'.symm⟩
        have hnpp' : ¬ G.Adj p p' := fun h =>
          h2 p p' hxp'.ne' hyp'.ne' hxp''.ne' hyp''.ne' h hcp'.symm
        have hA := hle1 p p' hxp' ((hnon p p').mpr ⟨hxp'', hp'p, hnpp'⟩) (fun h => hSD p' h hp'D)
        have hB := hle1 p' p hxp'' ((hnon p' p).mpr ⟨hxp', hp'p.symm, fun h => hnpp' h.symm⟩)
          (fun h => hSD p h hpD)
        have hsubAB := hbad_gen p p' hpD hp'D hp'p hcp'
        have hgA : g ∈ (non p).filter (fun z => z ∈ S) :=
          Finset.mem_filter.mpr ⟨(hnon p g).mpr ⟨hgS'.1.1, hpg.symm, fun h => hngp h.symm⟩, hgS⟩
        have heqAB : NS.filter (fun z => z ∉ Good2) =
            ((non p).filter (fun z => z ∈ S)) ∪ ((non p').filter (fun z => z ∈ S)) :=
          Finset.eq_of_subset_of_card_le hsubAB ((Finset.card_union_le _ _).trans (by omega))
        have hgbad : g ∈ NS.filter (fun z => z ∉ Good2) := by
          rw [heqAB]; exact Finset.mem_union_left _ hgA
        exact absurd hgG (Finset.mem_filter.mp hgbad).2
    omega
  · ---------------------------------------------------------------- Case 1: `y` has two non-neighbours
    have hcn_card : cn.card = k - 2 := by omega
    obtain ⟨a, b, hab_ne, hnon_ab⟩ := Finset.card_eq_two.mp h2y
    have ha := (hnon y a).mp (by rw [hnon_ab]; simp)
    have hb := (hnon y b).mp (by rw [hnon_ab]; simp)
    have hxa := ha.1
    have hxb := hb.1
    have hab : G.Adj a b := by
      by_contra h
      exact htriple y a b hxy hxa hxb ha.2.1.symm hb.2.1.symm hab_ne ha.2.2 hb.2.2 h
    have hsplit : ∀ s, G.Adj x s → s ≠ y → G.Adj y s ∨ s = a ∨ s = b := by
      intro s hxs hsy
      by_cases hys : G.Adj y s
      · exact Or.inl hys
      · have : s ∈ non y := (hnon y s).mpr ⟨hxs, hsy, hys⟩
        rw [hnon_ab] at this
        simp only [Finset.mem_insert, Finset.mem_singleton] at this
        exact Or.inr this
    have hca := h1 a hxa.ne' ha.2.1
    have hcb := h1 b hxb.ne' hb.2.1
    -- injectivity of `col` on `cn`
    have hinj : Set.InjOn col ↑cn := by
      have hrange : Finset.range (k - 2) ⊆ cn.image col := fun i hi => by
        obtain ⟨z, hxz, hyz, hcz⟩ := hF1 i (Finset.mem_range.mp hi)
        exact Finset.mem_image.mpr ⟨z, (hmemcn z).mpr ⟨hxz, hyz⟩, hcz⟩
      have hcard_img : (cn.image col).card = cn.card := by
        refine le_antisymm Finset.card_image_le ?_
        have := Finset.card_le_card hrange
        rw [Finset.card_range] at this
        omega
      exact Finset.card_image_iff.mp hcard_img
    have hinj' : ∀ z z', G.Adj x z → G.Adj y z → G.Adj x z' → G.Adj y z' → col z = col z' → z = z' :=
      fun z z' hxz hyz hxz' hyz' he =>
        hinj (Finset.mem_coe.mpr ((hmemcn z).mpr ⟨hxz, hyz⟩))
          (Finset.mem_coe.mpr ((hmemcn z').mpr ⟨hxz', hyz'⟩)) he
    obtain ⟨va, hxva, hyva, hcva⟩ := hF1 (col a) hca
    obtain ⟨vb, hxvb, hyvb, hcvb⟩ := hF1 (col b) hcb
    have hnava : ¬ G.Adj a va := fun h => h2 a va hxa.ne' ha.2.1 hxva.ne' hyva.ne' h hcva.symm
    have hnbvb : ¬ G.Adj b vb := fun h => h2 b vb hxb.ne' hb.2.1 hxvb.ne' hyvb.ne' h hcvb.symm
    have hcab : col a ≠ col b := h2 a b hxa.ne' ha.2.1 hxb.ne' hb.2.1 hab
    have hva_vb : va ≠ vb := fun h => hcab (by rw [← hcva, ← hcvb, h])
    have hva_a : va ≠ a := fun h => ha.2.2 (by rw [← h]; exact hyva)
    have hvb_b : vb ≠ b := fun h => hb.2.2 (by rw [← h]; exact hyvb)
    have hva_b : va ≠ b := fun h => hb.2.2 (by rw [← h]; exact hyva)
    have hvb_a : vb ≠ a := fun h => ha.2.2 (by rw [← h]; exact hyvb)
    have hya_ne : y ≠ va := hyva.ne
    have hyb_ne : y ≠ vb := hyvb.ne
    have hall_a : ∀ s, G.Adj x s → s ≠ a → s ≠ y → s ≠ va → G.Adj a s := by
      intro s hxs hsa hsy hsva
      by_contra has
      have h3 := three_le_card ((hnon a y).mpr ⟨hxy, ha.2.1.symm, fun h => ha.2.2 h.symm⟩)
        ((hnon a va).mpr ⟨hxva, hva_a, hnava⟩) ((hnon a s).mpr ⟨hxs, hsa, has⟩)
        hya_ne (fun h => hsy h.symm) (fun h => hsva h.symm)
      have := hle2 a hxa; omega
    have hall_b : ∀ s, G.Adj x s → s ≠ b → s ≠ y → s ≠ vb → G.Adj b s := by
      intro s hxs hsb hsy hsvb
      by_contra hbs
      have h3 := three_le_card ((hnon b y).mpr ⟨hxy, hb.2.1.symm, fun h => hb.2.2 h.symm⟩)
        ((hnon b vb).mpr ⟨hxvb, hvb_b, hnbvb⟩) ((hnon b s).mpr ⟨hxs, hsb, hbs⟩)
        hyb_ne (fun h => hsy h.symm) (fun h => hsvb h.symm)
      have := hle2 b hxb; omega
    -- `M` = non-isolated common neighbours; `|M| ≥ 5`
    set M := cn.filter (fun z => (non z).Nonempty) with hM
    have hmemM : ∀ z, z ∈ M ↔ (G.Adj x z ∧ G.Adj y z) ∧ (non z).Nonempty := fun z => by
      rw [hM, Finset.mem_filter, hmemcn]
    have hM5 : 5 ≤ M.card := by
      have hsub : NI ⊆ insert y (insert a (insert b M)) := by
        intro z hz
        obtain ⟨hzN, hne⟩ := Finset.mem_filter.mp hz
        have hxz := (hmemNx z).mp hzN
        by_cases hzy : z = y
        · exact Finset.mem_insert.mpr (Or.inl hzy)
        rcases hsplit z hxz hzy with hyz | rfl | rfl
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            ((hmemM z).mpr ⟨⟨hxz, hyz⟩, hne⟩)))
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      have h := Finset.card_le_card hsub
      have e1 := Finset.card_insert_le y (insert a (insert b M))
      have e2 := Finset.card_insert_le a (insert b M)
      have e3 := Finset.card_insert_le b M
      omega
    -- `Good` common neighbours: each yields a distinct colour of `N(y) \ N[x]`
    set Good := cn.filter (fun z => ∃ s, G.Adj x s ∧ G.Adj y s ∧ s ≠ z ∧ col s ≠ col a ∧
      col s ≠ col b ∧ ¬ G.Adj z s) with hGood
    have hmemGood : ∀ z, z ∈ Good ↔ (G.Adj x z ∧ G.Adj y z) ∧ ∃ s, G.Adj x s ∧ G.Adj y s ∧
        s ≠ z ∧ col s ≠ col a ∧ col s ≠ col b ∧ ¬ G.Adj z s := fun z => by
      rw [hGood, Finset.mem_filter, hmemcn]
    have hGood_le : Good.card ≤ R.card := by
      refine hR_ge Good (hinj.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))) ?_
      intro z hz
      obtain ⟨⟨hxz, hyz⟩, s, hxs, hys, hsz, hsa, hsb, hnzs⟩ := (hmemGood z).mp hz
      have hczs : col z ≠ col s := fun he => hsz (hinj' z s hxz hyz hxs hys he).symm
      obtain ⟨w, hyw, hnxw, hwx, hcw⟩ := hcov (col z) (col s) (h1 z hxz.ne' hyz.ne')
        (h1 s hxs.ne' hys.ne') hczs (by
          intro z' hxz' hyz' hcz' s' hxs' hs'y hcs'
          have hz'z : z' = z := hinj' z' z hxz' hyz' hxz hyz hcz'
          have hs's : s' = s := by
            rcases hsplit s' hxs' hs'y with hys' | rfl | rfl
            · exact hinj' s' s hxs' hys' hxs hys hcs'
            · exact absurd hcs'.symm hsa
            · exact absurd hcs'.symm hsb
          rw [hz'z, hs's]; exact hnzs)
      exact ⟨w, (hmemR w).mpr ⟨hyw, hnxw, hwx⟩, hcw⟩
    -- `T` = non-isolated common neighbours other than `va, vb`
    set T := M.filter (fun z => z ≠ va ∧ z ≠ vb) with hT
    have hmemT : ∀ z, z ∈ T ↔ ((G.Adj x z ∧ G.Adj y z) ∧ (non z).Nonempty) ∧ z ≠ va ∧ z ≠ vb :=
      fun z => by rw [hT, Finset.mem_filter, hmemM]
    have hT3 : M.card ≤ T.card + 2 := by
      have hsub : M ⊆ insert va (insert vb T) := by
        intro z hz
        by_cases h1' : z = va
        · exact Finset.mem_insert.mpr (Or.inl h1')
        by_cases h2' : z = vb
        · exact Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl h2'))
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          ((hmemT z).mpr ⟨(hmemM z).mp hz, h1', h2'⟩))
      have h := Finset.card_le_card hsub
      have e1 := Finset.card_insert_le va (insert vb T)
      have e2 := Finset.card_insert_le vb T
      omega
    have hz_ab : ∀ z, G.Adj x z → G.Adj y z → z ≠ va → z ≠ vb → G.Adj a z ∧ G.Adj b z :=
      fun z hxz hyz hzva hzvb =>
        ⟨hall_a z hxz (fun h => ha.2.2 (h ▸ hyz)) hyz.ne' hzva,
         hall_b z hxz (fun h => hb.2.2 (h ▸ hyz)) hyz.ne' hzvb⟩
    have hnon_cn : ∀ z, G.Adj y z → G.Adj a z → G.Adj b z → ∀ s ∈ non z, G.Adj y s := by
      intro z hyz haz hbz s hs
      obtain ⟨hxs, hsz, hnzs⟩ := (hnon z s).mp hs
      have hsy : s ≠ y := fun h => hnzs (h ▸ hyz.symm)
      rcases hsplit s hxs hsy with h | rfl | rfl
      · exact h
      · exact absurd haz.symm hnzs
      · exact absurd hbz.symm hnzs
    have hcol_ne_a : ∀ s, G.Adj x s → G.Adj y s → s ≠ va → col s ≠ col a := fun s hxs hys hsva he =>
      hsva (hinj' s va hxs hys hxva hyva (he.trans hcva.symm))
    have hcol_ne_b : ∀ s, G.Adj x s → G.Adj y s → s ≠ vb → col s ≠ col b := fun s hxs hys hsvb he =>
      hsvb (hinj' s vb hxs hys hxvb hyvb (he.trans hcvb.symm))
    have hGood5 : 5 ≤ Good.card := by
      by_cases hvab : G.Adj va vb
      · -- Case B: `va ∈ Good`, `vb ∈ Good`, at most one bad vertex in `T`
        have hab_va : G.Adj b va := hall_b va hxva hva_b hya_ne.symm hva_vb
        have hab_vb : G.Adj a vb := hall_a vb hxvb hvb_a hyb_ne.symm hva_vb.symm
        have hgood_v : ∀ v v' e, G.Adj x v → G.Adj y v → G.Adj x e → e ≠ v → ¬ G.Adj v e →
            G.Adj v v' → (∀ t, t ∈ non v → t ≠ e → t ≠ y ∧ t ≠ v' ∧ (t = a ∨ t = b → False)) →
            (∀ t, G.Adj x t → G.Adj y t → t ≠ v → t ≠ v' → col t ≠ col a ∧ col t ≠ col b) →
            v ∈ Good := by
          intro v v' e hxv hyv hxe hev hnve hvv' hprop hcolp
          have hc2 := hcard2 v hxv ⟨e, (hnon v e).mpr ⟨hxe, hev, hnve⟩⟩
          obtain ⟨t, ht, hte⟩ := Finset.exists_mem_ne (by omega : 1 < (non v).card) e
          obtain ⟨hxt, htv, hnvt⟩ := (hnon v t).mp ht
          obtain ⟨hty, htv', htab⟩ := hprop t ht hte
          have hyt : G.Adj y t := by
            rcases hsplit t hxt hty with h | h | h
            · exact h
            · exact absurd (Or.inl h) htab
            · exact absurd (Or.inr h) htab
          obtain ⟨hca', hcb'⟩ := hcolp t hxt hyt htv htv'
          exact (hmemGood v).mpr ⟨⟨hxv, hyv⟩, t, hxt, hyt, htv, hca', hcb', hnvt⟩
        have hva_good : va ∈ Good := by
          refine hgood_v va vb a hxva hyva hxa hva_a.symm (fun h => hnava h.symm) hvab ?_ ?_
          · intro t ht hta
            obtain ⟨hxt, htv, hnvt⟩ := (hnon va t).mp ht
            refine ⟨fun h => hnvt (h ▸ hyva.symm), fun h => hnvt (h ▸ hvab), ?_⟩
            rintro (h | h)
            · exact hta h
            · exact hnvt (h ▸ hab_va.symm)
          · intro t hxt hyt htva htvb
            exact ⟨hcol_ne_a t hxt hyt htva, hcol_ne_b t hxt hyt htvb⟩
        have hvb_good : vb ∈ Good := by
          refine hgood_v vb va b hxvb hyvb hxb hvb_b.symm (fun h => hnbvb h.symm) hvab.symm ?_ ?_
          · intro t ht htb
            obtain ⟨hxt, htv, hnvt⟩ := (hnon vb t).mp ht
            refine ⟨fun h => hnvt (h ▸ hyvb.symm), fun h => hnvt (h ▸ hvab.symm), ?_⟩
            rintro (h | h)
            · exact hnvt (h ▸ hab_vb.symm)
            · exact htb h
          · intro t hxt hyt htvb htva
            exact ⟨hcol_ne_a t hxt hyt htva, hcol_ne_b t hxt hyt htvb⟩
        have hbad_nz : ∀ z ∈ T, z ∉ Good → va ∈ non z ∧ vb ∈ non z := by
          intro z hzT hzG
          obtain ⟨⟨⟨hxz, hyz⟩, hne⟩, hzva, hzvb⟩ := (hmemT z).mp hzT
          obtain ⟨haz, hbz⟩ := hz_ab z hxz hyz hzva hzvb
          have hc2 := hcard2 z hxz hne
          have hall_nz : ∀ s ∈ non z, s = va ∨ s = vb := by
            intro s hs
            by_contra hno
            push Not at hno
            obtain ⟨hxs, hsz, hnzs⟩ := (hnon z s).mp hs
            have hys := hnon_cn z hyz haz hbz s hs
            exact hzG ((hmemGood z).mpr ⟨⟨hxz, hyz⟩, s, hxs, hys, hsz,
              hcol_ne_a s hxs hys hno.1, hcol_ne_b s hxs hys hno.2, hnzs⟩)
          have hsub : non z ⊆ {va, vb} := fun s hs => by
            rcases hall_nz s hs with h | h <;> simp [h]
          have heq : non z = {va, vb} :=
            Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hva_vb, hc2])
          exact ⟨by rw [heq]; simp, by rw [heq]; simp⟩
        have hbadT : T.filter (fun z => z ∉ Good) ⊆ (non va).erase a := by
          intro z hz
          obtain ⟨hzT, hzG⟩ := Finset.mem_filter.mp hz
          obtain ⟨⟨⟨hxz, hyz⟩, _⟩, hzva, _⟩ := (hmemT z).mp hzT
          obtain ⟨_, _, hnzva⟩ := (hnon z va).mp (hbad_nz z hzT hzG).1
          exact Finset.mem_erase.mpr ⟨fun h => ha.2.2 (h ▸ hyz),
            (hnon va z).mpr ⟨hxz, hzva, fun h => hnzva h.symm⟩⟩
        have hbad_le : (T.filter (fun z => z ∉ Good)).card ≤ 1 := by
          have := Finset.card_le_card hbadT
          rw [Finset.card_erase_of_mem ((hnon va a).mpr ⟨hxa, hva_a.symm, fun h => hnava h.symm⟩)] at this
          have := hle2 va hxva
          omega
        have hsub : insert va (insert vb (T.filter (fun z => z ∈ Good))) ⊆ Good := by
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz
          · exact hva_good
          rcases Finset.mem_insert.mp hz with rfl | hz
          · exact hvb_good
          exact (Finset.mem_filter.mp hz).2
        have hvaT : va ∉ insert vb (T.filter (fun z => z ∈ Good)) := by
          intro h
          rcases Finset.mem_insert.mp h with h | h
          · exact hva_vb h
          · exact ((hmemT va).mp (Finset.mem_filter.mp h).1).2.1 rfl
        have hvbT : vb ∉ T.filter (fun z => z ∈ Good) := fun h =>
          ((hmemT vb).mp (Finset.mem_filter.mp h).1).2.2 rfl
        have hc := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hvaT, Finset.card_insert_of_notMem hvbT] at hc
        have hsplitT := Finset.card_filter_add_card_filter_not (s := T) (fun z => z ∈ Good)
        by_cases hb0 : (T.filter (fun z => z ∉ Good)).card = 0
        · omega
        obtain ⟨u, hu⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hb0)
        obtain ⟨huT, huG⟩ := Finset.mem_filter.mp hu
        obtain ⟨hvau, hvbu⟩ := hbad_nz u huT huG
        obtain ⟨⟨⟨hxu, hyu⟩, _⟩, huva, huvb⟩ := (hmemT u).mp huT
        obtain ⟨g, hg⟩ : (T.filter (fun z => z ∈ Good)).Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨hgT, hgG⟩ := Finset.mem_filter.mp hg
        obtain ⟨⟨⟨hxg, hyg⟩, hneg⟩, hgva, hgvb⟩ := (hmemT g).mp hgT
        obtain ⟨_, s, hxs, hys, hsg, hsa, hsb, hngs⟩ := (hmemGood g).mp hgG
        have hsva : s ≠ va := fun h => hsa (h ▸ hcva)
        have hsvb : s ≠ vb := fun h => hsb (h ▸ hcvb)
        have hgnon_s : g ∈ non s := (hnon s g).mpr ⟨hxg, hsg.symm, fun h => hngs h.symm⟩
        have hsT : s ∈ T := (hmemT s).mpr ⟨⟨⟨hxs, hys⟩, ⟨g, hgnon_s⟩⟩, hsva, hsvb⟩
        have hga := hcol_ne_a g hxg hyg hgva
        have hgb := hcol_ne_b g hxg hyg hgvb
        have hsG : s ∈ Good := (hmemGood s).mpr
          ⟨⟨hxs, hys⟩, g, hxg, hyg, hsg.symm, hga, hgb, fun h => hngs h.symm⟩
        have hc2g := hcard2 g hxg hneg
        obtain ⟨p, hp, hps⟩ := Finset.exists_mem_ne (by omega : 1 < (non g).card) s
        obtain ⟨hxp, hpg, hngp⟩ := (hnon g p).mp hp
        obtain ⟨hag, hbg⟩ := hz_ab g hxg hyg hgva hgvb
        have hpy : p ≠ y := fun h => hngp (h ▸ hyg.symm)
        have hyp : G.Adj y p := by
          rcases hsplit p hxp hpy with h | h | h
          · exact h
          · exact absurd (h ▸ hag.symm) hngp
          · exact absurd (h ▸ hbg.symm) hngp
        have hgu : g ≠ u := fun h => huG (h ▸ hgG)
        have hpva : p ≠ va := by
          intro h
          rw [h] at hngp
          have e1 : g ∈ non va := (hnon va g).mpr ⟨hxg, hgva, fun h' => hngp h'.symm⟩
          have e2 : a ∈ non va := (hnon va a).mpr ⟨hxa, hva_a.symm, fun h' => hnava h'.symm⟩
          obtain ⟨_, _, hnuva⟩ := (hnon u va).mp hvau
          have e3 : u ∈ non va := (hnon va u).mpr ⟨hxu, huva, fun h' => hnuva h'.symm⟩
          have := three_le_card e1 e2 e3 (fun h' => ha.2.2 (h' ▸ hyg)) hgu
            (fun h' => ha.2.2 (h' ▸ hyu))
          have := hle2 va hxva; omega
        have hpvb : p ≠ vb := by
          intro h
          rw [h] at hngp
          have e1 : g ∈ non vb := (hnon vb g).mpr ⟨hxg, hgvb, fun h' => hngp h'.symm⟩
          have e2 : b ∈ non vb := (hnon vb b).mpr ⟨hxb, hvb_b.symm, fun h' => hnbvb h'.symm⟩
          obtain ⟨_, _, hnuvb⟩ := (hnon u vb).mp hvbu
          have e3 : u ∈ non vb := (hnon vb u).mpr ⟨hxu, huvb, fun h' => hnuvb h'.symm⟩
          have := three_le_card e1 e2 e3 (fun h' => hb.2.2 (h' ▸ hyg)) hgu
            (fun h' => hb.2.2 (h' ▸ hyu))
          have := hle2 vb hxvb; omega
        have hpT : p ∈ T := (hmemT p).mpr
          ⟨⟨⟨hxp, hyp⟩, ⟨g, (hnon p g).mpr ⟨hxg, hpg.symm, fun h => hngp h.symm⟩⟩⟩, hpva, hpvb⟩
        have hpG : p ∈ Good := (hmemGood p).mpr
          ⟨⟨hxp, hyp⟩, g, hxg, hyg, hpg.symm, hga, hgb, fun h => hngp h.symm⟩
        have h3 : 3 ≤ (T.filter (fun z => z ∈ Good)).card :=
          three_le_card (Finset.mem_filter.mpr ⟨hgT, hgG⟩) (Finset.mem_filter.mpr ⟨hsT, hsG⟩)
            (Finset.mem_filter.mpr ⟨hpT, hpG⟩) hsg.symm hpg.symm hps.symm
        omega
      · -- Case A: `va ≁ vb`; then `T ⊆ Good` and `|T| ≥ 4`
        have hall_va : ∀ s, G.Adj x s → s ≠ va → s ≠ a → s ≠ vb → G.Adj va s := by
          intro s hxs hsva hsa hsvb
          by_contra hvs
          have h3 := three_le_card ((hnon va a).mpr ⟨hxa, hva_a.symm, fun h => hnava h.symm⟩)
            ((hnon va vb).mpr ⟨hxvb, hva_vb.symm, hvab⟩) ((hnon va s).mpr ⟨hxs, hsva, hvs⟩)
            hvb_a.symm (fun h => hsa h.symm) (fun h => hsvb h.symm)
          have := hle2 va hxva; omega
        have hall_vb : ∀ s, G.Adj x s → s ≠ vb → s ≠ b → s ≠ va → G.Adj vb s := by
          intro s hxs hsvb hsb hsva
          by_contra hvs
          have h3 := three_le_card ((hnon vb b).mpr ⟨hxb, hvb_b.symm, fun h => hnbvb h.symm⟩)
            ((hnon vb va).mpr ⟨hxva, hva_vb, fun h => hvab h.symm⟩) ((hnon vb s).mpr ⟨hxs, hsvb, hvs⟩)
            hva_b.symm (fun h => hsb h.symm) (fun h => hsva h.symm)
          have := hle2 vb hxvb; omega
        -- non-neighbours of a vertex of `T` lie in `T`
        have hnonT : ∀ z ∈ T, ∀ s ∈ non z, s ∈ T := by
          intro z hz s hs
          obtain ⟨⟨⟨hxz, hyz⟩, _⟩, hzva, hzvb⟩ := (hmemT z).mp hz
          obtain ⟨haz, hbz⟩ := hz_ab z hxz hyz hzva hzvb
          obtain ⟨hxs, hsz, hnzs⟩ := (hnon z s).mp hs
          have hys := hnon_cn z hyz haz hbz s hs
          have hsva : s ≠ va := fun h => hnzs (h ▸ (hall_va z hxz hzva
            (fun h' => ha.2.2 (h' ▸ hyz)) hzvb).symm)
          have hsvb : s ≠ vb := fun h => hnzs (h ▸ (hall_vb z hxz hzvb
            (fun h' => hb.2.2 (h' ▸ hyz)) hzva).symm)
          exact (hmemT s).mpr ⟨⟨⟨hxs, hys⟩, ⟨z, (hnon s z).mpr ⟨hxz, hsz.symm, fun h => hnzs h.symm⟩⟩⟩,
            hsva, hsvb⟩
        have hTGood : T ⊆ Good := by
          intro z hz
          obtain ⟨⟨⟨hxz, hyz⟩, hne⟩, hzva, hzvb⟩ := (hmemT z).mp hz
          obtain ⟨s, hs⟩ := hne
          obtain ⟨hxs, hsz, hnzs⟩ := (hnon z s).mp hs
          obtain ⟨⟨⟨_, hys⟩, _⟩, hsva, hsvb⟩ := (hmemT s).mp (hnonT z hz s hs)
          exact (hmemGood z).mpr ⟨⟨hxz, hyz⟩, s, hxs, hys, hsz, hcol_ne_a s hxs hys hsva,
            hcol_ne_b s hxs hys hsvb, hnzs⟩
        have hT5 : 5 ≤ T.card := by
          by_contra hlt
          rcases (by omega : T.card = 3 ∨ T.card = 4) with hT3' | hT4'
          ·
            obtain ⟨p, q, r, hpq, hpr, hqr, hTeq⟩ := Finset.card_eq_three.mp hT3'
            have hpT : p ∈ T := by rw [hTeq]; simp
            have hqT : q ∈ T := by rw [hTeq]; simp
            have hrT : r ∈ T := by rw [hTeq]; simp
            have hfull : ∀ z ∈ T, non z = T.erase z := by
              intro z hz
              have hsub : non z ⊆ T.erase z := fun s hs =>
                Finset.mem_erase.mpr ⟨((hnon z s).mp hs).2.1, hnonT z hz s hs⟩
              obtain ⟨⟨⟨hxz, _⟩, hne⟩, _, _⟩ := (hmemT z).mp hz
              refine Finset.eq_of_subset_of_card_le hsub ?_
              rw [Finset.card_erase_of_mem hz, hT3', hcard2 z hxz hne]
            have hq_np : q ∈ non p := by rw [hfull p hpT]; exact Finset.mem_erase.mpr ⟨hpq.symm, hqT⟩
            have hr_np : r ∈ non p := by rw [hfull p hpT]; exact Finset.mem_erase.mpr ⟨hpr.symm, hrT⟩
            have hr_nq : r ∈ non q := by rw [hfull q hqT]; exact Finset.mem_erase.mpr ⟨hqr.symm, hrT⟩
            exact htriple p q r ((hmemT p).mp hpT).1.1.1 ((hmemT q).mp hqT).1.1.1 ((hmemT r).mp hrT).1.1.1
              hpq hpr hqr ((hnon p q).mp hq_np).2.2 ((hnon p r).mp hr_np).2.2 ((hnon q r).mp hr_nq).2.2
          · obtain ⟨p, hpT⟩ : T.Nonempty := Finset.card_pos.mp (by omega)
            obtain ⟨⟨⟨hxp, _⟩, hnep⟩, _, _⟩ := (hmemT p).mp hpT
            have hc2p := hcard2 p hxp hnep
            obtain ⟨a', b', hab', hnp⟩ := Finset.card_eq_two.mp hc2p
            have ha'n : a' ∈ non p := by rw [hnp]; simp
            have hb'n : b' ∈ non p := by rw [hnp]; simp
            obtain ⟨hxa', ha'p, hnpa'⟩ := (hnon p a').mp ha'n
            obtain ⟨hxb', hb'p, hnpb'⟩ := (hnon p b').mp hb'n
            have ha'b' : G.Adj a' b' := by
              by_contra h
              exact htriple p a' b' hxp hxa' hxb' ha'p.symm hb'p.symm hab' hnpa' hnpb' h
            have ha'T := hnonT p hpT a' ha'n
            have hb'T := hnonT p hpT b' hb'n
            have hm1 : a' ∈ T.erase p := Finset.mem_erase.mpr ⟨ha'p, ha'T⟩
            have hm2 : b' ∈ (T.erase p).erase a' :=
              Finset.mem_erase.mpr ⟨fun h => hab' h.symm, Finset.mem_erase.mpr ⟨hb'p, hb'T⟩⟩
            have hcr : (((T.erase p).erase a').erase b').card = 1 := by
              rw [Finset.card_erase_of_mem hm2, Finset.card_erase_of_mem hm1,
                Finset.card_erase_of_mem hpT, hT4']
            obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hcr
            have honly : ∀ t ∈ T, t ≠ p → t ≠ a' → t ≠ b' → t = w := by
              intro t ht e1 e2 e3
              have : t ∈ ((T.erase p).erase a').erase b' :=
                Finset.mem_erase.mpr ⟨e3, Finset.mem_erase.mpr ⟨e2, Finset.mem_erase.mpr ⟨e1, ht⟩⟩⟩
              rw [hw] at this
              exact Finset.mem_singleton.mp this
            refine no_C4_nat (by omega) G hnot hdbl (x := x) (z := p) (a := a') (b := b') (w := w)
              hxp hxa' hxb' ha'p hb'p hnpa' hnpb' ha'b' ?_ ?_
            · intro t hxt hta htp htw
              by_contra hat
              have htn : t ∈ non a' := (hnon a' t).mpr ⟨hxt, hta, hat⟩
              have htT := hnonT a' ha'T t htn
              have htb : t ≠ b' := fun h => hat (h ▸ ha'b')
              exact htw (honly t htT htp hta htb)
            · intro t hxt htb htp htw
              by_contra hbt
              have htn : t ∈ non b' := (hnon b' t).mpr ⟨hxt, htb, hbt⟩
              have htT := hnonT b' hb'T t htn
              have hta : t ≠ a' := fun h => hbt (h ▸ ha'b'.symm)
              exact htw (honly t htT htp hta htb)
        exact hT5.trans (Finset.card_le_card hTGood)
    omega

/-! ## Part 5 — Corollaries -/

/-- **Corollary 1 (`dc_no_adj_deg_kp1_le_kp3`, Rolek–Song Cor. 1.5)**: no degree-`(k + 1)` non-apex
vertex is adjacent to a vertex of degree `k + 1`, `k + 2` or `k + 3` (all `k ≥ 4`, all `n`). -/
theorem dc_no_adj_deg_kp1_le_kp3 {n k : ℕ} (hk : 4 ≤ k) (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (k - 1))
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable (k - 2))
    (hno_iso : ∀ v : Fin n, ∃ w : Fin n, G.Adj v w)
    {x y : Fin n} (hxy : G.Adj x y)
    (hdx : (Finset.univ.filter (fun z : Fin n => G.Adj x z)).card = k + 1)
    (hnon_apex : ∃ b : Fin n, b ≠ x ∧ ¬ G.Adj x b)
    (hdy : (Finset.univ.filter (fun z : Fin n => G.Adj y z)).card ≤ k + 3) : False := by
  have := dc_deg_kp1_nbr_deg_ge_kp4 hk G hnot hdbl hno_iso hxy hdx hnon_apex
  omega

/-- **Corollary 2 (`dc_k8_claw_free_is_10_regular`, Rolek–Song 2017 Claim 1)**: an `8`-chromatic
double-critical graph without isolated vertices, with no apex vertex and all degrees in `{9, 10}`
(exactly the output of `dc_k8_claw_free_no_apex_and_deg_9_10` for claw-free `K_8`-free graphs), is
**`10`-regular**. -/
theorem dc_k8_claw_free_is_10_regular {n : ℕ} (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable 7)
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable 6)
    (hno_iso : ∀ v : Fin n, ∃ w : Fin n, G.Adj v w)
    (hno_apex : ∀ u : Fin n, ∃ b : Fin n, b ≠ u ∧ ¬ G.Adj u b)
    (hdeg : ∀ u : Fin n, (Finset.univ.filter (fun v : Fin n => G.Adj u v)).card = 9 ∨
      (Finset.univ.filter (fun v : Fin n => G.Adj u v)).card = 10) :
    ∀ u : Fin n, (Finset.univ.filter (fun v : Fin n => G.Adj u v)).card = 10 := by
  intro u
  rcases hdeg u with h9 | h10
  · exfalso
    obtain ⟨y, huy⟩ := hno_iso u
    have h := dc_deg_kp1_nbr_deg_ge_kp4 (k := 8) (by omega) G hnot hdbl hno_iso huy h9 (hno_apex u)
    rcases hdeg y with h | h <;> omega
  · exact h10

/-- **Corollary 3 (`dc_k9_no_deg_10`)**: a `9`-chromatic double-critical graph without isolated
vertices, with no apex vertex and all degrees in `{10, 11, 12}` (the claw-free degree window
`k + 1 ≤ deg ≤ 2k − 6` at `k = 9`), has **all degrees in `{11, 12}`**. -/
theorem dc_k9_no_deg_10 {n : ℕ} (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable 8)
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable 7)
    (hno_iso : ∀ v : Fin n, ∃ w : Fin n, G.Adj v w)
    (hno_apex : ∀ u : Fin n, ∃ b : Fin n, b ≠ u ∧ ¬ G.Adj u b)
    (hdeg : ∀ u : Fin n, 10 ≤ (Finset.univ.filter (fun v : Fin n => G.Adj u v)).card ∧
      (Finset.univ.filter (fun v : Fin n => G.Adj u v)).card ≤ 12) :
    ∀ u : Fin n, (Finset.univ.filter (fun v : Fin n => G.Adj u v)).card = 11 ∨
      (Finset.univ.filter (fun v : Fin n => G.Adj u v)).card = 12 := by
  intro u
  rcases (by have := hdeg u; omega :
      (Finset.univ.filter (fun v : Fin n => G.Adj u v)).card = 10 ∨
      (Finset.univ.filter (fun v : Fin n => G.Adj u v)).card = 11 ∨
      (Finset.univ.filter (fun v : Fin n => G.Adj u v)).card = 12) with h10 | h | h
  · exfalso
    obtain ⟨y, huy⟩ := hno_iso u
    have h := dc_deg_kp1_nbr_deg_ge_kp4 (k := 9) (by omega) G hnot hdbl hno_iso huy h10 (hno_apex u)
    have := (hdeg y).2
    omega
  · exact Or.inl h
  · exact Or.inr h

end Erdos628DegKp1NbrsKp4

namespace Erdos628DCK9ClawFreeReduction

open SimpleGraph Finset
open scoped Classical

/-- At `k = 9`, a non-apex vertex which is not a claw centre has `10 ≤ deg ≤ 12`. -/
theorem dc_k9_claw_free_deg_10_to_12 {n : ℕ}
    (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable 8)
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable 7)
    (hno_iso : ∀ v : Fin n, ∃ z : Fin n, G.Adj v z)
    (u : Fin n) (hnon_apex : ∃ b : Fin n, b ≠ u ∧ ¬ G.Adj u b)
    (hnoclaw : ∀ a b c : Fin n, G.Adj u a → G.Adj u b → G.Adj u c →
      a ≠ b → b ≠ c → a ≠ c → G.Adj a b ∨ G.Adj b c ∨ G.Adj a c) :
    10 ≤ (Finset.univ.filter (fun v : Fin n => G.Adj u v)).card ∧
    (Finset.univ.filter (fun v : Fin n => G.Adj u v)).card ≤ 12 := by
  -- 1. Find an edge in B(u) ⇒ G[N(u)] is 5-colorable!
  obtain ⟨b, hbu, hnb⟩ := hnon_apex
  have hedge : ∃ b2 : Fin n, G.Adj b b2 ∧ b2 ≠ u ∧ ¬ G.Adj u b2 := by
    by_contra hno; push Not at hno
    obtain ⟨w, hbw⟩ := hno_iso b
    obtain ⟨c⟩ := hdbl hbw
    have huw : u ≠ w := fun h => hnb (h ▸ hbw.symm)
    have hu_in : u ∈ ({b, w} : Set (Fin n))ᶜ := by simp [hbu.symm, huw]
    obtain ⟨z, hz_in, hbz, _, hcz⟩ := Erdos628DCK6Deg8ProfileK8Claw.common_color_in_every_col (by omega : 2 ≤ 9) G hnot hbw c (c ⟨u, hu_in⟩)
    exact c.valid (show (G.induce ({b, w} : Set (Fin n))ᶜ).Adj ⟨u, hu_in⟩ ⟨z, hz_in⟩ from
      hno z hbz (fun h => hnb (h ▸ hbz.symm))) hcz.symm
  obtain ⟨b2, hbb2, hb2u, hnb2⟩ := hedge
  have hcol6 : (G.induce {v : Fin n | G.Adj u v}).Colorable 6 := by
    obtain ⟨c⟩ := hdbl hbb2
    have hu_in : u ∈ ({b, b2} : Set (Fin n))ᶜ := by simp [hbu.symm, hb2u.symm]
    have hNu_in : ∀ v : Fin n, G.Adj u v → v ∈ ({b, b2} : Set (Fin n))ᶜ := by
      intro v huv hm; rcases hm with h1 | h2
      · exact hnb (h1 ▸ huv)
      · exact hnb2 ((Set.mem_singleton_iff.mp h2) ▸ huv)
    let cu := c ⟨u, hu_in⟩
    let rest : Finset (Fin 7) := Finset.univ.erase cu
    have hrest_card : rest.card = 6 := by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; simp
    let eRest : rest ≃ Fin 6 := Finset.equivFinOfCardEq hrest_card
    have hne_cu : ∀ v : ↥{v : Fin n | G.Adj u v}, c ⟨v.1, hNu_in v.1 v.2⟩ ≠ cu := fun v h =>
      c.valid (show (G.induce ({b, b2} : Set (Fin n))ᶜ).Adj ⟨u, hu_in⟩ ⟨v.1, hNu_in v.1 v.2⟩ from v.2) h.symm
    refine ⟨Coloring.mk (fun v => eRest ⟨c ⟨v.1, hNu_in v.1 v.2⟩, Finset.mem_erase.mpr ⟨hne_cu v, Finset.mem_univ _⟩⟩) ?_⟩
    intro p q hpq heq
    exact c.valid (show (G.induce ({b, b2} : Set (Fin n))ᶜ).Adj ⟨p.1, hNu_in p.1 p.2⟩ ⟨q.1, hNu_in q.1 q.2⟩ from hpq)
      (congrArg Subtype.val (eRest.injective heq))
  obtain ⟨c⟩ := hcol6
  let Nu := Finset.univ.filter (fun v : Fin n => G.Adj u v)
  let C : Fin 6 → Finset (Fin n) := fun i => Nu.filter (fun v => ∃ hv : G.Adj u v, c ⟨v, hv⟩ = i)
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin 6)) : Set (Fin 6)) C := by
    intro i _ j _ hij; change Disjoint (C i) (C j); rw [Finset.disjoint_left]
    intro v hvi hvj
    exact hij ((Finset.mem_filter.mp hvi).2.2.symm.trans (Finset.mem_filter.mp hvj).2.2)
  have hunion : Finset.univ.biUnion C = Nu := by
    ext v; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, C, Finset.mem_filter]
    constructor
    · rintro ⟨_, h, _⟩; exact h
    · intro hv; exact ⟨c ⟨v, (Finset.mem_filter.mp hv).2⟩, hv, (Finset.mem_filter.mp hv).2, rfl⟩
  have hsum_C : ∑ i : Fin 6, (C i).card = Nu.card := by rw [← Finset.card_biUnion hdisj, hunion]
  -- Upper bound: each C i has size ≤ 2 (no claw at u!), so Nu.card ≤ 12!
  have hle12 : Nu.card ≤ 12 := by
    have hC_le2 : ∀ i : Fin 6, (C i).card ≤ 2 := by
      intro i; by_contra hgt
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (C i).card)
      obtain ⟨y, hy⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hx]; omega : 0 < ((C i).erase x).card)
      have hxy : y ≠ x := (Finset.mem_erase.mp hy).1
      have hyC : y ∈ C i := (Finset.mem_erase.mp hy).2
      obtain ⟨z, hz⟩ := Finset.card_pos.mp (by
        rw [Finset.card_erase_of_mem hy, Finset.card_erase_of_mem hx]; omega : 0 < (((C i).erase x).erase y).card)
      have hzy : z ≠ y := (Finset.mem_erase.mp hz).1
      have hzx : z ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1
      have hzC : z ∈ C i := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).2
      obtain ⟨hux, hcx⟩ := (Finset.mem_filter.mp hx).2
      obtain ⟨huy, hcy⟩ := (Finset.mem_filter.mp hyC).2
      obtain ⟨huz, hcz⟩ := (Finset.mem_filter.mp hzC).2
      rcases hnoclaw x y z hux huy huz hxy.symm hzy.symm hzx.symm with h | h | h
      · exact c.valid (show (G.induce {v : Fin n | G.Adj u v}).Adj ⟨x, hux⟩ ⟨y, huy⟩ from h) (hcx.trans hcy.symm)
      · exact c.valid (show (G.induce {v : Fin n | G.Adj u v}).Adj ⟨y, huy⟩ ⟨z, huz⟩ from h) (hcy.trans hcz.symm)
      · exact c.valid (show (G.induce {v : Fin n | G.Adj u v}).Adj ⟨x, hux⟩ ⟨z, huz⟩ from h) (hcx.trans hcz.symm)
    calc Nu.card = ∑ i : Fin 6, (C i).card := hsum_C.symm
      _ ≤ ∑ _i : Fin 6, 2 := Finset.sum_le_sum (fun i _ => hC_le2 i)
      _ = 12 := by simp
  -- Lower bound: deg(u) ≥ 8 ⇒ each (C i).card + 7 ≤ Nu.card ⇒ 4 * Nu.card ≥ 35 ⇒ Nu.card ≥ 9!
  have hdeg9 : 9 ≤ Nu.card := by
    obtain ⟨v₀, huv₀⟩ := hno_iso u
    have hge8 : 8 ≤ Nu.card := by
      let cn := Finset.univ.filter (fun z : Fin n => G.Adj u z ∧ G.Adj v₀ z)
      have hcn : 7 ≤ cn.card := Erdos628DCK6Deg8ProfileK8Claw.common_nbr_card_ge (by omega : 2 ≤ 9) G hnot hdbl huv₀
      have hv₀_not : v₀ ∉ cn := fun h => (Finset.mem_filter.mp h).2.2.ne rfl
      have hsub : insert v₀ cn ⊆ Nu := by
        intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv₀⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz').2.1⟩
      have hle := Finset.card_le_card hsub; rw [Finset.card_insert_of_notMem hv₀_not] at hle; omega
    by_contra hlt; have hNu8 : Nu.card = 8 := by omega
    have hinj : Function.Injective c := by
      intro x y hxy; by_contra hne
      have hxNu : x.1 ∈ Nu := Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩
      have hyNu : y.1 ∈ Nu := Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩
      let cn := Finset.univ.filter (fun z : Fin n => G.Adj u z ∧ G.Adj x.1 z)
      have hsub : cn ⊆ Nu.erase x.1 := fun z hz =>
        Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hz).2.2.ne.symm,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2.1⟩⟩
      have hcn_ge : 7 ≤ cn.card := Erdos628DCK6Deg8ProfileK8Claw.common_nbr_card_ge (by omega : 2 ≤ 9) G hnot hdbl x.2
      have herase : (Nu.erase x.1).card = 7 := by rw [Finset.card_erase_of_mem hxNu, hNu8]
      have heq : cn = Nu.erase x.1 := Finset.eq_of_subset_of_card_le hsub (by omega)
      have hy_in : y.1 ∈ cn := by rw [heq]; exact Finset.mem_erase.mpr ⟨fun h => hne (Subtype.ext h.symm), hyNu⟩
      exact c.valid (show (G.induce {v : Fin n | G.Adj u v}).Adj x y from (Finset.mem_filter.mp hy_in).2.2) hxy
    have hle := Fintype.card_le_of_injective c hinj
    have hcard : Fintype.card {v : Fin n | G.Adj u v} = Nu.card := Fintype.card_of_subtype Nu (fun z => by simp [Nu])
    rw [hcard, hNu8, Fintype.card_fin] at hle; omega
  have hsum_le : ∑ i : Fin 6, ((C i).card + 8) ≤ ∑ _i : Fin 6, Nu.card :=
    Finset.sum_le_sum (fun i _ => Erdos628DCK6Deg8ProfileK8Claw.indep_in_nbr_card_bound (k := 9) (by omega) G hnot hdbl u hdeg9 (C i)
      (Finset.filter_subset _ _) (fun x hx y hy hxy => by
        obtain ⟨hx', hcx⟩ := (Finset.mem_filter.mp hx).2
        obtain ⟨hy', hcy⟩ := (Finset.mem_filter.mp hy).2
        exact c.valid (show (G.induce {v : Fin n | G.Adj u v}).Adj ⟨x, hx'⟩ ⟨y, hy'⟩ from hxy) (hcx.trans hcy.symm)))
  rw [Finset.sum_add_distrib, hsum_C, Finset.sum_const, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, smul_eq_mul] at hsum_le
  change 10 ≤ Nu.card ∧ Nu.card ≤ 12
  omega

/-- A `K_9`-free `9`-chromatic claw-free double-critical graph has no apex vertex. -/
theorem dc_k9_claw_free_no_apex {n : ℕ}
    (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable 8)
    (hcf : G.CliqueFree 9)
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable 7)
    (hno_iso : ∀ v : Fin n, ∃ w : Fin n, G.Adj v w)
    (hclaw_free : ∀ u a b c : Fin n, G.Adj u a → G.Adj u b → G.Adj u c →
      a ≠ b → b ≠ c → a ≠ c → G.Adj a b ∨ G.Adj b c ∨ G.Adj a c) :
    ∀ a : Fin n, ∃ b : Fin n, b ≠ a ∧ ¬ G.Adj a b := by
  intro a; by_contra hno; push Not at hno
  -- Deleting apex vertex `a` leaves a `K_8`-free `8`-chromatic claw-free double-critical graph `G'`,
  -- contradicting Rolek-Song (2017) `dc_k8_claw_free_impossible`!
  have hn_pos : 0 < n := Fin.pos a
  let e : {x : Fin n // x ≠ a} ≃ Fin (n - 1) :=
    Fintype.equivFinOfCardEq (by
      have h1 : Fintype.card {x : Fin n // x ≠ a} = (Finset.univ.erase a).card :=
        Fintype.card_of_subtype (Finset.univ.erase a) (fun z => by simp)
      rw [h1, Finset.card_erase_of_mem (Finset.mem_univ _)]; simp)
  let G' : SimpleGraph (Fin (n - 1)) := {
    Adj := fun x y => G.Adj (e.symm x).1 (e.symm y).1
    symm := ⟨fun _ _ h => h.symm⟩
    loopless := ⟨fun x h => h.ne rfl⟩
  }
  have hnot' : ¬ G'.Colorable 7 := by
    rintro ⟨c⟩; apply hnot
    refine ⟨Coloring.mk (fun v =>
      if hva : v = a then ⟨7, by omega⟩
      else ⟨(c (e ⟨v, hva⟩)).val, by have := (c (e ⟨v, hva⟩)).isLt; omega⟩) ?_⟩
    intro x y hxy
    by_cases hxa : x = a <;> by_cases hya : y = a
    · exact absurd (hxa.trans hya.symm) hxy.ne
    · simp only [hxa, hya, ↓reduceDIte, ne_eq, Fin.mk.injEq]
      have := (c (e ⟨y, hya⟩)).isLt; omega
    · simp only [hxa, hya, ↓reduceDIte, ne_eq, Fin.mk.injEq]
      have := (c (e ⟨x, hxa⟩)).isLt; omega
    · simp only [hxa, hya, ↓reduceDIte, ne_eq, Fin.mk.injEq]
      intro heq
      have hxy' : G'.Adj (e ⟨x, hxa⟩) (e ⟨y, hya⟩) := by simp only [G', Equiv.symm_apply_apply]; exact hxy
      exact c.valid hxy' (Fin.ext heq)
  have hcf' : G'.CliqueFree 8 := by
    intro K hK
    let K' : Finset (Fin n) := insert a (K.image (fun x => (e.symm x).1))
    have ha_not : a ∉ K.image (fun x => (e.symm x).1) := by
      intro hmem; rcases Finset.mem_image.mp hmem with ⟨x, _, hx⟩; exact (e.symm x).2 hx
    have hK'_card : K'.card = 9 := by
      rw [Finset.card_insert_of_notMem ha_not,
          Finset.card_image_of_injective _ (fun x y h => e.symm.injective (Subtype.ext h)), hK.card_eq]
    have hK'_clique : G.IsClique (K' : Set (Fin n)) := by
      intro x hx y hy hxy
      simp only [K', Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, Finset.mem_image] at hx hy
      rcases hx with rfl | ⟨x', hx', rfl⟩ <;> rcases hy with rfl | ⟨y', hy', rfl⟩
      · exact absurd rfl hxy
      · exact hno _ (e.symm y').2
      · exact (hno _ (e.symm x').2).symm
      · exact hK.isClique hx' hy' (fun h => hxy (by rw [h]))
    exact hcf K' ⟨hK'_clique, hK'_card⟩
  have hdbl' : ∀ {x y : Fin (n - 1)}, G'.Adj x y → (G'.induce ({x, y} : Set (Fin (n - 1)))ᶜ).Colorable 6 := by
    intro x y hxy; obtain ⟨c⟩ := hdbl hxy
    have ha_in : a ∈ ({(e.symm x).1, (e.symm y).1} : Set (Fin n))ᶜ := by
      simp [(e.symm x).2.symm, (e.symm y).2.symm]
    let ca := c ⟨a, ha_in⟩
    refine ⟨Coloring.mk (fun v =>
      have hv_in : (e.symm v.1).1 ∈ ({(e.symm x).1, (e.symm y).1} : Set (Fin n))ᶜ := by
        have hv2 := v.2; simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hv2 ⊢
        exact ⟨fun h => hv2.1 (e.symm.injective (Subtype.ext h)), fun h => hv2.2 (e.symm.injective (Subtype.ext h))⟩
      have hne : c ⟨(e.symm v.1).1, hv_in⟩ ≠ ca :=
        c.valid (show (G.induce ({(e.symm x).1, (e.symm y).1} : Set (Fin n))ᶜ).Adj
          ⟨(e.symm v.1).1, hv_in⟩ ⟨a, ha_in⟩ from (hno _ (e.symm v.1).2).symm)
      let cv := c ⟨(e.symm v.1).1, hv_in⟩
      if hlt : cv.val < ca.val then ⟨cv.val, by have := ca.isLt; omega⟩
      else ⟨cv.val - 1, by
        have hne_val : cv.val ≠ ca.val := fun h => hne (Fin.ext h)
        have := cv.isLt; omega⟩) ?_⟩
    intro p q hpq
    have hp_in : (e.symm p.1).1 ∈ ({(e.symm x).1, (e.symm y).1} : Set (Fin n))ᶜ := by
      have h2 := p.2; simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at h2 ⊢
      exact ⟨fun h => h2.1 (e.symm.injective (Subtype.ext h)), fun h => h2.2 (e.symm.injective (Subtype.ext h))⟩
    have hq_in : (e.symm q.1).1 ∈ ({(e.symm x).1, (e.symm y).1} : Set (Fin n))ᶜ := by
      have h2 := q.2; simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at h2 ⊢
      exact ⟨fun h => h2.1 (e.symm.injective (Subtype.ext h)), fun h => h2.2 (e.symm.injective (Subtype.ext h))⟩
    have hvalid : c ⟨(e.symm p.1).1, hp_in⟩ ≠ c ⟨(e.symm q.1).1, hq_in⟩ :=
      c.valid (show (G.induce ({(e.symm x).1, (e.symm y).1} : Set (Fin n))ᶜ).Adj
        ⟨(e.symm p.1).1, hp_in⟩ ⟨(e.symm q.1).1, hq_in⟩ from hpq)
    have hnp : c ⟨(e.symm p.1).1, hp_in⟩ ≠ ca :=
      c.valid (show (G.induce ({(e.symm x).1, (e.symm y).1} : Set (Fin n))ᶜ).Adj
        ⟨(e.symm p.1).1, hp_in⟩ ⟨a, ha_in⟩ from (hno _ (e.symm p.1).2).symm)
    have hnq : c ⟨(e.symm q.1).1, hq_in⟩ ≠ ca :=
      c.valid (show (G.induce ({(e.symm x).1, (e.symm y).1} : Set (Fin n))ᶜ).Adj
        ⟨(e.symm q.1).1, hq_in⟩ ⟨a, ha_in⟩ from (hno _ (e.symm q.1).2).symm)
    have hval_ne : (c ⟨(e.symm p.1).1, hp_in⟩).val ≠ (c ⟨(e.symm q.1).1, hq_in⟩).val := fun h => hvalid (Fin.ext h)
    have hnp_val : (c ⟨(e.symm p.1).1, hp_in⟩).val ≠ ca.val := fun h => hnp (Fin.ext h)
    have hnq_val : (c ⟨(e.symm q.1).1, hq_in⟩).val ≠ ca.val := fun h => hnq (Fin.ext h)
    simp only [ne_eq]; split_ifs <;> simp only [Fin.mk.injEq] <;> omega
  have hno_iso' : ∀ x : Fin (n - 1), ∃ y : Fin (n - 1), G'.Adj x y := by
    intro x
    have hcn := Erdos628DCClawFree.common_nbr_card_ge (by omega : 2 ≤ 9) G hnot hdbl (hno _ (e.symm x).2)
    obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter (fun z : Fin n => G.Adj a z ∧ G.Adj (e.symm x).1 z)).card)
    have hza : z ≠ a := (Finset.mem_filter.mp hz).2.1.ne.symm
    have hxz : G.Adj (e.symm x).1 z := (Finset.mem_filter.mp hz).2.2
    exact ⟨e ⟨z, hza⟩, by simp only [G', Equiv.symm_apply_apply]; exact hxz⟩
  have hclaw' : ∀ u p q r : Fin (n - 1), G'.Adj u p → G'.Adj u q → G'.Adj u r →
      p ≠ q → q ≠ r → p ≠ r → G'.Adj p q ∨ G'.Adj q r ∨ G'.Adj p r := by
    intro u p q r hup huq hur hpq hqr hpr
    exact hclaw_free (e.symm u).1 (e.symm p).1 (e.symm q).1 (e.symm r).1 hup huq hur
      (fun h => hpq (e.symm.injective (Subtype.ext h)))
      (fun h => hqr (e.symm.injective (Subtype.ext h)))
      (fun h => hpr (e.symm.injective (Subtype.ext h)))
  exact Erdos628K8ClawFreeComplete.dc_k8_claw_free_impossible G' hnot' hcf' hdbl' hno_iso' hclaw'

/-- Reduction at `k = 9`: no apex vertex, and every degree is `11` or `12`. -/
theorem dc_k9_claw_free_reduction {n : ℕ}
    (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable 8)
    (hcf : G.CliqueFree 9)
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable 7)
    (hno_iso : ∀ v : Fin n, ∃ w : Fin n, G.Adj v w)
    (hclaw_free : ∀ u a b c : Fin n, G.Adj u a → G.Adj u b → G.Adj u c →
      a ≠ b → b ≠ c → a ≠ c → G.Adj a b ∨ G.Adj b c ∨ G.Adj a c) :
    (∀ u : Fin n, ∃ b : Fin n, b ≠ u ∧ ¬ G.Adj u b) ∧
    (∀ u : Fin n, (Finset.univ.filter (fun v : Fin n => G.Adj u v)).card = 11 ∨
                  (Finset.univ.filter (fun v : Fin n => G.Adj u v)).card = 12) := by
  have hno_apex := dc_k9_claw_free_no_apex G hnot hcf hdbl hno_iso hclaw_free
  refine ⟨hno_apex, ?_⟩
  exact Erdos628DegKp1NbrsKp4.dc_k9_no_deg_10 G hnot hdbl hno_iso hno_apex
    (fun u => dc_k9_claw_free_deg_10_to_12 G hnot hdbl hno_iso u (hno_apex u) (hclaw_free u))

end Erdos628DCK9ClawFreeReduction

namespace Erdos628K9Deg11Core

variable {n : ℕ}

/-- Abstract local data around a degree-`11` vertex `x` of a claw-free `9`-chromatic
double-critical graph. `N = N(x)`, `R` = non-adjacency inside `N` (the complement `H`),
`Pr y u v` = `u, v` share a colour in the chosen `7`-colouring of `G - x - y`,
`P0 u v` = `u, v` share a colour in a `7`-colouring of `G - b₀ - b₂` for an edge `b₀b₂`
outside `N[x]`. -/
structure Core (N : Finset (Fin n)) (R : Fin n → Fin n → Prop)
    (Pr : Fin n → Fin n → Fin n → Prop) (P0 : Fin n → Fin n → Prop) : Prop where
  memN : ∀ {u v}, R u v → u ∈ N
  irr : ∀ {u}, ¬ R u u
  symm : ∀ {u v}, R u v → R v u
  tri : ∀ {u v w}, R u v → R v w → R u w → False
  deg3 : ∀ {u a b c d}, R u a → R u b → R u c → R u d → a ≠ b → a ≠ c → a ≠ d → b ≠ c →
    b ≠ d → c ≠ d → False
  deg1 : ∀ {u v}, R u v → ∃ w, w ≠ v ∧ R u w
  pr_R : ∀ {y u v}, Pr y u v → R u v
  pr_ne : ∀ {y u v}, Pr y u v → u ≠ y
  pr_symm : ∀ {y u v}, Pr y u v → Pr y v u
  pr_uniq : ∀ {y u v w}, Pr y u v → Pr y u w → v = w
  pr_ex : ∀ {y a}, R y a → ∃ p, Pr y a p ∧ ¬ R y p
  partner : ∀ {y a p q}, R y a → Pr y a p → ¬ R y p → R p q → ∃ q', Pr y q q'
  three : ∀ {y u1 v1 u2 v2 u3 v3 q q'}, Pr y u1 v1 → Pr y u2 v2 → Pr y u3 v3 →
    u1 ≠ u2 → u1 ≠ v2 → u1 ≠ u3 → u1 ≠ v3 → u2 ≠ u3 → u2 ≠ v3 → Pr y q q' →
    q = u1 ∨ q = v1 ∨ q = u2 ∨ q = v2 ∨ q = u3 ∨ q = v3
  p0_R : ∀ {u v}, P0 u v → R u v
  p0_uniq : ∀ {u v w}, P0 u v → P0 u w → v = w
  p0_symm : ∀ {u v}, P0 u v → P0 v u
  solo : ∀ {u1 u2}, u1 ∈ N → u2 ∈ N → u1 ≠ u2 → (∃ v, P0 u1 v) ∨ (∃ v, P0 u2 v)
  card : N.card = 11

variable {N : Finset (Fin n)} {R : Fin n → Fin n → Prop}
  {Pr : Fin n → Fin n → Fin n → Prop} {P0 : Fin n → Fin n → Prop}

lemma Core.ne_of_R (C : Core N R Pr P0) {u v : Fin n} (h : R u v) : u ≠ v :=
  fun e => C.irr (e ▸ h)

lemma Core.nbr3 (C : Core N R Pr P0) {u a b c z : Fin n} (ha : R u a) (hb : R u b) (hc : R u c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hz : R u z) : z = a ∨ z = b ∨ z = c := by
  by_contra h
  push Not at h
  exact C.deg3 ha hb hc hz hab hac (Ne.symm h.1) hbc (Ne.symm h.2.1) (Ne.symm h.2.2)

/-- The key local step: around a vertex `y` of `H`-degree `3` (neighbours `a, b, c` with
partners `pa, pb, pc`), the vertex `a` has no `H`-neighbour outside `{y, pa, pb, pc}`, provided
the colouring of `G - x - a` pairs `y` with `b`. -/
lemma s1core (C : Core N R Pr P0) {y a b c pa pb pc r : Fin n}
    (hya : R y a) (hyb : R y b) (hyc : R y c) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hNy : ∀ z, R y z → z = a ∨ z = b ∨ z = c)
    (hpa : Pr y a pa) (hpa' : ¬ R y pa) (hpb : Pr y b pb) (hpb' : ¬ R y pb)
    (hpc : Pr y c pc) (hpc' : ¬ R y pc)
    (har : R a r) (hry : r ≠ y) (hrpa : r ≠ pa) (hrpb : r ≠ pb) (hrpc : r ≠ pc)
    (hayb : Pr a y b) : False := by
  -- basic distinctness
  have Rapa := C.pr_R hpa
  have Rbpb := C.pr_R hpb
  have Rcpc := C.pr_R hpc
  have hpay : pa ≠ y := C.pr_ne (C.pr_symm hpa)
  have hpby : pb ≠ y := C.pr_ne (C.pr_symm hpb)
  have hpcy : pc ≠ y := C.pr_ne (C.pr_symm hpc)
  have hay : a ≠ y := C.pr_ne hpa
  have hby : b ≠ y := C.pr_ne hpb
  have hcy : c ≠ y := C.pr_ne hpc
  have hpaa : pa ≠ a := (C.ne_of_R Rapa).symm
  have hpbb : pb ≠ b := (C.ne_of_R Rbpb).symm
  have hpcc : pc ≠ c := (C.ne_of_R Rcpc).symm
  have hpab : pa ≠ b := fun e => hpa' (e ▸ hyb)
  have hpac : pa ≠ c := fun e => hpa' (e ▸ hyc)
  have hpba : pb ≠ a := fun e => hpb' (e ▸ hya)
  have hpbc : pb ≠ c := fun e => hpb' (e ▸ hyc)
  have hpca : pc ≠ a := fun e => hpc' (e ▸ hya)
  have hpcb : pc ≠ b := fun e => hpc' (e ▸ hyb)
  have hpapb : pa ≠ pb := fun e => hab (C.pr_uniq (C.pr_symm hpa) (e ▸ C.pr_symm hpb))
  have hpapc : pa ≠ pc := fun e => hac (C.pr_uniq (C.pr_symm hpa) (e ▸ C.pr_symm hpc))
  have hpbpc : pb ≠ pc := fun e => hbc (C.pr_uniq (C.pr_symm hpb) (e ▸ C.pr_symm hpc))
  have hra : r ≠ a := (C.ne_of_R har).symm
  have hrb : r ≠ b := fun e => C.tri hya (e ▸ har) hyb
  have hrc : r ≠ c := fun e => C.tri hya (e ▸ har) hyc
  -- (i) non-solos at `y` lie in `A ∪ P`
  have inAP : ∀ q q', Pr y q q' →
      q = a ∨ q = pa ∨ q = b ∨ q = pb ∨ q = c ∨ q = pc := fun q q' h =>
    C.three hpa hpb hpc hab hpba.symm hac hpca.symm hbc hpcb.symm h
  -- (ii) neighbours of partners at `y` lie in `A ∪ P`
  have nAP : ∀ p q, (p = pa ∨ p = pb ∨ p = pc) → R p q →
      q = a ∨ q = pa ∨ q = b ∨ q = pb ∨ q = c ∨ q = pc := by
    intro p q hp hq
    rcases hp with rfl | rfl | rfl
    · obtain ⟨q', hq'⟩ := C.partner hya hpa hpa' hq; exact inAP q q' hq'
    · obtain ⟨q', hq'⟩ := C.partner hyb hpb hpb' hq; exact inAP q q' hq'
    · obtain ⟨q', hq'⟩ := C.partner hyc hpc hpc' hq; exact inAP q q' hq'
  have notAP_r : ¬ (r = a ∨ r = pa ∨ r = b ∨ r = pb ∨ r = c ∨ r = pc) := by
    rintro (h | h | h | h | h | h)
    exacts [hra h, hrpa h, hrb h, hrpb h, hrc h, hrpc h]
  have npar : ¬ R pa r := fun h => notAP_r (nAP pa r (Or.inl rfl) h)
  have npbr : ¬ R pb r := fun h => notAP_r (nAP pb r (Or.inr (Or.inl rfl)) h)
  have npcr : ¬ R pc r := fun h => notAP_r (nAP pc r (Or.inr (Or.inr rfl)) h)
  -- (iii) `N(a) = {y, pa, r}`
  have Ray := C.symm hya
  have hNa : ∀ z, R a z → z = y ∨ z = pa ∨ z = r :=
    fun z hz => C.nbr3 Ray Rapa har hpay.symm hry.symm (Ne.symm hrpa) hz
  have nab : ¬ R a b := fun h => by
    rcases hNa b h with h | h | h
    exacts [hby h, hpab h.symm, hrb h.symm]
  have napb : ¬ R a pb := fun h => by
    rcases hNa pb h with h | h | h
    exacts [hpby h, hpapb h.symm, hrpb h.symm]
  have napc : ¬ R a pc := fun h => by
    rcases hNa pc h with h | h | h
    exacts [hpcy h, hpapc h.symm, hrpc h.symm]
  -- (iv) the colouring of `G - x - a`
  obtain ⟨q1, hq1, hq1'⟩ := C.pr_ex Rapa
  obtain ⟨q2, hq2, hq2'⟩ := C.pr_ex har
  have hyq1 : y ≠ q1 := fun e => hpab (C.pr_uniq (C.pr_symm (e ▸ hq1)) hayb)
  have hyq2 : y ≠ q2 := fun e => hrb (C.pr_uniq (C.pr_symm (e ▸ hq2)) hayb)
  have hpaq2 : pa ≠ q2 := fun e => npar (C.symm (C.pr_R (e ▸ hq2)))
  have hypa : y ≠ pa := hpay.symm
  have hyr : y ≠ r := hry.symm
  have hpar : pa ≠ r := Ne.symm hrpa
  have inA : ∀ q q', Pr a q q' → q = y ∨ q = b ∨ q = pa ∨ q = q1 ∨ q = r ∨ q = q2 :=
    fun q q' h => C.three hayb hq1 hq2 hypa hyq1 hyr hyq2 hpar hpaq2 h
  -- (v) `b` is the partner of `y` at `a`, hence `pb = q1`
  have nbA : ∀ q, R b q → q = y ∨ q = b ∨ q = pa ∨ q = q1 ∨ q = r ∨ q = q2 := by
    intro q hq
    obtain ⟨q', hq'⟩ := C.partner Ray hayb nab hq
    exact inA q q' hq'
  have hq2pb : q2 ≠ pb := fun e => npbr (C.symm (C.pr_R (e ▸ hq2)))
  have hpbq1 : pb = q1 := by
    rcases nbA pb Rbpb with h | h | h | h | h | h
    · exact absurd h hpby
    · exact absurd h hpbb
    · exact absurd h hpapb.symm
    · exact h
    · exact absurd h hrpb.symm
    · exact absurd h.symm hq2pb
  subst hpbq1
  have Rpapb := C.pr_R hq1
  -- (vi) `N(pb) ⊆ {b, pa, c}`
  have hq2a : q2 ≠ a := C.pr_ne (C.pr_symm hq2)
  have hq2b : q2 ≠ b := fun e => hyr (C.pr_uniq (C.pr_symm hayb) (e ▸ C.pr_symm hq2))
  have hq2pc : q2 ≠ pc := fun e => npcr (C.symm (C.pr_R (e ▸ hq2)))
  have hNpb : ∀ q, R pb q → q = b ∨ q = pa ∨ q = c := by
    intro q hq
    obtain ⟨q', hq'⟩ := C.partner Rapa hq1 napb hq
    have h1 := inA q q' hq'
    have h2 := nAP pb q (Or.inr (Or.inl rfl)) hq
    rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso
      rcases h2 with h | h | h | h | h | h
      exacts [hay h.symm, hpay h.symm, hby h.symm, hpby h.symm, hcy h.symm, hpcy h.symm]
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact absurd hq (C.irr)
    · exact absurd h2 notAP_r
    · rcases h2 with h | h | h | h | h | h
      · exact absurd h hq2a
      · exact absurd h.symm hpaq2
      · exact absurd h hq2b
      · exact absurd h hq2pb
      · exact Or.inr (Or.inr h)
      · exact absurd h hq2pc
  -- (vii) `N(pc) = {c, pa}`
  have hNpc : ∀ q, R pc q → q = c ∨ q = pa := by
    intro q hq
    rcases nAP pc q (Or.inr (Or.inr rfl)) hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd (C.symm hq) napc
    · exact Or.inr rfl
    · exfalso
      rcases nbA pc (C.symm hq) with h | h | h | h | h | h
      exacts [hpcy h, hpcb h, hpapc h.symm, hpbpc h.symm, hrpc h.symm, hq2pc h.symm]
    · exfalso
      rcases hNpb pc (C.symm hq) with h | h | h
      exacts [hpcb h, hpapc h.symm, hpcc h]
    · exact Or.inl rfl
    · exact absurd hq C.irr
  have Rpcpa : R pc pa := by
    obtain ⟨w, hwc, hw⟩ := C.deg1 (C.symm Rcpc)
    rcases hNpc w hw with h | h
    · exact absurd h hwc
    · exact h ▸ hw
  -- (viii) `N(pa) = {a, pb, pc}`
  have hNpa : ∀ z, R pa z → z = a ∨ z = pb ∨ z = pc :=
    fun z hz => C.nbr3 (C.symm Rapa) Rpapb (C.symm Rpcpa) hpba.symm hpca.symm hpbpc hz
  have npac : ¬ R pa c := fun h => by
    rcases hNpa c h with h | h | h
    exacts [hac h.symm, hpbc h.symm, hpcc h.symm]
  have npab : ¬ R pa b := fun h => by
    rcases hNpa b h with h | h | h
    exacts [hab h.symm, hpbb h.symm, hpcb h.symm]
  -- (ix) the colouring of `G - x - pa`
  obtain ⟨m, hm, -⟩ := C.pr_ex (C.symm Rpcpa)
  have hmc : m = c := by
    rcases hNpc m (C.pr_R hm) with h | h
    · exact h
    · exact absurd h (C.pr_ne (C.pr_symm hm))
  rw [hmc] at hm
  obtain ⟨m', hm', -⟩ := C.pr_ex Rpapb
  have hm'b : m' = b := by
    rcases hNpb m' (C.pr_R hm') with h | h | h
    · exact h
    · exact absurd h (C.pr_ne (C.pr_symm hm'))
    · exact absurd (C.pr_uniq (C.pr_symm (h ▸ hm')) (C.pr_symm hm)) hpbpc
  rw [hm'b] at hm'
  obtain ⟨m'', hm'', -⟩ := C.pr_ex (C.symm Rapa)
  have hm''pa : m'' ≠ pa := C.pr_ne (C.pr_symm hm'')
  have inPA : ∀ q q', Pr pa q q' → q = a ∨ q = m'' ∨ q = pb ∨ q = b ∨ q = pc ∨ q = c :=
    fun q q' h => C.three hm'' hm' hm hpba.symm hab hpca.symm hac hpbpc hpbc h
  -- `c` is the partner of `pc` at `pa`: its neighbour `y` is non-solo, so `m'' = y`
  have hcy' : ∀ q, R c q → q = a ∨ q = m'' ∨ q = pb ∨ q = b ∨ q = pc := by
    intro q hq
    obtain ⟨q', hq'⟩ := C.partner (C.symm Rpcpa) hm npac hq
    rcases inPA q q' hq' with h | h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
    · exact absurd (h ▸ hq) C.irr
  have hm''y : m'' = y := by
    rcases hcy' y (C.symm hyc) with h | h | h | h | h
    · exact absurd h hay.symm
    · exact h.symm
    · exact absurd h hpby.symm
    · exact absurd h hby.symm
    · exact absurd h hpcy.symm
  -- `b` is the partner of `pb` at `pa`
  have hbq : ∀ q, R b q → q = a ∨ q = m'' ∨ q = pb ∨ q = b ∨ q = pc ∨ q = c := by
    intro q hq
    obtain ⟨q', hq'⟩ := C.partner Rpapb hm' npab hq
    exact inPA q q' hq'
  have nbq2 : ¬ R b q2 := by
    intro h
    rcases hbq q2 h with h' | h' | h' | h' | h' | h'
    · exact hq2a h'
    · exact hyq2 (hm''y ▸ h').symm
    · exact hq2pb h'
    · exact hq2b h'
    · exact hq2pc h'
    · exact C.tri hyb (h' ▸ h) hyc
  have ncr : ¬ R c r := by
    intro h
    rcases hcy' r h with h' | h' | h' | h' | h'
    · exact hra h'
    · exact hry (hm''y ▸ h')
    · exact hrpb h'
    · exact hrb h'
    · exact hrpc h'
  -- (x) `q2` (partner of `r` at `a`) has `H`-degree `1`
  have Rrq2 := C.pr_R hq2
  obtain ⟨w, hwr, hw⟩ := C.deg1 (C.symm Rrq2)
  obtain ⟨q', hq'⟩ := C.partner har hq2 hq2' hw
  have hq2c : q2 ≠ c := fun e => ncr (C.symm (e ▸ Rrq2))
  have q2notAP : ¬ (q2 = a ∨ q2 = pa ∨ q2 = b ∨ q2 = pb ∨ q2 = c ∨ q2 = pc) := by
    rintro (h | h | h | h | h | h)
    exacts [hq2a h, hpaq2 h.symm, hq2b h, hq2pb h, hq2c h, hq2pc h]
  rcases inA w q' hq' with rfl | rfl | rfl | rfl | rfl | rfl
  · rcases hNy q2 (C.symm hw) with h | h | h
    exacts [hq2a h, hq2b h, hq2c h]
  · exact nbq2 (C.symm hw)
  · exact q2notAP (nAP w q2 (Or.inl rfl) (C.symm hw))
  · exact q2notAP (nAP w q2 (Or.inr (Or.inl rfl)) (C.symm hw))
  · exact hwr rfl
  · exact C.irr hw

/-- `a` has no `H`-neighbour outside `{y, pa, pb, pc}` (both choices of the partner of `y` in the
colouring of `G - x - a`). -/
lemma nA (C : Core N R Pr P0) {y a b c pa pb pc : Fin n}
    (hya : R y a) (hyb : R y b) (hyc : R y c) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hNy : ∀ z, R y z → z = a ∨ z = b ∨ z = c)
    (hpa : Pr y a pa) (hpa' : ¬ R y pa) (hpb : Pr y b pb) (hpb' : ¬ R y pb)
    (hpc : Pr y c pc) (hpc' : ¬ R y pc) :
    ∀ r, R a r → r = y ∨ r = pa ∨ r = pb ∨ r = pc := by
  intro r har
  by_contra h
  push Not at h
  obtain ⟨hry, hrpa, hrpb, hrpc⟩ := h
  obtain ⟨m, hm, -⟩ := C.pr_ex (C.symm hya)
  rcases hNy m (C.pr_R hm) with h | h | h
  · exact C.pr_ne (C.pr_symm hm) h
  · rw [h] at hm
    exact s1core C hya hyb hyc hab hac hbc hNy hpa hpa' hpb hpb' hpc hpc' har hry hrpa hrpb
      hrpc hm
  · rw [h] at hm
    have hNy' : ∀ z, R y z → z = a ∨ z = c ∨ z = b := by
      intro z hz
      rcases hNy z hz with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl h)
    exact s1core C hya hyc hyb hac hab hbc.symm hNy' hpa hpa' hpc hpc' hpb hpb' har hry hrpa
      hrpc hrpb hm

lemma card_le7 {α : Type*} [DecidableEq α] (v0 v1 v2 v3 v4 v5 v6 : α) :
    ({v0, v1, v2, v3, v4, v5, v6} : Finset α).card ≤ 7 := by
  have h1 := Finset.card_insert_le v0 ({v1, v2, v3, v4, v5, v6} : Finset α)
  have h2 := Finset.card_insert_le v1 ({v2, v3, v4, v5, v6} : Finset α)
  have h3 := Finset.card_insert_le v2 ({v3, v4, v5, v6} : Finset α)
  have h4 := Finset.card_insert_le v3 ({v4, v5, v6} : Finset α)
  have h5 := Finset.card_insert_le v4 ({v5, v6} : Finset α)
  have h6 := Finset.card_insert_le v5 ({v6} : Finset α)
  have h7 := Finset.card_singleton v6
  omega

lemma card_le5 {α : Type*} [DecidableEq α] (v0 v1 v2 v3 v4 : α) :
    ({v0, v1, v2, v3, v4} : Finset α).card ≤ 5 := by
  have h1 := Finset.card_insert_le v0 ({v1, v2, v3, v4} : Finset α)
  have h2 := Finset.card_insert_le v1 ({v2, v3, v4} : Finset α)
  have h3 := Finset.card_insert_le v2 ({v3, v4} : Finset α)
  have h4 := Finset.card_insert_le v3 ({v4} : Finset α)
  have h5 := Finset.card_singleton v4
  omega

lemma card_eq7 {α : Type*} [DecidableEq α] {v0 v1 v2 v3 v4 v5 v6 : α}
    (h01 : v0 ≠ v1) (h02 : v0 ≠ v2) (h03 : v0 ≠ v3) (h04 : v0 ≠ v4) (h05 : v0 ≠ v5)
    (h06 : v0 ≠ v6) (h12 : v1 ≠ v2) (h13 : v1 ≠ v3) (h14 : v1 ≠ v4) (h15 : v1 ≠ v5)
    (h16 : v1 ≠ v6) (h23 : v2 ≠ v3) (h24 : v2 ≠ v4) (h25 : v2 ≠ v5) (h26 : v2 ≠ v6)
    (h34 : v3 ≠ v4) (h35 : v3 ≠ v5) (h36 : v3 ≠ v6) (h45 : v4 ≠ v5) (h46 : v4 ≠ v6)
    (h56 : v5 ≠ v6) : ({v0, v1, v2, v3, v4, v5, v6} : Finset α).card = 7 := by
  rw [Finset.card_insert_of_notMem (by simp [h01, h02, h03, h04, h05, h06]),
    Finset.card_insert_of_notMem (by simp [h12, h13, h14, h15, h16]),
    Finset.card_insert_of_notMem (by simp [h23, h24, h25, h26]),
    Finset.card_insert_of_notMem (by simp [h34, h35, h36]),
    Finset.card_insert_of_notMem (by simp [h45, h46]), Finset.card_pair h56]

lemma card_eq4 {α : Type*} [DecidableEq α] {v0 v1 v2 v3 : α}
    (h01 : v0 ≠ v1) (h02 : v0 ≠ v2) (h03 : v0 ≠ v3) (h12 : v1 ≠ v2) (h13 : v1 ≠ v3)
    (h23 : v2 ≠ v3) : ({v0, v1, v2, v3} : Finset α).card = 4 := by
  rw [Finset.card_insert_of_notMem (by simp [h01, h02, h03]),
    Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]

/-- **No vertex of `H`-degree `3`.** -/
lemma no_deg3 (C : Core N R Pr P0) {y a b c : Fin n} (hya : R y a) (hyb : R y b) (hyc : R y c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : False := by
  have hNy : ∀ z, R y z → z = a ∨ z = b ∨ z = c := fun z hz => C.nbr3 hya hyb hyc hab hac hbc hz
  obtain ⟨pa, hpa, hpa'⟩ := C.pr_ex hya
  obtain ⟨pb, hpb, hpb'⟩ := C.pr_ex hyb
  obtain ⟨pc, hpc, hpc'⟩ := C.pr_ex hyc
  have Rapa := C.pr_R hpa
  have Rbpb := C.pr_R hpb
  have Rcpc := C.pr_R hpc
  have hpay : pa ≠ y := C.pr_ne (C.pr_symm hpa)
  have hpby : pb ≠ y := C.pr_ne (C.pr_symm hpb)
  have hpcy : pc ≠ y := C.pr_ne (C.pr_symm hpc)
  have hay : a ≠ y := C.pr_ne hpa
  have hby : b ≠ y := C.pr_ne hpb
  have hcy : c ≠ y := C.pr_ne hpc
  have hpaa : pa ≠ a := (C.ne_of_R Rapa).symm
  have hpbb : pb ≠ b := (C.ne_of_R Rbpb).symm
  have hpcc : pc ≠ c := (C.ne_of_R Rcpc).symm
  have hpab : pa ≠ b := fun e => hpa' (e ▸ hyb)
  have hpac : pa ≠ c := fun e => hpa' (e ▸ hyc)
  have hpba : pb ≠ a := fun e => hpb' (e ▸ hya)
  have hpbc : pb ≠ c := fun e => hpb' (e ▸ hyc)
  have hpca : pc ≠ a := fun e => hpc' (e ▸ hya)
  have hpcb : pc ≠ b := fun e => hpc' (e ▸ hyb)
  have hpapb : pa ≠ pb := fun e => hab (C.pr_uniq (C.pr_symm hpa) (e ▸ C.pr_symm hpb))
  have hpapc : pa ≠ pc := fun e => hac (C.pr_uniq (C.pr_symm hpa) (e ▸ C.pr_symm hpc))
  have hpbpc : pb ≠ pc := fun e => hbc (C.pr_uniq (C.pr_symm hpb) (e ▸ C.pr_symm hpc))
  have inAP : ∀ q q', Pr y q q' →
      q = a ∨ q = pa ∨ q = b ∨ q = pb ∨ q = c ∨ q = pc := fun q q' h =>
    C.three hpa hpb hpc hab hpba.symm hac hpca.symm hbc hpcb.symm h
  have hNa := nA C hya hyb hyc hab hac hbc hNy hpa hpa' hpb hpb' hpc hpc'
  have hNb := nA C hyb hya hyc hab.symm hbc hac
    (fun z hz => by rcases hNy z hz with h | h | h <;> simp [h]) hpb hpb' hpa hpa' hpc hpc'
  have hNc := nA C hyc hya hyb hac.symm hbc.symm hab
    (fun z hz => by rcases hNy z hz with h | h | h <;> simp [h]) hpc hpc' hpa hpa' hpb hpb'
  set Q : Finset (Fin n) := {y, a, b, c, pa, pb, pc} with hQ
  have hclosed : ∀ z ∈ Q, ∀ w, R z w → w ∈ Q := by
    intro z hz w hzw
    simp only [hQ, Finset.mem_insert, Finset.mem_singleton] at hz ⊢
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rcases hNy w hzw with h | h | h <;> simp [h]
    · rcases hNa w hzw with h | h | h | h <;> simp [h]
    · rcases hNb w hzw with h | h | h | h <;> simp [h]
    · rcases hNc w hzw with h | h | h | h <;> simp [h]
    · obtain ⟨q', hq'⟩ := C.partner hya hpa hpa' hzw
      rcases inAP w q' hq' with h | h | h | h | h | h <;> simp [h]
    · obtain ⟨q', hq'⟩ := C.partner hyb hpb hpb' hzw
      rcases inAP w q' hq' with h | h | h | h | h | h <;> simp [h]
    · obtain ⟨q', hq'⟩ := C.partner hyc hpc hpc' hzw
      rcases inAP w q' hq' with h | h | h | h | h | h <;> simp [h]
  have hQN : Q ⊆ N := by
    intro z hz
    simp only [hQ, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact C.memN hya
    · exact C.memN (C.symm hya)
    · exact C.memN (C.symm hyb)
    · exact C.memN (C.symm hyc)
    · exact C.memN (C.symm Rapa)
    · exact C.memN (C.symm Rbpb)
    · exact C.memN (C.symm Rcpc)
  have hQc : Q.card = 7 := card_eq7 hay.symm hby.symm hcy.symm hpay.symm hpby.symm hpcy.symm
    hab hac hpaa.symm hpba.symm hpca.symm hbc hpab.symm hpbb.symm hpcb.symm hpac.symm
    hpbc.symm hpcc.symm hpapb hpapc hpbpc
  set S := N \ Q with hS
  have hSc : S.card = 4 := by
    have h1 : (N \ Q).card + Q.card = N.card := Finset.card_sdiff_add_card_eq_card hQN
    rw [C.card, hQc] at h1
    show (N \ Q).card = 4
    omega
  have hSclosed : ∀ z ∈ S, ∀ w, R z w → w ∈ S := by
    intro z hz w hzw
    obtain ⟨hzN, hzQ⟩ := Finset.mem_sdiff.mp hz
    refine Finset.mem_sdiff.mpr ⟨C.memN (C.symm hzw), fun hwQ => hzQ ?_⟩
    exact hclosed w hwQ z (C.symm hzw)
  obtain ⟨s1, hs1, s2, hs2, hs12⟩ := Finset.one_lt_card.mp (show 1 < S.card by omega)
  obtain ⟨σ, hσS, σ1, hσσ1⟩ : ∃ σ ∈ S, ∃ σ1, R σ σ1 := by
    rcases C.solo (Finset.mem_sdiff.mp hs1).1 (Finset.mem_sdiff.mp hs2).1 hs12 with
      ⟨v, hv⟩ | ⟨v, hv⟩
    · exact ⟨s1, hs1, v, C.p0_R hv⟩
    · exact ⟨s2, hs2, v, C.p0_R hv⟩
  obtain ⟨σ2, h21, hσσ2⟩ := C.deg1 hσσ1
  obtain ⟨σ3, h3σ, hσ1σ3⟩ := C.deg1 (C.symm hσσ1)
  have h32 : σ3 ≠ σ2 := fun e => C.tri hσσ1 (e ▸ hσ1σ3) hσσ2
  have h31 : σ3 ≠ σ1 := (C.ne_of_R hσ1σ3).symm
  have h10 : σ1 ≠ σ := (C.ne_of_R hσσ1).symm
  have h20 : σ2 ≠ σ := (C.ne_of_R hσσ2).symm
  have hσ1S := hSclosed σ hσS σ1 hσσ1
  have hσ2S := hSclosed σ hσS σ2 hσσ2
  have hσ3S := hSclosed σ1 hσ1S σ3 hσ1σ3
  have hT : ({σ, σ1, σ2, σ3} : Finset (Fin n)) = S := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl <;> assumption
    · rw [hSc, card_eq4 h10.symm h20.symm h3σ.symm h21.symm h31.symm h32.symm]
  have hinT : ∀ z ∈ S, z = σ ∨ z = σ1 ∨ z = σ2 ∨ z = σ3 := by
    intro z hz
    rw [← hT] at hz
    simpa using hz
  obtain ⟨m, hm, -⟩ := C.pr_ex hσσ1
  obtain ⟨m', hm', -⟩ := C.pr_ex hσσ2
  have Rm := C.pr_R hm
  have Rm' := C.pr_R hm'
  have hm3 : m = σ3 := by
    rcases hinT m (hSclosed σ1 hσ1S m Rm) with h | h | h | h
    · exact absurd h (C.pr_ne (C.pr_symm hm))
    · exact absurd (h ▸ Rm) C.irr
    · exact absurd (C.tri hσσ1 (h ▸ Rm) hσσ2) id
    · exact h
  have hm'3 : m' = σ3 := by
    rcases hinT m' (hSclosed σ2 hσ2S m' Rm') with h | h | h | h
    · exact absurd h (C.pr_ne (C.pr_symm hm'))
    · exact absurd (C.tri hσσ2 (h ▸ Rm') hσσ1) id
    · exact absurd (h ▸ Rm') C.irr
    · exact h
  rw [hm3] at hm
  rw [hm'3] at hm'
  exact h21 (C.pr_uniq (C.pr_symm hm') (C.pr_symm hm))

/-- Parity on a closed `5`-cycle `v0 v1 v2 v3 v4`: some vertex is solo in `P0`. -/
lemma odd5 (C : Core N R Pr P0) {v0 v1 v2 v3 v4 : Fin n}
    (n0 : ∀ z, R v0 z → z = v4 ∨ z = v1) (n1 : ∀ z, R v1 z → z = v0 ∨ z = v2)
    (n2 : ∀ z, R v2 z → z = v1 ∨ z = v3) (n3 : ∀ z, R v3 z → z = v2 ∨ z = v4)
    (n4 : ∀ z, R v4 z → z = v3 ∨ z = v0)
    (h02 : v0 ≠ v2) (h03 : v0 ≠ v3) (h13 : v1 ≠ v3) (h14 : v1 ≠ v4) (h24 : v2 ≠ v4) :
    ∃ u, (u = v0 ∨ u = v1 ∨ u = v2 ∨ u = v3 ∨ u = v4) ∧ ∀ v, ¬ P0 u v := by
  by_contra hno
  push Not at hno
  obtain ⟨m0, h0⟩ := hno v0 (Or.inl rfl)
  obtain ⟨m1, h1⟩ := hno v1 (Or.inr (Or.inl rfl))
  obtain ⟨m2, h2⟩ := hno v2 (Or.inr (Or.inr (Or.inl rfl)))
  obtain ⟨m3, h3⟩ := hno v3 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  obtain ⟨m4, h4⟩ := hno v4 (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  rcases n0 m0 (C.p0_R h0) with e | e <;> rw [e] at h0
  · -- `v0 ~ v4`
    rcases n1 m1 (C.p0_R h1) with e | e <;> rw [e] at h1
    · exact h14 (C.p0_uniq h0 (C.p0_symm h1)).symm
    rcases n3 m3 (C.p0_R h3) with e | e <;> rw [e] at h3
    · exact h13 (C.p0_uniq (C.p0_symm h1) (C.p0_symm h3))
    · exact h03 (C.p0_uniq (C.p0_symm h0) (C.p0_symm h3))
  · -- `v0 ~ v1`
    rcases n2 m2 (C.p0_R h2) with e | e <;> rw [e] at h2
    · exact h02 (C.p0_uniq (C.p0_symm h0) (C.p0_symm h2))
    rcases n4 m4 (C.p0_R h4) with e | e <;> rw [e] at h4
    · exact h24 (C.p0_uniq (C.p0_symm h2) (C.p0_symm h4))
    · exact h14 (C.p0_uniq h0 (C.p0_symm h4))

/-- Parity on a closed `7`-cycle `v0 … v6`: some vertex is solo in `P0`. -/
lemma odd7 (C : Core N R Pr P0) {v0 v1 v2 v3 v4 v5 v6 : Fin n}
    (n0 : ∀ z, R v0 z → z = v6 ∨ z = v1) (n1 : ∀ z, R v1 z → z = v0 ∨ z = v2)
    (n2 : ∀ z, R v2 z → z = v1 ∨ z = v3) (n3 : ∀ z, R v3 z → z = v2 ∨ z = v4)
    (n4 : ∀ z, R v4 z → z = v3 ∨ z = v5) (n5 : ∀ z, R v5 z → z = v4 ∨ z = v6)
    (n6 : ∀ z, R v6 z → z = v5 ∨ z = v0)
    (h02 : v0 ≠ v2) (h05 : v0 ≠ v5) (h13 : v1 ≠ v3) (h16 : v1 ≠ v6) (h24 : v2 ≠ v4)
    (h35 : v3 ≠ v5) (h46 : v4 ≠ v6) :
    ∃ u, (u = v0 ∨ u = v1 ∨ u = v2 ∨ u = v3 ∨ u = v4 ∨ u = v5 ∨ u = v6) ∧ ∀ v, ¬ P0 u v := by
  by_contra hno
  push Not at hno
  obtain ⟨m0, h0⟩ := hno v0 (by simp)
  obtain ⟨m1, h1⟩ := hno v1 (by simp)
  obtain ⟨m2, h2⟩ := hno v2 (by simp)
  obtain ⟨m3, h3⟩ := hno v3 (by simp)
  obtain ⟨m4, h4⟩ := hno v4 (by simp)
  obtain ⟨m5, h5⟩ := hno v5 (by simp)
  obtain ⟨m6, h6⟩ := hno v6 (by simp)
  rcases n0 m0 (C.p0_R h0) with e | e <;> rw [e] at h0
  · -- `v0 ~ v6`
    rcases n1 m1 (C.p0_R h1) with e | e <;> rw [e] at h1
    · exact h16 (C.p0_uniq h0 (C.p0_symm h1)).symm
    rcases n3 m3 (C.p0_R h3) with e | e <;> rw [e] at h3
    · exact h13 (C.p0_uniq (C.p0_symm h1) (C.p0_symm h3))
    rcases n5 m5 (C.p0_R h5) with e | e <;> rw [e] at h5
    · exact h35 (C.p0_uniq (C.p0_symm h3) (C.p0_symm h5))
    · exact h05 (C.p0_uniq (C.p0_symm h0) (C.p0_symm h5))
  · -- `v0 ~ v1`
    rcases n2 m2 (C.p0_R h2) with e | e <;> rw [e] at h2
    · exact h02 (C.p0_uniq (C.p0_symm h0) (C.p0_symm h2))
    rcases n4 m4 (C.p0_R h4) with e | e <;> rw [e] at h4
    · exact h24 (C.p0_uniq (C.p0_symm h2) (C.p0_symm h4))
    rcases n6 m6 (C.p0_R h6) with e | e <;> rw [e] at h6
    · exact h46 (C.p0_uniq (C.p0_symm h4) (C.p0_symm h6))
    · exact h16 (C.p0_uniq h0 (C.p0_symm h6))

/-- With no `H`-degree-`3` vertex, every non-isolated `y` lies on a closed `5`- or `7`-cycle
containing a `P0`-solo vertex. -/
lemma cyc (C : Core N R Pr P0) {y a : Fin n} (hya : R y a) :
    ∃ Q : Finset (Fin n), y ∈ Q ∧ Q.card ≤ 7 ∧ (∀ z ∈ Q, z ∈ N) ∧
      (∀ z ∈ Q, ∀ v, R z v → v ∈ Q) ∧ (∃ u ∈ Q, ∀ v, ¬ P0 u v) ∧
      (∀ S : Finset (Fin n), (∀ z ∈ S, ∀ v, R z v → v ∈ S) → ∀ z ∈ Q, z ∈ S → y ∈ S) := by
  have nb2 : ∀ {u p q z : Fin n}, R u p → R u q → p ≠ q → R u z → z = p ∨ z = q := by
    intro u p q z hp hq hpq hz
    by_contra h
    push Not at h
    exact no_deg3 C hp hq hz hpq (Ne.symm h.1) (Ne.symm h.2)
  obtain ⟨b, hba, hyb⟩ := C.deg1 hya
  have hNy := fun z => nb2 (z := z) hya hyb (Ne.symm hba)
  obtain ⟨a', ha'y, haa'⟩ := C.deg1 (C.symm hya)
  have hNa := fun z => nb2 (z := z) (C.symm hya) haa' (Ne.symm ha'y)
  obtain ⟨b', hb'y, hbb'⟩ := C.deg1 (C.symm hyb)
  have hNb := fun z => nb2 (z := z) (C.symm hyb) hbb' (Ne.symm hb'y)
  obtain ⟨pa, hpa, hpa'⟩ := C.pr_ex hya
  obtain ⟨pb, hpb, hpb'⟩ := C.pr_ex hyb
  have epa : pa = a' := by
    rcases hNa pa (C.pr_R hpa) with h | h
    · exact absurd h (C.pr_ne (C.pr_symm hpa))
    · exact h
  have epb : pb = b' := by
    rcases hNb pb (C.pr_R hpb) with h | h
    · exact absurd h (C.pr_ne (C.pr_symm hpb))
    · exact h
  rw [epa] at hpa hpa'
  rw [epb] at hpb hpb'
  have hay : a ≠ y := (C.ne_of_R hya).symm
  have hby : b ≠ y := (C.ne_of_R hyb).symm
  have ha'a : a' ≠ a := (C.ne_of_R haa').symm
  have hb'b : b' ≠ b := (C.ne_of_R hbb').symm
  have ha'b : a' ≠ b := fun e => hpa' (e ▸ hyb)
  have hb'a : b' ≠ a := fun e => hpb' (e ▸ hya)
  have ha'b' : a' ≠ b' := fun e => hba (C.pr_uniq (C.pr_symm hpb) (e ▸ C.pr_symm hpa))
  have hyN : y ∈ N := C.memN hya
  have haN : a ∈ N := C.memN (C.symm hya)
  have hbN : b ∈ N := C.memN (C.symm hyb)
  have ha'N : a' ∈ N := C.memN (C.symm haa')
  have hb'N : b' ∈ N := C.memN (C.symm hbb')
  obtain ⟨a'', ha''a, ha'a''⟩ := C.deg1 (C.symm haa')
  have hNa' := fun z => nb2 (z := z) (C.symm haa') ha'a'' (Ne.symm ha''a)
  have ha''y : a'' ≠ y := fun e => hpa' (C.symm (e ▸ ha'a''))
  have ha''b : a'' ≠ b := by
    intro e
    rcases hNb a' (C.symm (e ▸ ha'a'')) with h | h
    · exact ha'y h
    · exact ha'b' h
  have ha''a' : a'' ≠ a' := (C.ne_of_R ha'a'').symm
  by_cases hc5 : a'' = b'
  · rw [hc5] at ha'a'' hNa'
    have hNb' := fun z => nb2 (z := z) (C.symm hbb') (C.symm ha'a'') (Ne.symm ha'b)
    refine ⟨{y, a, a', b', b}, by simp, (card_le5 _ _ _ _ _).trans (by norm_num), ?_, ?_, ?_, ?_⟩
    · intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl <;> assumption
    · intro z hz v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
      rcases hz with rfl | rfl | rfl | rfl | rfl
      · rcases hNy v hv with h | h <;> simp [h]
      · rcases hNa v hv with h | h <;> simp [h]
      · rcases hNa' v hv with h | h <;> simp [h]
      · rcases hNb' v hv with h | h <;> simp [h]
      · rcases hNb v hv with h | h <;> simp [h]
    · obtain ⟨u, hu, hu'⟩ := odd5 C (v0 := y) (v1 := a) (v2 := a') (v3 := b') (v4 := b)
        (fun z hz => (hNy z hz).symm) hNa hNa' (fun z hz => (hNb' z hz).symm)
        (fun z hz => by rcases hNb z hz with h | h <;> simp [h])
        ha'y.symm hb'y.symm hb'a.symm hba.symm ha'b
      refine ⟨u, ?_, hu'⟩
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hu with h | h | h | h | h <;> simp [h]
    · intro S hS z hz hzS
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      have ha_y : a ∈ S → y ∈ S := fun h => hS a h y (C.symm hya)
      have hb_y : b ∈ S → y ∈ S := fun h => hS b h y (C.symm hyb)
      rcases hz with rfl | rfl | rfl | rfl | rfl
      · exact hzS
      · exact ha_y hzS
      · exact ha_y (hS _ hzS a (C.symm haa'))
      · exact hb_y (hS _ hzS b (C.symm hbb'))
      · exact hb_y hzS
  · -- the `7`-cycle case
    obtain ⟨d, hd⟩ := C.partner hya hpa hpa' ha'a''
    obtain ⟨b'', hb''b, hb'b''⟩ := C.deg1 (C.symm hbb')
    obtain ⟨e', he'⟩ := C.partner hyb hpb hpb' hb'b''
    have hda : d ≠ a := fun e => ha''a' (C.pr_uniq (C.pr_symm (e ▸ hd)) hpa)
    have hdb : d ≠ b := fun e => hc5 (C.pr_uniq (C.pr_symm (e ▸ hd)) hpb)
    have hdy : d ≠ y := C.pr_ne (C.pr_symm hd)
    have hda' : d ≠ a' := fun e => ha''a (C.pr_uniq (C.pr_symm (e ▸ hd)) (C.pr_symm hpa))
    have hdb' : d ≠ b' := fun e => ha''b (C.pr_uniq (C.pr_symm (e ▸ hd)) (C.pr_symm hpb))
    have Ra''d := C.pr_R hd
    have hb'd : R b' d := by
      rcases C.three hpa hpb hd hba.symm hb'a.symm ha''a.symm hda.symm ha''b.symm hdb.symm he'
        with h | h | h | h | h | h
      · exfalso
        rcases hNa b' (C.symm (h ▸ hb'b'')) with h' | h'
        · exact hb'y h'
        · exact ha'b' h'.symm
      · exfalso
        rcases hNa' b' (C.symm (h ▸ hb'b'')) with h' | h'
        · exact hb'a h'
        · exact hc5 h'.symm
      · exact absurd h hb''b
      · exact absurd (h ▸ hb'b'') C.irr
      · exact absurd (no_deg3 C (C.symm ha'a'') Ra''d (C.symm (h ▸ hb'b'')) hda'.symm ha'b'
          hdb') id
      · exact h ▸ hb'b''
    have hNa'' := fun z => nb2 (z := z) (C.symm ha'a'') Ra''d hda'.symm
    have hNd := fun z => nb2 (z := z) (C.symm Ra''d) (C.symm hb'd) hc5
    have hNb' := fun z => nb2 (z := z) (C.symm hbb') hb'd hdb.symm
    have ha''N : a'' ∈ N := C.memN (C.symm ha'a'')
    have hdN : d ∈ N := C.memN (C.symm Ra''d)
    refine ⟨{y, a, a', a'', d, b', b}, by simp, card_le7 _ _ _ _ _ _ _, ?_, ?_, ?_, ?_⟩
    · intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    · intro z hz v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
      rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rcases hNy v hv with h | h <;> simp [h]
      · rcases hNa v hv with h | h <;> simp [h]
      · rcases hNa' v hv with h | h <;> simp [h]
      · rcases hNa'' v hv with h | h <;> simp [h]
      · rcases hNd v hv with h | h <;> simp [h]
      · rcases hNb' v hv with h | h <;> simp [h]
      · rcases hNb v hv with h | h <;> simp [h]
    · obtain ⟨u, hu, hu'⟩ := odd7 C (v0 := y) (v1 := a) (v2 := a') (v3 := a'') (v4 := d)
        (v5 := b') (v6 := b)
        (fun z hz => (hNy z hz).symm) hNa hNa' hNa'' hNd (fun z hz => (hNb' z hz).symm)
        (fun z hz => (hNb z hz).symm)
        ha'y.symm hb'y.symm ha''a.symm hba.symm hda'.symm hc5 hdb
      refine ⟨u, ?_, hu'⟩
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hu with h | h | h | h | h | h | h <;> simp [h]
    · intro S hS z hz hzS
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      have ha_y : a ∈ S → y ∈ S := fun h => hS a h y (C.symm hya)
      have hb_y : b ∈ S → y ∈ S := fun h => hS b h y (C.symm hyb)
      have ha'_y : a' ∈ S → y ∈ S := fun h => ha_y (hS a' h a (C.symm haa'))
      have hb'_y : b' ∈ S → y ∈ S := fun h => hb_y (hS b' h b (C.symm hbb'))
      rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hzS
      · exact ha_y hzS
      · exact ha'_y hzS
      · exact ha'_y (hS _ hzS a' (C.symm ha'a''))
      · exact hb'_y (hS _ hzS b' (C.symm hb'd))
      · exact hb'_y hzS
      · exact hb_y hzS

/-- **The abstract core is contradictory.** -/
theorem core_false (C : Core N R Pr P0) : False := by
  obtain ⟨s1, hs1, s2, hs2, hs12⟩ := Finset.one_lt_card.mp (show 1 < N.card by rw [C.card]; norm_num)
  obtain ⟨y, a, hya⟩ : ∃ y a, R y a := by
    rcases C.solo hs1 hs2 hs12 with ⟨v, hv⟩ | ⟨v, hv⟩
    · exact ⟨s1, v, C.p0_R hv⟩
    · exact ⟨s2, v, C.p0_R hv⟩
  obtain ⟨Q1, -, hQ1c, hQ1N, hQ1cl, ⟨u1, hu1, hu1'⟩, -⟩ := cyc C hya
  obtain ⟨w, hw⟩ : (N \ Q1).Nonempty := by
    rw [← Finset.card_pos]
    have h1 := Finset.card_sdiff_add_card_eq_card (s := Q1) (t := N) (fun z hz => hQ1N z hz)
    rw [C.card] at h1
    omega
  obtain ⟨hwN, hwQ1⟩ := Finset.mem_sdiff.mp hw
  have hwu1 : w ≠ u1 := fun e => hwQ1 (e ▸ hu1)
  obtain ⟨v, hv⟩ : ∃ v, P0 w v := by
    rcases C.solo hwN (hQ1N u1 hu1) hwu1 with h | ⟨v, hv⟩
    · exact h
    · exact absurd hv (hu1' v)
  obtain ⟨Q2, -, -, hQ2N, -, ⟨u2, hu2, hu2'⟩, hconn⟩ := cyc C (C.p0_R hv)
  have hu12 : u2 = u1 := by
    by_contra h
    rcases C.solo (hQ2N u2 hu2) (hQ1N u1 hu1) h with ⟨v', hv'⟩ | ⟨v', hv'⟩
    · exact hu2' v' hv'
    · exact hu1' v' hv'
  exact hwQ1 (hconn Q1 hQ1cl u2 hu2 (hu12 ▸ hu1))

end Erdos628K9Deg11Core

namespace Erdos628K9NoDeg11

open Erdos628K8ClawFree10Reg Erdos628K9Deg11Core

variable {n : ℕ}

/-- **Partner lemma.** `xy` an edge, `col` a `7`-colouring of `G - x - y`, `a ∈ N(x) \ N[y]` and
`p ∈ N(x) ∩ N(y)` of the same colour, `q ∈ N(x)` non-adjacent to `p`. Then the colour of `q`
appears on another vertex of `N(x) - y`. -/
lemma partner_lemma (G : SimpleGraph (Fin n)) (hnot : ¬ G.Colorable 8)
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable 7)
    (hclaw : ∀ u a b c : Fin n, G.Adj u a → G.Adj u b → G.Adj u c →
      a ≠ b → b ≠ c → a ≠ c → G.Adj a b ∨ G.Adj b c ∨ G.Adj a c)
    (hdeg : ∀ u : Fin n, (Finset.univ.filter (fun v : Fin n => G.Adj u v)).card ≤ 12)
    {x y a p q : Fin n} (hxy : G.Adj x y)
    (hH : ∀ u, G.Adj x u →
      (Finset.univ.filter (fun s : Fin n => G.Adj x s ∧ s ≠ u ∧ ¬ G.Adj u s)).card ≤ 3)
    (col : Fin n → ℕ) (h1 : ∀ z, z ≠ x → z ≠ y → col z < 7)
    (h2 : ∀ z w, z ≠ x → z ≠ y → w ≠ x → w ≠ y → G.Adj z w → col z ≠ col w)
    (hxa : G.Adj x a) (hya : ¬ G.Adj y a) (hay : a ≠ y) (hxp : G.Adj x p) (hyp : G.Adj y p)
    (hap : a ≠ p) (hcap : col a = col p) (hxq : G.Adj x q) (hpq : ¬ G.Adj p q) (hqp : q ≠ p)
    (hsolo : ∀ z, G.Adj x z → z ≠ y → z ≠ q → col z ≠ col q) : False := by
  have hax : a ≠ x := hxa.ne'
  have hpx : p ≠ x := hxp.ne'
  have hpy : p ≠ y := hyp.ne'
  have hqy : q ≠ y := fun e => hpq (e ▸ hyp.symm)
  have hqx : q ≠ x := hxq.ne'
  have hcpq : col p ≠ col q := hsolo p hxp hpy hqp.symm
  have nap : ¬ G.Adj a p := fun h => h2 a p hax hay hpx hpy h hcap
  have htri : ∀ r s t : Fin n, G.Adj x r → G.Adj x s → G.Adj x t → r ≠ s → r ≠ t → s ≠ t →
      ¬ G.Adj r s → ¬ G.Adj r t → ¬ G.Adj s t → False :=
    fun r s t hr hs ht hrs hrt hst nrs nrt nst =>
      no_indep_triple G hclaw hr hs ht hrs hrt hst nrs nrt nst
  obtain ⟨w, hyw, hxw, hwx, hcw⟩ := cover_of_anticomplete (k := 9) (by norm_num) G hnot hxy col
    (fun z hz1 hz2 => by have := h1 z hz1 hz2; omega) h2 (col p) (col q)
    (by have := h1 p hpx hpy; omega) (by have := h1 q hqx hqy; omega) hcpq (by
      intro z hxz hyz hcz s hxs hsy hcs
      have hsq : s = q := by
        by_contra hsq
        exact hsolo s hxs hsy hsq hcs
      have hzp : z = p := by
        by_contra hzp
        have hza : z ≠ a := fun e => hya (e ▸ hyz)
        have hzx : z ≠ x := hxz.ne'
        have hzy : z ≠ y := hyz.ne'
        exact htri a p z hxa hxp hxz hap hza.symm (Ne.symm hzp) nap
          (fun h => h2 a z hax hay hzx hzy h (hcap.trans hcz.symm))
          (fun h => h2 p z hpx hpy hzx hzy h hcz.symm)
      rw [hsq, hzp]; exact hpq)
  have hwy : w ≠ y := hyw.ne'
  have hwp : w ≠ p := fun e => hxw (e ▸ hxp)
  have hwa : w ≠ a := fun e => hxw (e ▸ hxa)
  have nwp : ¬ G.Adj w p := fun h => h2 w p hwx hwy hpx hpy h hcw
  have nwa : ¬ G.Adj w a := fun h => h2 w a hwx hwy hax hay h (hcw.trans hcap.symm)
  -- `T`: common neighbours of `x, y` other than `p` seeing both `a` and `p`
  set T := Finset.univ.filter (fun t : Fin n => G.Adj x t ∧ G.Adj y t ∧ t ≠ p ∧ G.Adj t p ∧
    G.Adj t a) with hT
  have hTw : ∀ t ∈ T, ¬ G.Adj t w := by
    intro t ht htw
    obtain ⟨-, -, -, htp, hta⟩ := (Finset.mem_filter.mp ht).2
    rcases hclaw t a p w hta htp htw hap hwp.symm hwa.symm with h | h | h
    · exact nap h
    · exact nwp h.symm
    · exact nwa h.symm
  -- `|T| ≥ 3`
  set W := Finset.univ.filter (fun t : Fin n => G.Adj x t ∧ G.Adj y t) with hW
  have hW7 : 7 ≤ W.card := by
    have := common_nbrs_ge (k := 9) (by norm_num) G hnot hdbl hxy; omega
  set Hp := Finset.univ.filter (fun s : Fin n => G.Adj x s ∧ s ≠ p ∧ ¬ G.Adj p s) with hHp
  set Ha := Finset.univ.filter (fun s : Fin n => G.Adj x s ∧ s ≠ a ∧ ¬ G.Adj a s) with hHa
  have npa : ¬ G.Adj p a := fun h => nap h.symm
  have nay : ¬ G.Adj a y := fun h => hya h.symm
  have haHp : a ∈ Hp := by simp [hHp, hxa, hap, npa]
  have hyHa : y ∈ Ha := by simp [hHa, hxy, hay.symm, nay]
  have hpHa : p ∈ Ha.erase y := by simp [hHa, hxp, hap.symm, nap, hpy]
  have cHp : (Hp.erase a).card ≤ 2 := by
    rw [Finset.card_erase_of_mem haHp]; have : Hp.card ≤ 3 := hH p hxp; omega
  have cHa : ((Ha.erase y).erase p).card ≤ 1 := by
    rw [Finset.card_erase_of_mem hpHa, Finset.card_erase_of_mem hyHa]
    have : Ha.card ≤ 3 := hH a hxa; omega
  have hWsub : W ⊆ T ∪ {p} ∪ Hp.erase a ∪ (Ha.erase y).erase p := by
    intro t ht
    obtain ⟨hxt, hyt⟩ := (Finset.mem_filter.mp ht).2
    have hta : t ≠ a := fun e => hya (e ▸ hyt)
    have hty : t ≠ y := hyt.ne'
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_erase, hT, hHp, hHa,
      Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases htp : t = p
    · exact Or.inl (Or.inl (Or.inr htp))
    by_cases htp' : G.Adj t p
    · by_cases hta' : G.Adj t a
      · exact Or.inl (Or.inl (Or.inl ⟨hxt, hyt, htp, htp', hta'⟩))
      · exact Or.inr ⟨htp, hty, hxt, hta, fun h => hta' h.symm⟩
    · exact Or.inl (Or.inr ⟨hta, hxt, htp, fun h => htp' h.symm⟩)
  have hT3 : 3 ≤ T.card := by
    have h1 := Finset.card_le_card hWsub
    have h2 := Finset.card_union_le (T ∪ {p} ∪ Hp.erase a) ((Ha.erase y).erase p)
    have h3 := Finset.card_union_le (T ∪ {p}) (Hp.erase a)
    have h4 := Finset.card_union_le T {p}
    rw [Finset.card_singleton] at h4
    omega
  -- `w` has too many non-neighbours in `N(y)`
  set CN := Finset.univ.filter (fun z : Fin n => G.Adj y z ∧ G.Adj w z) with hCN
  have hCN7 : 7 ≤ CN.card := by
    have := common_nbrs_ge (k := 9) (by norm_num) G hnot hdbl hyw; omega
  have hdisj : Disjoint CN T := by
    rw [Finset.disjoint_left]
    intro z hz hzT
    exact hTw z hzT ((Finset.mem_filter.mp hz).2.2.symm)
  have hxU : x ∉ CN ∪ T := by
    simp only [Finset.mem_union, hCN, hT, Finset.mem_filter, Finset.mem_univ, true_and]
    rintro (⟨-, h⟩ | ⟨h, -⟩)
    · exact hxw h.symm
    · exact G.loopless.irrefl x h
  have hpU : p ∉ insert x (CN ∪ T) := by
    simp only [Finset.mem_insert, Finset.mem_union, hCN, hT, Finset.mem_filter,
      Finset.mem_univ, true_and]
    rintro (h | ⟨-, h⟩ | ⟨-, -, h, -⟩)
    · exact hpx h
    · exact nwp h
    · exact h rfl
  have hwU : w ∉ insert p (insert x (CN ∪ T)) := by
    simp only [Finset.mem_insert, Finset.mem_union, hCN, hT, Finset.mem_filter,
      Finset.mem_univ, true_and]
    rintro (h | h | ⟨-, h⟩ | ⟨h, -⟩)
    · exact hwp h
    · exact hwx h
    · exact G.loopless.irrefl w h
    · exact hxw h
  have hsub : insert w (insert p (insert x (CN ∪ T))) ⊆
      Finset.univ.filter (fun v : Fin n => G.Adj y v) := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_union, hCN, hT, Finset.mem_filter,
      Finset.mem_univ, true_and] at hz ⊢
    rcases hz with rfl | rfl | rfl | ⟨h, -⟩ | ⟨-, h, -⟩
    · exact hyw
    · exact hyp
    · exact hxy.symm
    · exact h
    · exact h
  have hc := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hwU, Finset.card_insert_of_notMem hpU,
    Finset.card_insert_of_notMem hxU, Finset.card_union_of_disjoint hdisj] at hc
  have := hdeg y
  omega

/-- **Exactly three doubleton colour classes.** In a `7`-colouring of `G - x - y` with
`|N(x)| = 11`, every colour is used on `N(x) - y` and classes have size `≤ 2`, so there are
exactly three doubletons: a fourth same-colour pair is impossible. -/
lemma pairs_three (G : SimpleGraph (Fin n)) (hnot : ¬ G.Colorable 8)
    {x y : Fin n} (hxy : G.Adj x y)
    (htri : ∀ r s t : Fin n, G.Adj x r → G.Adj x s → G.Adj x t → r ≠ s → r ≠ t → s ≠ t →
      ¬ G.Adj r s → ¬ G.Adj r t → ¬ G.Adj s t → False)
    (hx11 : (Finset.univ.filter (fun v : Fin n => G.Adj x v)).card = 11)
    (col : Fin n → ℕ) (h1 : ∀ z, z ≠ x → z ≠ y → col z < 7)
    (h2 : ∀ z w, z ≠ x → z ≠ y → w ≠ x → w ≠ y → G.Adj z w → col z ≠ col w)
    {u1 v1 u2 v2 u3 v3 q q' : Fin n}
    (hu1 : G.Adj x u1) (hv1 : G.Adj x v1) (hu1y : u1 ≠ y) (hv1y : v1 ≠ y) (huv1 : u1 ≠ v1)
    (hc1 : col u1 = col v1)
    (hu2 : G.Adj x u2) (hv2 : G.Adj x v2) (hu2y : u2 ≠ y) (hv2y : v2 ≠ y) (huv2 : u2 ≠ v2)
    (hc2 : col u2 = col v2)
    (hu3 : G.Adj x u3) (hv3 : G.Adj x v3) (hu3y : u3 ≠ y) (hv3y : v3 ≠ y) (huv3 : u3 ≠ v3)
    (hc3 : col u3 = col v3)
    (h12 : u1 ≠ u2) (h12' : u1 ≠ v2) (h13 : u1 ≠ u3) (h13' : u1 ≠ v3) (h23 : u2 ≠ u3)
    (h23' : u2 ≠ v3)
    (hq : G.Adj x q) (hq' : G.Adj x q') (hqy : q ≠ y) (hq'y : q' ≠ y) (hqq : q ≠ q')
    (hcq : col q = col q') :
    q = u1 ∨ q = v1 ∨ q = u2 ∨ q = v2 ∨ q = u3 ∨ q = v3 := by
  by_contra hno
  push Not at hno
  obtain ⟨n1, n1', n2, n2', n3, n3'⟩ := hno
  set S := (Finset.univ.filter (fun v : Fin n => G.Adj x v)).erase y with hS
  have hmem : ∀ z, G.Adj x z → z ≠ y → z ∈ S := fun z hz hzy => by simp [hS, hz, hzy]
  have hS10 : S.card = 10 := by
    rw [hS, Finset.card_erase_of_mem (by simp [hxy]), hx11]
  have hfib : ∀ c, (S.filter (fun z => col z = c)).card ≤ 2 := by
    intro c
    refine fiber_le_two G S col (fun r hr s hs hrs => ?_) (fun r hr s hs t ht hrs hrt hst
      nrs nrt nst => ?_) c
    · obtain ⟨hry, hr'⟩ := Finset.mem_erase.mp hr
      obtain ⟨hsy, hs'⟩ := Finset.mem_erase.mp hs
      have hxr := (Finset.mem_filter.mp hr').2
      have hxs := (Finset.mem_filter.mp hs').2
      exact h2 r s hxr.ne' hry hxs.ne' hsy hrs
    · exact htri r s t (Finset.mem_filter.mp (Finset.mem_erase.mp hr).2).2
        (Finset.mem_filter.mp (Finset.mem_erase.mp hs).2).2
        (Finset.mem_filter.mp (Finset.mem_erase.mp ht).2).2 hrs hrt hst nrs nrt nst
  have two : ∀ {r s : Fin n}, G.Adj x r → G.Adj x s → r ≠ y → s ≠ y → r ≠ s → col r = col s →
      2 ≤ (S.filter (fun z => col z = col r)).card := by
    intro r s hr hs hry hsy hrs hcrs
    exact Finset.one_lt_card.mpr ⟨r, by simp [hmem r hr hry], s, by simp [hmem s hs hsy, hcrs],
      hrs⟩
  have three : ∀ {r s t : Fin n}, G.Adj x r → G.Adj x s → G.Adj x t → r ≠ y → s ≠ y →
      t ≠ y → r ≠ s → r ≠ t → s ≠ t → col r = col s → col r = col t → False := by
    intro r s t hr hs ht hry hsy hty hrs hrt hst hcs hct
    have := three_le_card (s := S.filter (fun z => col z = col r))
      (by simp [hmem r hr hry]) (by simp [hmem s hs hsy, hcs]) (by simp [hmem t ht hty, hct])
      hrs hrt hst
    have := hfib (col r)
    omega
  have d12 : col u1 ≠ col u2 := fun h => three hu1 hu2 hv2 hu1y hu2y hv2y h12 h12' huv2 h
    (h.trans hc2)
  have d13 : col u1 ≠ col u3 := fun h => three hu1 hu3 hv3 hu1y hu3y hv3y h13 h13' huv3 h
    (h.trans hc3)
  have d23 : col u2 ≠ col u3 := fun h => three hu2 hu3 hv3 hu2y hu3y hv3y h23 h23' huv3 h
    (h.trans hc3)
  have d14 : col u1 ≠ col q := fun h => three hu1 hv1 hq hu1y hv1y hqy huv1 (Ne.symm n1) (Ne.symm n1') hc1 h
  have d24 : col u2 ≠ col q := fun h => three hu2 hv2 hq hu2y hv2y hqy huv2 (Ne.symm n2) (Ne.symm n2') hc2 h
  have d34 : col u3 ≠ col q := fun h => three hu3 hv3 hq hu3y hv3y hqy huv3 (Ne.symm n3) (Ne.symm n3') hc3 h
  set C : Finset ℕ := {col u1, col u2, col u3, col q} with hC
  have hCc : C.card = 4 := card_eq4 d12 d13 d14 d23 d24 d34
  have hCr : C ⊆ Finset.range 7 := by
    intro c hc
    simp only [hC, Finset.mem_insert, Finset.mem_singleton] at hc
    rw [Finset.mem_range]
    rcases hc with rfl | rfl | rfl | rfl
    · exact h1 u1 hu1.ne' hu1y
    · exact h1 u2 hu2.ne' hu2y
    · exact h1 u3 hu3.ne' hu3y
    · exact h1 q hq.ne' hqy
  have hsum : S.card = ∑ c ∈ Finset.range 7, (S.filter (fun z => col z = c)).card := by
    refine Finset.card_eq_sum_card_fiberwise (fun z hz => ?_)
    obtain ⟨hzy, hz'⟩ := Finset.mem_erase.mp hz
    exact Finset.mem_range.mpr (h1 z (Finset.mem_filter.mp hz').2.ne' hzy)
  have hge1 : ∀ c ∈ Finset.range 7 \ C, 1 ≤ (S.filter (fun z => col z = c)).card := by
    intro c hc
    have hc7 := Finset.mem_range.mp (Finset.mem_sdiff.mp hc).1
    obtain ⟨z, hxz, hyz, hcz⟩ := common_color_nat (k := 9) (by norm_num) G hnot hxy col
      (fun z hz1 hz2 => by have := h1 z hz1 hz2; omega) h2 c (by omega)
    exact Finset.card_pos.mpr ⟨z, by simp [hmem z hxz hyz.ne', hcz]⟩
  have hge2 : ∀ c ∈ C, 2 ≤ (S.filter (fun z => col z = c)).card := by
    intro c hc
    simp only [hC, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl
    · exact two hu1 hv1 hu1y hv1y huv1 hc1
    · exact two hu2 hv2 hu2y hv2y huv2 hc2
    · exact two hu3 hv3 hu3y hv3y huv3 hc3
    · exact two hq hq' hqy hq'y hqq hcq
  have hA := Finset.card_nsmul_le_sum _ _ _ hge1
  have hB := Finset.card_nsmul_le_sum _ _ _ hge2
  have hD := Finset.sum_sdiff hCr (f := fun c => (S.filter (fun z => col z = c)).card)
  have hE := Finset.card_sdiff_add_card_eq_card hCr
  rw [Finset.card_range, hCc] at hE
  rw [hCc, smul_eq_mul] at hB
  rw [smul_eq_mul] at hA
  omega

/-- **At most one solo vertex** in the outside colouring: `b₀b₂` an edge outside `N[x]`, `col` a
`7`-colouring of `G - b₀ - b₂`. `N(x)` avoids the colour of `x`, so it lies in `6` classes of size
`≤ 2`; two singleton classes would leave `≤ 10 < 11` places. -/
lemma solo_lemma (G : SimpleGraph (Fin n)) {x b0 b2 : Fin n}
    (htri : ∀ r s t : Fin n, G.Adj x r → G.Adj x s → G.Adj x t → r ≠ s → r ≠ t → s ≠ t →
      ¬ G.Adj r s → ¬ G.Adj r t → ¬ G.Adj s t → False)
    (hx11 : (Finset.univ.filter (fun v : Fin n => G.Adj x v)).card = 11)
    (hnb0 : ¬ G.Adj x b0) (hnb2 : ¬ G.Adj x b2) (hxb0 : x ≠ b0) (hxb2 : x ≠ b2)
    (col : Fin n → ℕ) (h1 : ∀ z, z ≠ b0 → z ≠ b2 → col z < 7)
    (h2 : ∀ z w, z ≠ b0 → z ≠ b2 → w ≠ b0 → w ≠ b2 → G.Adj z w → col z ≠ col w)
    {u1 u2 : Fin n} (hu1 : G.Adj x u1) (hu2 : G.Adj x u2) (hu12 : u1 ≠ u2)
    (hs1 : ∀ v, G.Adj x v → v ≠ u1 → col v ≠ col u1)
    (hs2 : ∀ v, G.Adj x v → v ≠ u2 → col v ≠ col u2) : False := by
  have hnb : ∀ z, G.Adj x z → z ≠ b0 ∧ z ≠ b2 := fun z hz =>
    ⟨fun e => hnb0 (by rw [← e]; exact hz), fun e => hnb2 (by rw [← e]; exact hz)⟩
  set S := Finset.univ.filter (fun v : Fin n => G.Adj x v) with hS
  set t := (Finset.range 7).erase (col x) with ht
  have hcx : col x < 7 := h1 x hxb0 hxb2
  have htc : t.card = 6 := by
    rw [ht, Finset.card_erase_of_mem (Finset.mem_range.mpr hcx), Finset.card_range]
  have hmap : ∀ z ∈ S, col z ∈ t := by
    intro z hz
    have hxz := (Finset.mem_filter.mp hz).2
    obtain ⟨hz0, hz2⟩ := hnb z hxz
    exact Finset.mem_erase.mpr ⟨fun e => h2 x z hxb0 hxb2 hz0 hz2 hxz e.symm,
      Finset.mem_range.mpr (h1 z hz0 hz2)⟩
  have hsum := Finset.card_eq_sum_card_fiberwise hmap
  have hfib : ∀ c, (S.filter (fun z => col z = c)).card ≤ 2 := by
    intro c
    refine fiber_le_two G S col (fun r hr s hs hrs => ?_) (fun r hr s hs u hu hrs hru hsu
      nrs nru nsu => ?_) c
    · obtain ⟨hr0, hr2⟩ := hnb r (Finset.mem_filter.mp hr).2
      obtain ⟨hs0, hs2⟩ := hnb s (Finset.mem_filter.mp hs).2
      exact h2 r s hr0 hr2 hs0 hs2 hrs
    · exact htri r s u (Finset.mem_filter.mp hr).2 (Finset.mem_filter.mp hs).2
        (Finset.mem_filter.mp hu).2 hrs hru hsu nrs nru nsu
  have hone : ∀ {u}, G.Adj x u → (∀ v, G.Adj x v → v ≠ u → col v ≠ col u) →
      (S.filter (fun z => col z = col u)).card ≤ 1 := by
    intro u hu hsu
    refine Finset.card_le_one.mpr (fun a ha b hb => ?_)
    have ha' := Finset.mem_filter.mp ha
    have hb' := Finset.mem_filter.mp hb
    by_contra hab
    by_cases hau : a = u
    · exact hsu b (Finset.mem_filter.mp hb'.1).2 (fun e => hab (hau.trans e.symm)) hb'.2
    · exact hsu a (Finset.mem_filter.mp ha'.1).2 hau ha'.2
  have hc12 : col u1 ≠ col u2 := fun e => hs1 u2 hu2 hu12.symm e.symm
  set D : Finset ℕ := {col u1, col u2} with hD
  have hDc : D.card = 2 := Finset.card_pair hc12
  have hDt : D ⊆ t := by
    intro c hc
    simp only [hD, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl
    · exact hmap _ (by simp [hS, hu1])
    · exact hmap _ (by simp [hS, hu2])
  have hA := Finset.sum_le_card_nsmul (t \ D) (fun c => (S.filter (fun z => col z = c)).card) 2
    (fun c _ => hfib c)
  have hB := Finset.sum_le_card_nsmul D (fun c => (S.filter (fun z => col z = c)).card) 1
    (by
      intro c hc
      simp only [hD, Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl
      · exact hone hu1 hs1
      · exact hone hu2 hs2)
  have hE := Finset.sum_sdiff hDt (f := fun c => (S.filter (fun z => col z = c)).card)
  have hF := Finset.card_sdiff_add_card_eq_card hDt
  rw [smul_eq_mul] at hA hB
  rw [hDc] at hB hF
  rw [htc] at hF
  rw [hx11] at hsum
  omega

/-- **No vertex of degree `11`** in a claw-free double-critical `9`-chromatic graph with maximum
degree `≤ 12`, at a vertex that is not an apex. -/
theorem dc_k9_claw_free_no_deg_11 (G : SimpleGraph (Fin n)) (hnot : ¬ G.Colorable 8)
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable 7)
    (hno_iso : ∀ v : Fin n, ∃ w : Fin n, G.Adj v w)
    (hclaw : ∀ u a b c : Fin n, G.Adj u a → G.Adj u b → G.Adj u c →
      a ≠ b → b ≠ c → a ≠ c → G.Adj a b ∨ G.Adj b c ∨ G.Adj a c)
    (hdeg : ∀ u : Fin n, (Finset.univ.filter (fun v : Fin n => G.Adj u v)).card ≤ 12)
    (x : Fin n) (hnon_apex : ∃ b : Fin n, b ≠ x ∧ ¬ G.Adj x b)
    (hx : (Finset.univ.filter (fun v : Fin n => G.Adj x v)).card = 11) : False := by
  have htri : ∀ r s t : Fin n, G.Adj x r → G.Adj x s → G.Adj x t → r ≠ s → r ≠ t → s ≠ t →
      ¬ G.Adj r s → ¬ G.Adj r t → ¬ G.Adj s t → False :=
    fun r s t hr hs ht hrs hrt hst nrs nrt nst =>
      no_indep_triple G hclaw hr hs ht hrs hrt hst nrs nrt nst
  have hH : ∀ u, G.Adj x u →
      (Finset.univ.filter (fun s : Fin n => G.Adj x s ∧ s ≠ u ∧ ¬ G.Adj u s)).card ≤ 3 := by
    intro u hxu
    have h1 := card_cn_add_non G hxu
    have h2 := common_nbrs_ge (k := 9) (by norm_num) G hnot hdbl hxu
    rw [hx] at h1
    omega
  have hcolex : ∀ y : Fin n, ∃ col : Fin n → ℕ, G.Adj x y →
      (∀ z, z ≠ x → z ≠ y → col z < 7) ∧
      (∀ z w, z ≠ x → z ≠ y → w ≠ x → w ≠ y → G.Adj z w → col z ≠ col w) := by
    intro y
    by_cases h : G.Adj x y
    · obtain ⟨col, h1, h2⟩ := nat_coloring_of_edge (k := 9) G hdbl h
      exact ⟨col, fun _ => ⟨fun z a b => by have := h1 z a b; omega, h2⟩⟩
    · exact ⟨fun _ => 0, fun h' => absurd h' h⟩
  choose colY hcolY using hcolex
  -- an edge `b₀b₂` outside `N[x]`
  obtain ⟨b0, hb0x, hnb0⟩ := hnon_apex
  have hedge : ∃ b2, G.Adj b0 b2 ∧ b2 ≠ x ∧ ¬ G.Adj x b2 := by
    by_contra hno
    push Not at hno
    obtain ⟨w, hb0w⟩ := hno_iso b0
    obtain ⟨col0, hc1, hc2⟩ := nat_coloring_of_edge (k := 9) G hdbl hb0w
    have hxw : x ≠ w := fun h => hnb0 (by rw [h]; exact hb0w.symm)
    obtain ⟨z, hb0z, hwz, hcz⟩ := common_color_nat (k := 9) (by norm_num) G hnot hb0w col0 hc1
      hc2 (col0 x) (hc1 x hb0x.symm hxw)
    have hzx : z ≠ x := fun h => hnb0 (by rw [← h]; exact hb0z.symm)
    exact hc2 x z hb0x.symm hxw hb0z.ne' hwz.ne' (hno z hb0z hzx) hcz.symm
  obtain ⟨b2, hb0b2, hb2x, hnb2⟩ := hedge
  obtain ⟨col0, hc01, hc02⟩ := nat_coloring_of_edge (k := 9) G hdbl hb0b2
  have hnb : ∀ z, G.Adj x z → z ≠ b0 ∧ z ≠ b2 := fun z hz =>
    ⟨fun e => hnb0 (by rw [← e]; exact hz), fun e => hnb2 (by rw [← e]; exact hz)⟩
  have prR : ∀ {y u v : Fin n}, (G.Adj x y ∧ G.Adj x u ∧ G.Adj x v ∧ u ≠ y ∧ v ≠ y ∧ u ≠ v ∧
      colY y u = colY y v) → ¬ G.Adj u v := by
    rintro y u v ⟨hxy, hxu, hxv, huy, hvy, -, hc⟩ h
    exact (hcolY y hxy).2 u v hxu.ne' huy hxv.ne' hvy h hc
  have p0R : ∀ {u v : Fin n}, (G.Adj x u ∧ G.Adj x v ∧ u ≠ v ∧ col0 u = col0 v) →
      ¬ G.Adj u v := by
    rintro u v ⟨hxu, hxv, -, hc⟩ h
    exact hc02 u v (hnb u hxu).1 (hnb u hxu).2 (hnb v hxv).1 (hnb v hxv).2 h hc
  have C : Core (Finset.univ.filter (fun z : Fin n => G.Adj x z))
      (fun u v => G.Adj x u ∧ G.Adj x v ∧ u ≠ v ∧ ¬ G.Adj u v)
      (fun y u v => G.Adj x y ∧ G.Adj x u ∧ G.Adj x v ∧ u ≠ y ∧ v ≠ y ∧ u ≠ v ∧
        colY y u = colY y v)
      (fun u v => G.Adj x u ∧ G.Adj x v ∧ u ≠ v ∧ col0 u = col0 v) := by
    refine
      { memN := fun h => by simp [h.1]
        irr := fun h => h.2.2.1 rfl
        symm := fun h => ⟨h.2.1, h.1, h.2.2.1.symm, fun e => h.2.2.2 e.symm⟩
        tri := fun h1 h2 h3 => htri _ _ _ h1.1 h1.2.1 h2.2.1 h1.2.2.1 h3.2.2.1 h2.2.2.1
          h1.2.2.2 h3.2.2.2 h2.2.2.2
        deg3 := ?_
        deg1 := ?_
        pr_R := fun h => ⟨h.2.1, h.2.2.1, h.2.2.2.2.2.1, prR h⟩
        pr_ne := fun h => h.2.2.2.1
        pr_symm := fun h => ⟨h.1, h.2.2.1, h.2.1, h.2.2.2.2.1, h.2.2.2.1, h.2.2.2.2.2.1.symm,
          h.2.2.2.2.2.2.symm⟩
        pr_uniq := ?_
        pr_ex := ?_
        partner := ?_
        three := ?_
        p0_R := fun h => ⟨h.1, h.2.1, h.2.2.1, p0R h⟩
        p0_uniq := ?_
        p0_symm := fun h => ⟨h.2.1, h.1, h.2.2.1.symm, h.2.2.2.symm⟩
        solo := ?_
        card := hx }
    · intro u a b c d ha hb hc hd hab hac had hbc hbd hcd
      have mem : ∀ {z}, (G.Adj x u ∧ G.Adj x z ∧ u ≠ z ∧ ¬ G.Adj u z) →
          z ∈ Finset.univ.filter (fun s : Fin n => G.Adj x s ∧ s ≠ u ∧ ¬ G.Adj u s) :=
        fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2.1, h.2.2.1.symm, h.2.2.2⟩
      have h4 := four_le_card (mem ha) (mem hb) (mem hc) (mem hd) hab hac had hbc hbd hcd
      have := hH u ha.1
      omega
    · intro u v h
      by_contra hno
      exact no_non_nbr_deg_one (k := 9) (by norm_num) G hnot hdbl (u := x) (x := v) (y := u)
        h.2.1 h.1 h.2.2.1 (fun e => h.2.2.2 e.symm)
        (fun z hxz hzu hzv => by
          by_contra hn
          exact hno ⟨z, hzv, h.1, hxz, hzu.symm, hn⟩)
    · intro y u v w hv hw
      by_contra hvw
      exact htri u v w hv.2.1 hv.2.2.1 hw.2.2.1 hv.2.2.2.2.2.1 hw.2.2.2.2.2.1 hvw (prR hv)
        (prR hw) (prR ⟨hv.1, hv.2.2.1, hw.2.2.1, hv.2.2.2.2.1, hw.2.2.2.2.1, hvw,
          hv.2.2.2.2.2.2.symm.trans hw.2.2.2.2.2.2⟩)
    · intro y a h
      obtain ⟨hxy, hxa, hya, nya⟩ := h
      obtain ⟨h1, h2⟩ := hcolY y hxy
      obtain ⟨z, hxz, hyz, hcz⟩ := common_color_nat (k := 9) (by norm_num) G hnot hxy (colY y)
        (fun z a b => by have := h1 z a b; omega) h2 (colY y a)
        (by have := h1 a hxa.ne' (Ne.symm hya); omega)
      exact ⟨z, ⟨hxy, hxa, hxz, Ne.symm hya, hyz.ne', fun e => nya (by rw [e]; exact hyz),
        hcz.symm⟩, fun h => h.2.2.2 hyz⟩
    · intro y a p q hya hp hyp hpq
      obtain ⟨hxy, hxa, -, nya⟩ := hya
      obtain ⟨-, -, hxp, hay, hpy, hap, hcap⟩ := hp
      have Ayp : G.Adj y p := by
        by_contra h
        exact hyp ⟨hxy, hxp, Ne.symm hpy, h⟩
      obtain ⟨-, hxq, hpq', npq⟩ := hpq
      by_contra hno
      obtain ⟨h1, h2⟩ := hcolY y hxy
      have hqy : q ≠ y := fun e => npq (by rw [e]; exact Ayp.symm)
      exact partner_lemma G hnot hdbl hclaw hdeg hxy hH (colY y) h1 h2 hxa nya hay hxp Ayp hap
        hcap hxq npq (Ne.symm hpq')
        (fun z hxz hzy hzq hc => hno ⟨z, hxy, hxq, hxz, hqy, hzy, Ne.symm hzq, hc.symm⟩)
    · intro y u1 v1 u2 v2 u3 v3 q q' p1 p2 p3 h12 h12' h13 h13' h23 h23' pq
      obtain ⟨hxy, hu1, hv1, hu1y, hv1y, huv1, hc1⟩ := p1
      obtain ⟨-, hu2, hv2, hu2y, hv2y, huv2, hc2⟩ := p2
      obtain ⟨-, hu3, hv3, hu3y, hv3y, huv3, hc3⟩ := p3
      obtain ⟨-, hq, hq', hqy, hq'y, hqq, hcq⟩ := pq
      obtain ⟨h1, h2⟩ := hcolY y hxy
      exact pairs_three G hnot hxy htri hx (colY y) h1 h2 hu1 hv1 hu1y hv1y huv1 hc1 hu2 hv2
        hu2y hv2y huv2 hc2 hu3 hv3 hu3y hv3y huv3 hc3 h12 h12' h13 h13' h23 h23' hq hq' hqy
        hq'y hqq hcq
    · intro u v w hv hw
      by_contra hvw
      exact htri u v w hv.1 hv.2.1 hw.2.1 hv.2.2.1 hw.2.2.1 hvw (p0R hv) (p0R hw)
        (p0R ⟨hv.2.1, hw.2.1, hvw, hv.2.2.2.symm.trans hw.2.2.2⟩)
    · intro u1 u2 hu1 hu2 h12
      have hxu1 : G.Adj x u1 := (Finset.mem_filter.mp hu1).2
      have hxu2 : G.Adj x u2 := (Finset.mem_filter.mp hu2).2
      by_contra hno
      exact solo_lemma G htri hx hnb0 hnb2 (Ne.symm hb0x) (Ne.symm hb2x) col0
        (fun z a b => by have := hc01 z a b; omega) hc02 hxu1 hxu2 h12
        (fun v hxv hv hc => hno (Or.inl ⟨v, hxu1, hxv, Ne.symm hv, hc.symm⟩))
        (fun v hxv hv hc => hno (Or.inr ⟨v, hxu2, hxv, Ne.symm hv, hc.symm⟩))
  exact core_false C

/-- **Corollary.** A `K_9`-free `9`-chromatic claw-free double-critical graph without isolated
vertices has no apex vertex and is `12`-regular. -/
theorem dc_k9_claw_free_12_regular (G : SimpleGraph (Fin n)) (hnot : ¬ G.Colorable 8)
    (hcf : G.CliqueFree 9)
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable 7)
    (hno_iso : ∀ v : Fin n, ∃ w : Fin n, G.Adj v w)
    (hclaw : ∀ u a b c : Fin n, G.Adj u a → G.Adj u b → G.Adj u c →
      a ≠ b → b ≠ c → a ≠ c → G.Adj a b ∨ G.Adj b c ∨ G.Adj a c) :
    (∀ u : Fin n, ∃ b : Fin n, b ≠ u ∧ ¬ G.Adj u b) ∧
    ∀ u : Fin n, (Finset.univ.filter (fun v : Fin n => G.Adj u v)).card = 12 := by
  obtain ⟨hna, hdeg⟩ :=
    Erdos628DCK9ClawFreeReduction.dc_k9_claw_free_reduction G hnot hcf hdbl hno_iso hclaw
  refine ⟨hna, fun u => ?_⟩
  rcases hdeg u with h | h
  · exact (dc_k9_claw_free_no_deg_11 G hnot hdbl hno_iso hclaw
      (fun v => by rcases hdeg v with h' | h' <;> omega) u (hna u) h).elim
  · exact h

end Erdos628K9NoDeg11
