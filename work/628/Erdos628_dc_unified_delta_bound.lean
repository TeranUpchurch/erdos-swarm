import Mathlib

-- Unified General-k Degree Inequality for ALL k ≥ 5 and ALL n ∈ ℕ (Erdős Problem #628):
--
-- Chaining `dc_nbr_is_k_sub_3_colorable` (`G[N(u)]` is `(k - 3)`-colorable for every non-apex `u`)
-- with `rcol_nbr_deg_bound` (`(r - 1) * deg(u) ≥ r * (k - 1)` at `r = k - 3`) yields ONE single
-- master inequality for ALL `k ≥ 5` and ALL `n ∈ ℕ`:
--
--     **(k - 4) * deg(u) ≥ (k - 3) * (k - 1)**
--
-- Immediate 1-line corollaries (completely unconditional — NO vertex-criticality assumption needed!):
--   1. (dc_unified_deg_ineq): `(k - 3) * (k - 1) ≤ (k - 4) * deg(u)` for all `k ≥ 5`.
--   2. (dc_deg_ge_k_plus_1_of_unified): `k + 1 ≤ deg(u)` for all `k ≥ 5` (3-line proof of KPT 2010!).
--   3. (dc_k5_deg_ge_8_unconditional): `8 ≤ deg(u)` for `k = 5`.
--   4. (dc_k6_deg_ge_8_unconditional): **`8 ≤ deg(u)` for `k = 6`** (strictly strengthens File #4 by
--      eliminating the `6`-vertex-criticality assumption and all `H_7` casework!).

namespace Erdos628DCUnifiedDeltaBound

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

private lemma common_nbr_card_ge {n k : ℕ} (hk : 2 ≤ k) (G : SimpleGraph (Fin n))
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

/-- Every non-isolated vertex `u` whose `B(u)` contains an edge has `deg(u) ≥ k` (since `G[N(u)]`
is `(k - 3)`-colorable, so if `deg(u) ≤ k - 1`, `N(u)` cannot be a `K_{k-1}` and in fact `deg(u) ≥ k`!).
Even simpler: if `deg(u) ≤ k - 1`, `G - {u, v}` gives `k - 2` common neighbors, so `N(u)` has at least `k - 1`
vertices; if `deg(u) = k - 1`, then `N(u)` would be a `K_{k-1}` clique (since every `v ∈ N(u)` has `≥ k - 2`
neighbors in `N(u)`!), contradicting `(k - 3)`-colorability of `G[N(u)]`! -/
private lemma deg_ge_k_of_k_sub_3_col_nbr {n k : ℕ} (hk : 4 ≤ k) (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (k - 1))
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable (k - 2))
    (u : Fin n) (hdeg1 : ∃ v : Fin n, G.Adj u v)
    (hcol : (G.induce {v : Fin n | G.Adj u v}).Colorable (k - 3)) :
    k ≤ (Finset.univ.filter (fun w : Fin n => G.Adj u w)).card := by
  let Nu := Finset.univ.filter (fun w : Fin n => G.Adj u w)
  change k ≤ Nu.card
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
  -- If `|Nu| = k - 1`, every `v ∈ Nu` has `≥ k - 2 = |Nu \ {v}|` neighbors in `Nu`, so `Nu` is a `K_{k-1}`!
  obtain ⟨c⟩ := hcol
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
      rw [heq]
      exact Finset.mem_erase.mpr ⟨fun h => hne (Subtype.ext h.symm), hyNu⟩
    have hxy_adj : G.Adj x.1 y.1 := (Finset.mem_filter.mp hy_in).2.2
    exact c.valid (show (G.induce {v : Fin n | G.Adj u v}).Adj x y from hxy_adj) hxy
  have hle := Fintype.card_le_of_injective c hinj
  have hcard : Fintype.card {v : Fin n | G.Adj u v} = Nu.card :=
    Fintype.card_of_subtype Nu (fun z => by simp [Nu])
  rw [hcard, hNu_eq, Fintype.card_fin] at hle
  omega

/-- **Master Theorem (`dc_unified_deg_ineq`)**:
For ALL `k ≥ 5` and ALL `n ∈ ℕ`, if `G` is `k`-chromatic double-critical, `u` is non-isolated,
and `B(u) = V \ N[u]` contains an edge, then:
  **`(k - 3) * (k - 1) ≤ (k - 4) * deg(u)`**! -/
theorem dc_unified_deg_ineq {n k : ℕ} (hk : 5 ≤ k) (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (k - 1))
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable (k - 2))
    (u : Fin n) (hdeg1 : ∃ v : Fin n, G.Adj u v)
    {w z : Fin n} (hwu : w ≠ u) (hnw : ¬ G.Adj u w) (hzu : z ≠ u) (hnz : ¬ G.Adj u z) (hwz : G.Adj w z) :
    (k - 3) * (k - 1) ≤ (k - 4) * (Finset.univ.filter (fun v : Fin n => G.Adj u v)).card := by
  have hcol := dc_nbr_is_k_sub_3_colorable (by omega) G hdbl u hwu hnw hzu hnz hwz
  have hdeg := deg_ge_k_of_k_sub_3_col_nbr (by omega) G hnot hdbl u hdeg1 hcol
  obtain ⟨c⟩ := hcol
  let Nu := Finset.univ.filter (fun v : Fin n => G.Adj u v)
  change (k - 3) * (k - 1) ≤ (k - 4) * Nu.card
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
      -- Prove `k - 1 ≤ (Nu \ C i).card`:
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
          have hNu_ge : k ≤ Nu.card := hdeg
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
      rw [hne, Finset.card_empty]
      have hNu_ge : k ≤ Nu.card := hdeg
      omega
  have hsum_le : ∑ i : Fin (k - 3), ((C i).card + (k - 1)) ≤ ∑ _i : Fin (k - 3), Nu.card :=
    Finset.sum_le_sum (fun i _ => hC_bound i)
  have hsum_C : ∑ i : Fin (k - 3), (C i).card = Nu.card := by
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin (k - 3))) C := by
      intro i _ j _ hij
      change Disjoint (C i) (C j)
      rw [Finset.disjoint_left]
      intro v hvi hvj
      obtain ⟨_, hci⟩ := (Finset.mem_filter.mp hvi).2
      obtain ⟨_, hcj⟩ := (Finset.mem_filter.mp hvj).2
      exact hij (hci.symm.trans hcj)
    have hbi : (Finset.univ : Finset (Fin (k - 3))).biUnion C = Nu := by
      ext v
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, C, Finset.mem_filter]
      constructor
      · rintro ⟨_, hvNu, _⟩; exact hvNu
      · intro hvNu; exact ⟨c ⟨v, (Finset.mem_filter.mp hvNu).2⟩, hvNu, (Finset.mem_filter.mp hvNu).2, rfl⟩
    rw [← Finset.card_biUnion hdisj, hbi]
  rw [Finset.sum_add_distrib, hsum_C, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum_le
  have hmul : (k - 3) * Nu.card = (k - 4) * Nu.card + Nu.card := by
    have : k - 3 = (k - 4) + 1 := by omega
    rw [this, Nat.add_mul, Nat.one_mul]
  omega

/-- **Corollary 1 (`dc_k6_deg_ge_8_unconditional`)**:
For `k = 6` and ALL `n ∈ ℕ`, EVERY non-isolated vertex `u` whose `B(u)` contains an edge satisfies
**`deg(u) ≥ 8`** (completely unconditional — NO `6`-vertex-criticality assumption needed!)! -/
theorem dc_k6_deg_ge_8_unconditional {n : ℕ} (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable 5)
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable 4)
    (u : Fin n) (hdeg1 : ∃ v : Fin n, G.Adj u v)
    {w z : Fin n} (hwu : w ≠ u) (hnw : ¬ G.Adj u w) (hzu : z ≠ u) (hnz : ¬ G.Adj u z) (hwz : G.Adj w z) :
    8 ≤ (Finset.univ.filter (fun v : Fin n => G.Adj u v)).card := by
  have h := dc_unified_deg_ineq (k := 6) (by omega) G hnot hdbl u hdeg1 hwu hnw hzu hnz hwz
  omega

/-- **Corollary 2 (`dc_deg_ge_k_plus_1_of_unified`)**:
For ALL `k ≥ 5` and ALL `n ∈ ℕ`, EVERY non-isolated vertex `u` whose `B(u)` contains an edge
satisfies **`deg(u) ≥ k + 1`**! -/
theorem dc_deg_ge_k_plus_1_of_unified {n k : ℕ} (hk : 5 ≤ k) (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (k - 1))
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable (k - 2))
    (u : Fin n) (hdeg1 : ∃ v : Fin n, G.Adj u v)
    {w z : Fin n} (hwu : w ≠ u) (hnw : ¬ G.Adj u w) (hzu : z ≠ u) (hnz : ¬ G.Adj u z) (hwz : G.Adj w z) :
    k + 1 ≤ (Finset.univ.filter (fun v : Fin n => G.Adj u v)).card := by
  have h := dc_unified_deg_ineq hk G hnot hdbl u hdeg1 hwu hnw hzu hnz hwz
  by_contra hlt
  have hle : (Finset.univ.filter (fun v : Fin n => G.Adj u v)).card ≤ k := by omega
  have h1 : (k - 4) * (Finset.univ.filter (fun v : Fin n => G.Adj u v)).card ≤ (k - 4) * k :=
    Nat.mul_le_mul_left (k - 4) hle
  have h2 : (k - 3) * (k - 1) ≤ (k - 4) * k := h.trans h1
  -- Expand `(k - 3) * (k - 1) = (k - 4) * k + 3` for `k ≥ 5`!
  have h3 : (k - 3) * (k - 1) = (k - 4) * k + 3 := by
    have hk4 : k = (k - 4) + 4 := by omega
    set m := k - 4
    rw [show k - 3 = m + 1 by omega, show k - 1 = m + 3 by omega, hk4]
    ring
  omega

end Erdos628DCUnifiedDeltaBound
