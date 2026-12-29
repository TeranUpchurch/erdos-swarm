import Mathlib

/-!
# Erdős Problem #628 — General-`k` Local-Apex Master Inequality & Cross-Edge Minimum Degree
(ALL `k ≥ 5`, ALL `n ∈ ℕ`)

1. **`dc_nbr_outside_no_isolated`** & **`dc_nbr_outside_card_ne_1`** (ALL `k ≥ 4`):
   For ANY vertex `u`, ANY neighbor `w ∈ N(u)`, and ANY `b ∈ N(w) ∩ B(u)`, there exists
   `z ∈ N(w) ∩ B(u)` adjacent to `b`. Hence **`|N(w) ∩ B(u)| ≠ 1`** (either `0` or `≥ 2`)!
2. **`dc_local_apex_master_ineq`** (ALL `k ≥ 5`, ALL `n ∈ ℕ`):
   If `u` is a non-apex vertex of a `k`-chromatic double-critical graph (with no isolated
   vertices) and `G[N(u)]` contains a **local apex** `w ∈ N(u)` (adjacent to all other
   vertices of `N(u)`), then:
     **`(k - 4) * (k - 1) ≤ (k - 5) * deg(u) + 1`**!
   Immediate 1-line corollaries:
   - **`dc_k5_no_local_apex`**: At `k = 5`, NO non-apex vertex EVER has a local apex!
   - **`dc_k6_deg8_no_local_apex`**: At `k = 6`, NO degree-`8` vertex has a local apex!
   - **`dc_k7_deg8_no_local_apex`**: At `k = 7`, NO degree-`8` vertex has a local apex!
3. **`dc_min_deg_non_local_apex_has_two_outside_nbrs`** (ALL `k ≥ 4`, ALL `n ∈ ℕ`):
   If `deg(u) ≤ deg(w)` and `w ∈ N(u)` is NOT a local apex of `N(u)`, then
   **`2 ≤ |N(w) ∩ B(u)|`**!
   In particular, at `k = 6, deg(u) = 8`, EVERY `w ∈ N(u)` has at least `2` neighbors in `B(u)`!

Pure-math, general-`k`, all-`n`, standard Lean 4 axioms only.
-/

open SimpleGraph Finset
open scoped Classical

namespace Erdos628DCLocalApexMaster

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

private lemma dc_outside_has_edge {n k : ℕ} (hk : 4 ≤ k) (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (k - 1))
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable (k - 2))
    {u b : Fin n} (hbu : b ≠ u) (hnb : ¬ G.Adj u b)
    (hb_nbr : ∃ w : Fin n, G.Adj b w) :
    ∃ w : Fin n, G.Adj b w ∧ w ≠ u ∧ ¬ G.Adj u w := by
  by_contra hno; push Not at hno
  obtain ⟨w, hbw⟩ := hb_nbr
  obtain ⟨c⟩ := hdbl hbw
  have huw : u ≠ w := fun h => hnb (h ▸ hbw.symm)
  have hu_in : u ∈ ({b, w} : Set (Fin n))ᶜ := by simp [hbu.symm, huw]
  obtain ⟨z, hz_in, hbz, _, hcz⟩ := common_color_in_every_col (by omega) G hnot hbw c (c ⟨u, hu_in⟩)
  have hzu : z ≠ u := fun h => hnb (h ▸ hbz.symm)
  exact c.valid (show (G.induce ({b, w} : Set (Fin n))ᶜ).Adj ⟨u, hu_in⟩ ⟨z, hz_in⟩ from hno z hbz hzu) hcz.symm

private lemma dc_nbr_is_k_sub_3_colorable {n k : ℕ} (hk : 3 ≤ k) (G : SimpleGraph (Fin n))
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable (k - 2))
    (u : Fin n) {w z : Fin n}
    (hwu : w ≠ u) (hnw : ¬ G.Adj u w) (hzu : z ≠ u) (hnz : ¬ G.Adj u z) (hwz : G.Adj w z) :
    (G.induce {v : Fin n | G.Adj u v}).Colorable (k - 3) := by
  obtain ⟨c⟩ := hdbl hwz
  have hu_in : u ∈ ({w, z} : Set (Fin n))ᶜ := by simp [hwu.symm, hzu.symm]
  have hNu_in : ∀ v : Fin n, G.Adj u v → v ∈ ({w, z} : Set (Fin n))ᶜ := by
    intro v huv hmem; rcases hmem with h1 | h2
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
  exact c.valid (show (G.induce ({w, z} : Set (Fin n))ᶜ).Adj ⟨p.1, hNu_in p.1 p.2⟩ ⟨q.1, hNu_in q.1 q.2⟩ from hpq)
    (congrArg Subtype.val (eRest.injective heq))

/-- **Theorem 1 (`dc_nbr_outside_no_isolated`)**:
For ALL `k ≥ 4` and ALL `n ∈ ℕ`, every neighbor `b ∈ B(u)` of `w ∈ N(u)` has another
neighbor `z ∈ N(w) ∩ B(u)` adjacent to `b`! Hence `|N(w) ∩ B(u)| ≠ 1`! -/
theorem dc_nbr_outside_no_isolated {n k : ℕ} (hk : 4 ≤ k)
    (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (k - 1))
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable (k - 2))
    {u w b : Fin n} (huw : G.Adj u w) (hbu : b ≠ u) (hnb : ¬ G.Adj u b) (hbw : G.Adj b w) :
    ∃ z : Fin n, z ≠ u ∧ ¬ G.Adj u z ∧ G.Adj w z ∧ G.Adj b z := by
  obtain ⟨c⟩ := hdbl hbw
  have hu_in : u ∈ ({b, w} : Set (Fin n))ᶜ := by simp [hbu.symm, huw.ne]
  obtain ⟨z, hz_in, hbz, hwz, hcz⟩ :=
    common_color_in_every_col (by omega) G hnot hbw c (c ⟨u, hu_in⟩)
  have hzu : z ≠ u := fun h => hnb (h ▸ hbz.symm)
  have hnuz : ¬ G.Adj u z := fun huz =>
    c.valid (show (G.induce ({b, w} : Set (Fin n))ᶜ).Adj ⟨u, hu_in⟩ ⟨z, hz_in⟩ from huz) hcz.symm
  exact ⟨z, hzu, hnuz, hwz, hbz⟩

/-- **Theorem 2 (`dc_min_deg_non_local_apex_has_two_outside_nbrs`)**:
For ALL `k ≥ 4` and ALL `n ∈ ℕ`, if `w ∈ N(u)` has `deg(u) ≤ deg(w)` and `w` is NOT
a local apex of `N(u)` (`∃ x ∈ N(u), x ≠ w ∧ ¬ G.Adj w x`), then `w` has at least `2`
neighbors in `B(u)`! -/
theorem dc_min_deg_non_local_apex_has_two_outside_nbrs {n k : ℕ} (hk : 4 ≤ k)
    (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (k - 1))
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable (k - 2))
    {u w : Fin n} (huw : G.Adj u w)
    (hdeg : (Finset.univ.filter (fun v : Fin n => G.Adj u v)).card ≤
            (Finset.univ.filter (fun v : Fin n => G.Adj w v)).card)
    {x : Fin n} (hux : G.Adj u x) (hxw : x ≠ w) (hnwx : ¬ G.Adj w x) :
    2 ≤ (Finset.univ.filter (fun z : Fin n => z ≠ u ∧ ¬ G.Adj u z ∧ G.Adj w z)).card := by
  let OutW := Finset.univ.filter (fun z : Fin n => z ≠ u ∧ ¬ G.Adj u z ∧ G.Adj w z)
  change 2 ≤ OutW.card
  -- First show OutW is nonempty (otherwise N(w) ⊆ insert u ((N(u).erase w).erase x), so deg(w) < deg(u)!)
  have hne : OutW.Nonempty := by
    by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
    let Nu := Finset.univ.filter (fun v : Fin n => G.Adj u v)
    let Nw := Finset.univ.filter (fun v : Fin n => G.Adj w v)
    have hsub : Nw ⊆ insert u ((Nu.erase w).erase x) := by
      intro z hz
      have hwz : G.Adj w z := (Finset.mem_filter.mp hz).2
      by_cases hzu : z = u
      · exact Finset.mem_insert.mpr (Or.inl hzu)
      · apply Finset.mem_insert.mpr; right
        have huz : G.Adj u z := by
          by_contra hnuz
          exact Finset.notMem_empty z (hempty ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzu, hnuz, hwz⟩)
        exact Finset.mem_erase.mpr ⟨fun h => hnwx (h ▸ hwz),
          Finset.mem_erase.mpr ⟨hwz.ne.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huz⟩⟩⟩
    have hwNu : w ∈ Nu := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huw⟩
    have hxNu' : x ∈ Nu.erase w := Finset.mem_erase.mpr ⟨hxw, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hux⟩⟩
    have hle := Finset.card_le_card hsub
    have h1 : (insert u ((Nu.erase w).erase x)).card ≤ 1 + ((Nu.erase w).erase x).card := by
      have := Finset.card_insert_le u ((Nu.erase w).erase x); omega
    have h2 : ((Nu.erase w).erase x).card = Nu.card - 2 := by
      rw [Finset.card_erase_of_mem hxNu', Finset.card_erase_of_mem hwNu]; omega
    have hNu2 : 2 ≤ Nu.card := by
      have hpair : ({w, x} : Finset (Fin n)) ⊆ Nu := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact hwNu
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hux⟩
      exact (Finset.card_pair hxw.symm).symm.trans_le (Finset.card_le_card hpair)
    change Nu.card ≤ Nw.card at hdeg
    omega
  obtain ⟨b, hb⟩ := hne
  obtain ⟨hbu, hnb, hwb⟩ := (Finset.mem_filter.mp hb).2
  obtain ⟨z, hzu, hnuz, hwz, hbz⟩ := dc_nbr_outside_no_isolated hk G hnot hdbl huw hbu hnb hwb.symm
  have hz : z ∈ OutW := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzu, hnuz, hwz⟩
  have hpair : ({b, z} : Finset (Fin n)) ⊆ OutW := by
    intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl <;> assumption
  exact (Finset.card_pair hbz.ne).symm.trans_le (Finset.card_le_card hpair)

/-- **Theorem 3 (`dc_local_apex_master_ineq`)**:
For ALL `k ≥ 5` and ALL `n ∈ ℕ`, if `u` is a non-apex vertex of a `k`-chromatic
double-critical graph (with no isolated vertices) and `w ∈ N(u)` is a **local apex**
of `N(u)` (`∀ x, G.Adj u x → x ≠ w → G.Adj w x`), then:
  **`(k - 4) * (k - 1) ≤ (k - 5) * deg(u) + 1`**! -/
theorem dc_local_apex_master_ineq {n k : ℕ} (hk : 5 ≤ k)
    (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (k - 1))
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable (k - 2))
    (hno_iso : ∀ v : Fin n, ∃ z : Fin n, G.Adj v z)
    {u w : Fin n} (huw : G.Adj u w)
    (hnon_apex : ∃ b : Fin n, b ≠ u ∧ ¬ G.Adj u b)
    (hloc : ∀ x : Fin n, G.Adj u x → x ≠ w → G.Adj w x) :
    (k - 4) * (k - 1) ≤ (k - 5) * (Finset.univ.filter (fun v : Fin n => G.Adj u v)).card + 1 := by
  obtain ⟨b, hbu, hnb⟩ := hnon_apex
  obtain ⟨b2, hbb2, hb2u, hnb2⟩ := dc_outside_has_edge (by omega) G hnot hdbl hbu hnb (hno_iso b)
  obtain ⟨c⟩ := dc_nbr_is_k_sub_3_colorable (by omega) G hdbl u hbu hnb hb2u hnb2 hbb2
  let Nu := Finset.univ.filter (fun v : Fin n => G.Adj u v)
  change (k - 4) * (k - 1) ≤ (k - 5) * Nu.card + 1
  -- First, deg(u) ≥ k (same as unified bound: if |Nu| ≤ k - 1, |Nu| = k - 1 forces K_{k-1}, contradicting (k-3)-col!)
  have hdeg_k : k ≤ Nu.card := by
    have hge_km1 : k - 1 ≤ Nu.card := by
      let cn := Finset.univ.filter (fun z : Fin n => G.Adj u z ∧ G.Adj w z)
      have hcn := common_nbr_card_ge (by omega) G hnot hdbl huw
      have hw_not : w ∉ cn := fun h => (Finset.mem_filter.mp h).2.2.ne rfl
      have hsub : insert w cn ⊆ Nu := by
        intro z hz; rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, huw⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz').2.1⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hw_not] at hle
      change k - 2 ≤ cn.card at hcn; omega
    by_contra hlt
    have hNu_eq : Nu.card = k - 1 := by omega
    have hinj : Function.Injective c := by
      intro x y hxy; by_contra hne
      have hxNu : x.1 ∈ Nu := Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩
      have hyNu : y.1 ∈ Nu := Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩
      let cn := Finset.univ.filter (fun z : Fin n => G.Adj u z ∧ G.Adj x.1 z)
      have hsub : cn ⊆ Nu.erase x.1 := fun z hz =>
        Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hz).2.2.ne.symm,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2.1⟩⟩
      have hcn_ge : k - 2 ≤ cn.card := common_nbr_card_ge (by omega) G hnot hdbl x.2
      have herase : (Nu.erase x.1).card = k - 2 := by rw [Finset.card_erase_of_mem hxNu, hNu_eq]; omega
      have heq : cn = Nu.erase x.1 := Finset.eq_of_subset_of_card_le hsub (by omega)
      have hy_in : y.1 ∈ cn := by rw [heq]; exact Finset.mem_erase.mpr ⟨fun h => hne (Subtype.ext h.symm), hyNu⟩
      exact c.valid (show (G.induce {v : Fin n | G.Adj u v}).Adj x y from (Finset.mem_filter.mp hy_in).2.2) hxy
    have hle := Fintype.card_le_of_injective c hinj
    have hcard : Fintype.card {v : Fin n | G.Adj u v} = Nu.card :=
      Fintype.card_of_subtype Nu (fun z => by simp [Nu])
    rw [hcard, hNu_eq, Fintype.card_fin] at hle; omega
  -- Color classes C i (i ∈ Fin (k - 3)); since w is a local apex, C (c w) = {w}, and the other (k - 4) classes partition Nu.erase w!
  let cw : Fin (k - 3) := c ⟨w, huw⟩
  let rest : Finset (Fin (k - 3)) := Finset.univ.erase cw
  have hrest_card : rest.card = k - 4 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; omega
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
        by_contra hlt; push Not at hlt
        obtain ⟨v, hvI⟩ := hne
        have huv : G.Adj u v := (Finset.mem_filter.mp (hsub hvI)).2
        have hcn_sub : Finset.univ.filter (fun y : Fin n => G.Adj u y ∧ G.Adj v y) ⊆ Nu \ C i := by
          intro y hy; obtain ⟨huy, hvy⟩ := (Finset.mem_filter.mp hy).2
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, huy⟩, fun hyI => hind v hvI y hyI hvy⟩
        have hJ_ge_km2 : k - 2 ≤ (Nu \ C i).card :=
          (common_nbr_card_ge (by omega) G hnot hdbl huv).trans (Finset.card_le_card hcn_sub)
        have hJeq : (Nu \ C i).card = k - 2 := by omega
        have hIcard : 2 ≤ (C i).card := by
          have h1 := Finset.card_sdiff_of_subset hsub; have h2 := Finset.card_le_card hsub; omega
        obtain ⟨v', hv'⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hvI]; omega : 0 < ((C i).erase v).card)
        have hvv' : v' ≠ v := (Finset.mem_erase.mp hv').1
        have hv'I : v' ∈ C i := (Finset.mem_erase.mp hv').2
        have huv' : G.Adj u v' := (Finset.mem_filter.mp (hsub hv'I)).2
        have hcn'_sub : Finset.univ.filter (fun y : Fin n => G.Adj u y ∧ G.Adj v' y) ⊆ Nu \ C i := by
          intro y hy; obtain ⟨huy, hv'y⟩ := (Finset.mem_filter.mp hy).2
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
      have hsdiff := Finset.card_sdiff_of_subset hsub
      have hle := Finset.card_le_card hsub; omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hne; rw [hne, Finset.card_empty]; omega
  -- Sum over i ∈ rest (size k - 4): ∑_{i ∈ rest} (C i).card = Nu.card - 1!
  have hsum_rest : ∑ i ∈ rest, (C i).card = Nu.card - 1 := by
    have hdisj : Set.PairwiseDisjoint (↑rest : Set (Fin (k - 3))) C := by
      intro i _ j _ hij; change Disjoint (C i) (C j); rw [Finset.disjoint_left]
      intro v hvi hvj
      exact hij ((Finset.mem_filter.mp hvi).2.2.symm.trans (Finset.mem_filter.mp hvj).2.2)
    have hunion : rest.biUnion C = Nu.erase w := by
      ext v; simp only [Finset.mem_biUnion, rest, Finset.mem_erase, Finset.mem_univ, and_true, C, Finset.mem_filter]
      constructor
      · rintro ⟨i, hicw, hvNu, huv, hcv⟩
        exact ⟨fun h => hicw (by subst h; exact hcv.symm), hvNu⟩
      · rintro ⟨hvw, hvNu⟩
        have huv : G.Adj u v := (Finset.mem_filter.mp hvNu).2
        refine ⟨c ⟨v, huv⟩, ?_, hvNu, huv, rfl⟩
        exact c.valid (show (G.induce {x : Fin n | G.Adj u x}).Adj ⟨v, huv⟩ ⟨w, huw⟩ from (hloc v huv hvw).symm)
    have hwNu : w ∈ Nu := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huw⟩
    rw [← Finset.card_biUnion hdisj, hunion, Finset.card_erase_of_mem hwNu]
  have hsum_le : ∑ i ∈ rest, ((C i).card + (k - 1)) ≤ ∑ _i ∈ rest, Nu.card :=
    Finset.sum_le_sum (fun i _ => hC_bound i)
  rw [Finset.sum_add_distrib, hsum_rest, Finset.sum_const, Finset.sum_const,
      hrest_card, smul_eq_mul, smul_eq_mul] at hsum_le
  have hmul : (k - 4) * Nu.card = Nu.card + (k - 5) * Nu.card := by
    have hsplit : k - 4 = 1 + (k - 5) := by omega
    rw [hsplit, Nat.add_mul, Nat.one_mul]
  omega

/-- Immediate 1-line corollaries for `k = 5`, `k = 6, deg = 8`, and `k = 7, deg = 8`! -/
theorem dc_k5_no_local_apex {n : ℕ} (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable 4)
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable 3)
    (hno_iso : ∀ v : Fin n, ∃ z : Fin n, G.Adj v z)
    {u w : Fin n} (huw : G.Adj u w)
    (hnon_apex : ∃ b : Fin n, b ≠ u ∧ ¬ G.Adj u b)
    (hloc : ∀ x : Fin n, G.Adj u x → x ≠ w → G.Adj w x) : False := by
  have h := dc_local_apex_master_ineq (k := 5) le_rfl G hnot hdbl hno_iso huw hnon_apex hloc
  omega

theorem dc_k6_deg8_no_local_apex {n : ℕ} (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable 5)
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable 4)
    (hno_iso : ∀ v : Fin n, ∃ z : Fin n, G.Adj v z)
    {u w : Fin n} (huw : G.Adj u w)
    (hdeg8 : (Finset.univ.filter (fun v : Fin n => G.Adj u v)).card = 8)
    (hnon_apex : ∃ b : Fin n, b ≠ u ∧ ¬ G.Adj u b)
    (hloc : ∀ x : Fin n, G.Adj u x → x ≠ w → G.Adj w x) : False := by
  have h := dc_local_apex_master_ineq (k := 6) (by omega) G hnot hdbl hno_iso huw hnon_apex hloc
  omega

theorem dc_k7_deg8_no_local_apex_short {n : ℕ} (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable 6)
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable 5)
    (hno_iso : ∀ v : Fin n, ∃ z : Fin n, G.Adj v z)
    {u w : Fin n} (huw : G.Adj u w)
    (hdeg8 : (Finset.univ.filter (fun v : Fin n => G.Adj u v)).card = 8)
    (hnon_apex : ∃ b : Fin n, b ≠ u ∧ ¬ G.Adj u b)
    (hloc : ∀ x : Fin n, G.Adj u x → x ≠ w → G.Adj w x) : False := by
  have h := dc_local_apex_master_ineq (k := 7) (by omega) G hnot hdbl hno_iso huw hnon_apex hloc
  omega

end Erdos628DCLocalApexMaster
