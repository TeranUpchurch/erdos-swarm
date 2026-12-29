import Mathlib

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
