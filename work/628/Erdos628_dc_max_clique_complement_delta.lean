import Mathlib

/-!
# Erdős Problem #628 — General-`k` Maximum-Clique Complement Minimum-Degree Theorem

For ANY `k ≥ 5` and ANY `n ∈ ℕ`, let `G` be a `K_{k-1}`-free `k`-chromatic
double-critical graph on `Fin n` with no isolated vertices, and let `Q` be ANY
`K_{k-2}` clique in `G`.

1. `dc_max_clique_complement_delta_ge_4`: Every vertex `x ∉ Q` has at least `4`
   neighbors in `G - Q`, and hence `|V \ Q| ≥ 5` (`n ≥ k + 3`).
2. `dc_k6_max_clique_complement_delta_ge_5`: At `k = 6` (`K_5`-free, `Q` a `K_4`),
   every vertex `x ∉ Q` has at least `5` neighbors in `G - Q`, and since `G - Q`
   is `K_5`-free, `|V \ Q| ≥ 7` (`n ≥ 11`) unconditionally!

Self-contained, pure-math, general-`k`, all-`n`, standard Lean 4 axioms only.
-/

open SimpleGraph Finset
open scoped Classical

namespace Erdos628DCMaxCliqueComplementDelta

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
      intro i _ j _ hij
      change Disjoint (C i) (C j)
      rw [Finset.disjoint_left]
      intro v hvi hvj
      obtain ⟨h1, hc1⟩ := (Finset.mem_filter.mp hvi).2
      obtain ⟨h2, hc2⟩ := (Finset.mem_filter.mp hvj).2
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

/-- Every vertex `x ∉ Q` in a `K_{k-1}`-free graph with `Q` a `K_{k-2}` clique
    misses at least one vertex of `Q` (so `|N(x) ∩ Q| ≤ k - 3`). -/
private lemma outside_misses_clique_vertex {n k : ℕ} (hk : 3 ≤ k) (G : SimpleGraph (Fin n))
    (hcf : G.CliqueFree (k - 1))
    (Q : Finset (Fin n)) (hQ : G.IsNClique (k - 2) Q)
    {x : Fin n} (hxQ : x ∉ Q) :
    ∃ q ∈ Q, ¬ G.Adj x q := by
  by_contra hall
  push Not at hall
  let K : Finset (Fin n) := insert x Q
  have hK_card : K.card = k - 1 := by
    rw [Finset.card_insert_of_notMem hxQ, hQ.card_eq]; omega
  have hK_clique : G.IsClique (K : Set (Fin n)) := by
    intro p hp q hq hpq
    simp only [K, Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hp hq
    rcases hp with rfl | hpQ <;> rcases hq with rfl | hqQ
    · exact absurd rfl hpq
    · exact hall q hqQ
    · exact (hall p hpQ).symm
    · exact hQ.isClique hpQ hqQ hpq
  exact hcf K ⟨hK_clique, hK_card⟩

/-- **Theorem 1 (`dc_max_clique_complement_delta_ge_4`)**:
For ALL `k ≥ 5` and ALL `n ∈ ℕ`, if `G` is a `K_{k-1}`-free `k`-chromatic
double-critical graph with no isolated vertices, and `Q` is any `K_{k-2}` clique,
then every vertex `x ∉ Q` has at least `4` neighbors in `G - Q` (`δ(G - Q) ≥ 4`). -/
theorem dc_max_clique_complement_delta_ge_4 {n k : ℕ} (hk : 5 ≤ k)
    (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (k - 1))
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable (k - 2))
    (hcf : G.CliqueFree (k - 1))
    (hno_iso : ∀ v : Fin n, ∃ w : Fin n, G.Adj v w)
    (Q : Finset (Fin n)) (hQ : G.IsNClique (k - 2) Q)
    {x : Fin n} (hxQ : x ∉ Q) :
    4 ≤ (Finset.univ.filter (fun y : Fin n => y ∉ Q ∧ G.Adj x y)).card := by
  -- 1. x misses some q ∈ Q, so q ∈ B(x) and q is non-isolated ⇒ B(x) contains an edge!
  obtain ⟨q, hqQ, hnxq⟩ := outside_misses_clique_vertex (by omega) G hcf Q hQ hxQ
  have hqx : q ≠ x := fun h => hxQ (h ▸ hqQ)
  obtain ⟨w, hqw, hwx, hnxw⟩ := dc_outside_has_edge (by omega) G hnot hdbl hqx hnxq (hno_iso q)
  -- 2. By dc_unified_deg_ineq, (k - 4) * deg(x) ≥ (k - 3) * (k - 1), hence deg(x) ≥ k + 1!
  have hineq := dc_unified_deg_ineq hk G hnot hdbl x (hno_iso x) hqx hnxq hwx hnxw hqw
  have hdegx : k + 1 ≤ (Finset.univ.filter (fun v : Fin n => G.Adj x v)).card := by
    by_contra hlt
    have hle : (Finset.univ.filter (fun v : Fin n => G.Adj x v)).card ≤ k := by omega
    have hmul : (k - 4) * (Finset.univ.filter (fun v : Fin n => G.Adj x v)).card ≤ (k - 4) * k :=
      Nat.mul_le_mul_left (k - 4) hle
    have hcomp : (k - 4) * k < (k - 3) * (k - 1) := by
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 4 := ⟨k - 4, by omega⟩
      have : (m + 4 - 3) * (m + 4 - 1) = (m + 4 - 4) * (m + 4) + 3 := by
        have h1 : m + 4 - 3 = m + 1 := by omega
        have h2 : m + 4 - 1 = m + 3 := by omega
        have h3 : m + 4 - 4 = m := by omega
        rw [h1, h2, h3]; ring
      omega
    omega
  -- 3. |N(x) ∩ Q| ≤ k - 3 since q ∈ Q \ N(x)
  let N_in : Finset (Fin n) := Finset.univ.filter (fun y : Fin n => y ∈ Q ∧ G.Adj x y)
  let N_out : Finset (Fin n) := Finset.univ.filter (fun y : Fin n => y ∉ Q ∧ G.Adj x y)
  have hNin_sub : N_in ⊆ Q.erase q := by
    intro y hy
    simp only [N_in, Finset.mem_filter, Finset.mem_univ, true_and] at hy
    exact Finset.mem_erase.mpr ⟨fun h => hnxq (h ▸ hy.2), hy.1⟩
  have hNin_le : N_in.card ≤ k - 3 := by
    calc N_in.card ≤ (Q.erase q).card := Finset.card_le_card hNin_sub
      _ = k - 3 := by rw [Finset.card_erase_of_mem hqQ, hQ.card_eq]; omega
  -- 4. |N(x)| = |N_in| + |N_out|
  have hsplit : (Finset.univ.filter (fun v : Fin n => G.Adj x v)).card = N_in.card + N_out.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext y; simp only [N_in, N_out, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    · rw [Finset.disjoint_left]
      intro y hy1 hy2
      simp only [N_in, N_out, Finset.mem_filter, Finset.mem_univ, true_and] at hy1 hy2
      exact hy2.1 hy1.1
  change 4 ≤ N_out.card
  omega

/-- **Corollary 1 (`dc_max_clique_complement_order_ge_k_plus_3`)**:
For ALL `k ≥ 5` and ALL `n ∈ ℕ`, if `G` is `K_{k-1}`-free, `k`-chromatic double-critical
with no isolated vertices and contains a `K_{k-2}` clique `Q`, then `n ≥ k + 3`. -/
theorem dc_max_clique_complement_order_ge_k_plus_3 {n k : ℕ} (hk : 5 ≤ k)
    (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (k - 1))
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable (k - 2))
    (hcf : G.CliqueFree (k - 1))
    (hno_iso : ∀ v : Fin n, ∃ w : Fin n, G.Adj v w)
    (Q : Finset (Fin n)) (hQ : G.IsNClique (k - 2) Q) :
    k + 3 ≤ n := by
  -- There exists x ∉ Q (otherwise G has ≤ k - 2 vertices and is (k - 1)-colorable)
  have hex : ∃ x : Fin n, x ∉ Q := by
    by_contra hall
    push Not at hall
    have hcard : n ≤ k - 2 := by
      calc n = (Finset.univ : Finset (Fin n)).card := by simp
        _ ≤ Q.card := Finset.card_le_card (fun v _ => hall v)
        _ = k - 2 := hQ.card_eq
    exact hnot ⟨Coloring.mk (fun v => ⟨v.val, by have := v.isLt; omega⟩)
      (fun hxy heq => G.ne_of_adj hxy (Fin.ext (by simpa using heq)))⟩
  obtain ⟨x, hxQ⟩ := hex
  have h4 := dc_max_clique_complement_delta_ge_4 hk G hnot hdbl hcf hno_iso Q hQ hxQ
  let N_out := Finset.univ.filter (fun y : Fin n => y ∉ Q ∧ G.Adj x y)
  change 4 ≤ N_out.card at h4
  have hx_not_Nout : x ∉ N_out := by simp [N_out]
  have hsub : insert x N_out ⊆ Qᶜ := by
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_compl] at hy ⊢
    rcases hy with rfl | hy'
    · exact hxQ
    · exact (Finset.mem_filter.mp hy').2.1
  have hQc : 5 ≤ Qᶜ.card := by
    calc 5 ≤ (insert x N_out).card := by rw [Finset.card_insert_of_notMem hx_not_Nout]; omega
      _ ≤ Qᶜ.card := Finset.card_le_card hsub
  have hsum : Q.card + Qᶜ.card = n := by rw [Finset.card_add_card_compl, Fintype.card_fin]
  have hQcard : Q.card = k - 2 := hQ.card_eq
  omega

/-- **Theorem 2 (`dc_k6_max_clique_complement_delta_ge_5_and_n_ge_11`)**:
At `k = 6` (`K_5`-free `6`-chromatic double-critical, all `n ∈ ℕ`), for ANY `K_4`
clique `Q`: every `x ∉ Q` has `≥ 5` neighbors in `G - Q`, and hence `|V \ Q| ≥ 7`
(since `|V \ Q| = 6` with `δ ≥ 5` forces `G - Q = K_6`, contradicting `K_5`-free!),
giving **`n ≥ 11`**! -/
theorem dc_k6_max_clique_complement_delta_ge_5_and_n_ge_11 {n : ℕ}
    (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable 5)
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable 4)
    (hcf : G.CliqueFree 5)
    (hno_iso : ∀ v : Fin n, ∃ w : Fin n, G.Adj v w)
    (Q : Finset (Fin n)) (hQ : G.IsNClique 4 Q) :
    (∀ x : Fin n, x ∉ Q → 5 ≤ (Finset.univ.filter (fun y : Fin n => y ∉ Q ∧ G.Adj x y)).card) ∧
    11 ≤ n := by
  have hdelta5 : ∀ x : Fin n, x ∉ Q →
      5 ≤ (Finset.univ.filter (fun y : Fin n => y ∉ Q ∧ G.Adj x y)).card := by
    intro x hxQ
    obtain ⟨q, hqQ, hnxq⟩ := outside_misses_clique_vertex (by omega : 3 ≤ 6) G hcf Q hQ hxQ
    have hqx : q ≠ x := fun h => hxQ (h ▸ hqQ)
    obtain ⟨w, hqw, hwx, hnxw⟩ := dc_outside_has_edge (by omega : 4 ≤ 6) G hnot hdbl hqx hnxq (hno_iso q)
    have hineq := dc_unified_deg_ineq (by omega : 5 ≤ 6) G hnot hdbl x (hno_iso x) hqx hnxq hwx hnxw hqw
    have hdeg8 : 8 ≤ (Finset.univ.filter (fun v : Fin n => G.Adj x v)).card := by omega
    let N_in := Finset.univ.filter (fun y : Fin n => y ∈ Q ∧ G.Adj x y)
    let N_out := Finset.univ.filter (fun y : Fin n => y ∉ Q ∧ G.Adj x y)
    have hNin_sub : N_in ⊆ Q.erase q := by
      intro y hy
      simp only [N_in, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      exact Finset.mem_erase.mpr ⟨fun h => hnxq (h ▸ hy.2), hy.1⟩
    have hNin_le : N_in.card ≤ 3 := by
      calc N_in.card ≤ (Q.erase q).card := Finset.card_le_card hNin_sub
        _ = 3 := by rw [Finset.card_erase_of_mem hqQ, hQ.card_eq]
    have hsplit : (Finset.univ.filter (fun v : Fin n => G.Adj x v)).card = N_in.card + N_out.card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext y; simp only [N_in, N_out, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        tauto
      · rw [Finset.disjoint_left]
        intro y hy1 hy2
        simp only [N_in, N_out, Finset.mem_filter, Finset.mem_univ, true_and] at hy1 hy2
        exact hy2.1 hy1.1
    change 5 ≤ N_out.card
    omega
  refine ⟨hdelta5, ?_⟩
  have hex : ∃ x : Fin n, x ∉ Q := by
    by_contra hall; push Not at hall
    have hcard : n ≤ 4 := by
      calc n = (Finset.univ : Finset (Fin n)).card := by simp
        _ ≤ Q.card := Finset.card_le_card (fun v _ => hall v)
        _ = 4 := hQ.card_eq
    exact hnot ⟨Coloring.mk (fun v => ⟨v.val, by have := v.isLt; omega⟩)
      (fun hxy heq => G.ne_of_adj hxy (Fin.ext (by simpa using heq)))⟩
  obtain ⟨x₀, hx₀⟩ := hex
  have h5 := hdelta5 x₀ hx₀
  have hQc_ge6 : 6 ≤ Qᶜ.card := by
    let N_out := Finset.univ.filter (fun y : Fin n => y ∉ Q ∧ G.Adj x₀ y)
    change 5 ≤ N_out.card at h5
    have hx_not : x₀ ∉ N_out := by simp [N_out]
    have hsub : insert x₀ N_out ⊆ Qᶜ := by
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_compl] at hy ⊢
      rcases hy with rfl | hy'
      · exact hx₀
      · exact (Finset.mem_filter.mp hy').2.1
    calc 6 ≤ (insert x₀ N_out).card := by rw [Finset.card_insert_of_notMem hx_not]; omega
      _ ≤ Qᶜ.card := Finset.card_le_card hsub
  have hQc_ne6 : Qᶜ.card ≠ 6 := by
    intro h6
    -- If |Qᶜ| = 6 and every x ∈ Qᶜ has ≥ 5 neighbors in Qᶜ, then Qᶜ is a K_6, contradicting K_5-free!
    have hclique : ∀ a ∈ Qᶜ, ∀ b ∈ Qᶜ, a ≠ b → G.Adj a b := by
      intro a ha b hb hab
      have haQ : a ∉ Q := Finset.mem_compl.mp ha
      let Na := Finset.univ.filter (fun y : Fin n => y ∉ Q ∧ G.Adj a y)
      have hNa_sub : Na ⊆ Qᶜ.erase a := by
        intro y hy
        simp only [Na, Finset.mem_filter, Finset.mem_univ, true_and] at hy
        exact Finset.mem_erase.mpr ⟨(G.ne_of_adj hy.2).symm, Finset.mem_compl.mpr hy.1⟩
      have hNa_ge : 5 ≤ Na.card := hdelta5 a haQ
      have herase : (Qᶜ.erase a).card = 5 := by rw [Finset.card_erase_of_mem ha, h6]
      have heq : Na = Qᶜ.erase a := Finset.eq_of_subset_of_card_le hNa_sub (by omega)
      have hb_in : b ∈ Na := by rw [heq]; exact Finset.mem_erase.mpr ⟨hab.symm, hb⟩
      exact (Finset.mem_filter.mp hb_in).2.2
    have hx₀c : x₀ ∈ Qᶜ := Finset.mem_compl.mpr hx₀
    have hK5 : G.IsNClique 5 (Qᶜ.erase x₀) := by
      refine ⟨fun a ha b hb hab => hclique a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb) hab, ?_⟩
      rw [Finset.card_erase_of_mem hx₀c, h6]
    exact hcf (Qᶜ.erase x₀) hK5
  have hsum : Q.card + Qᶜ.card = n := by rw [Finset.card_add_card_compl, Fintype.card_fin]
  have hQcard : Q.card = 4 := hQ.card_eq
  omega

end Erdos628DCMaxCliqueComplementDelta
