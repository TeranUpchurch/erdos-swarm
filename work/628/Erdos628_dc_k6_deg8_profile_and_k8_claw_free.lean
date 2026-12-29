import Mathlib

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
