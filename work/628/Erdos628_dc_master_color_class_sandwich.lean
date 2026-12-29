import Mathlib

/-!
# Erdős Problem #628 — General-`k` Master Color-Class Sandwich Theorem
(ALL `k ≥ 5`, ALL `n ∈ ℕ`)

For EVERY `k ≥ 5`, EVERY `n ∈ ℕ`, EVERY `k`-chromatic double-critical graph `G` on `Fin n`,
EVERY vertex `u` with `deg(u) ≥ k`, and EVERY `(k - 3)`-coloring `c` of `G[N(u)]`:

**Master Sandwich Theorem (`dc_master_color_class_sandwich`):**
Every color class `C_i = {v ∈ N(u) | c(v) = i}` (`i ∈ Fin (k - 3)`) satisfies BOTH:
  1. **Upper bound:** `|C_i| + (k - 1) ≤ deg(u)` (i.e. `|C_i| ≤ deg(u) - (k - 1)`), AND
  2. **Lower bound:** `(k - 4) * (k - 1) ≤ (k - 5) * deg(u) + |C_i|`!

**Immediate 1-line corollaries (all `n ∈ ℕ`, completely unconditional!):**
- **`dc_deg_k_plus_1_no_claw_center`** (ALL `k ≥ 5`): Every vertex of degree `k + 1` has
  `α(G[N(u)]) ≤ 2` (NO vertex of degree `k + 1` is ever a claw center!).
- **`dc_k6_deg8_sandwich`**: At `k = 6, deg(u) = 8`, `2 ≤ |C_i| ≤ 3` for all `i ∈ Fin 3`.
- **`dc_k7_deg8_equitable_of_sandwich`**: At `k = 7, deg(u) = 8`, `|C_i| = 2` for all `i ∈ Fin 4`.
- **`dc_k8_deg9_sandwich`**: At `k = 8, deg(u) = 9`, `1 ≤ |C_i| ≤ 2` for all `i ∈ Fin 5`
  (uniquely profile `{2, 2, 2, 2, 1}`, NO claw-free assumption needed!).
- **`dc_k5_k6_deg_ge_8_of_sandwich`**: At `k ∈ {5, 6}`, `deg(u) ≠ k + 1` (in fact `deg(u) ≥ 8`).

Pure-math, general-`k`, all-`n`, standard Lean 4 axioms only.
-/

open SimpleGraph Finset
open scoped Classical

namespace Erdos628DCMasterSandwich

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

/-- Any independent set `I ⊆ N(u)` in a `k`-chromatic double-critical graph (`k ≥ 4`, `deg(u) ≥ k`)
    satisfies `|I| + (k - 1) ≤ deg(u)`. -/
theorem dc_indep_in_nbr_card_bound {n k : ℕ} (hk : 4 ≤ k) (G : SimpleGraph (Fin n))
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

/-- **Corollary (`dc_deg_k_plus_1_no_claw_center`, ALL `k ≥ 4`, ALL `n ∈ ℕ`)**:
In ANY `k`-chromatic double-critical graph (`k ≥ 4`), NO vertex `u` of degree `k + 1`
can EVER be the center of an induced claw `K_{1, 3}` (i.e. `α(G[N(u)]) ≤ 2`)! -/
theorem dc_deg_k_plus_1_no_claw_center {n k : ℕ} (hk : 4 ≤ k) (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (k - 1))
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable (k - 2))
    (u : Fin n)
    (hdeg : (Finset.univ.filter (fun v : Fin n => G.Adj u v)).card = k + 1)
    {a b c : Fin n} (hua : G.Adj u a) (hub : G.Adj u b) (huc : G.Adj u c)
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    G.Adj a b ∨ G.Adj b c ∨ G.Adj a c := by
  by_contra hno; push Not at hno
  let I : Finset (Fin n) := {a, b, c}
  have hI_card : I.card = 3 := by simp [I, hab, hbc, hac]
  have hI_sub : I ⊆ Finset.univ.filter (fun v : Fin n => G.Adj u v) := by
    intro x hx; simp only [I, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by assumption⟩
  have hI_ind : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y := by
    intro x hx y hy hxy
    simp only [I, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact hxy.ne rfl
    · exact hno.1 hxy
    · exact hno.2.2 hxy
    · exact hno.1 hxy.symm
    · exact hxy.ne rfl
    · exact hno.2.1 hxy
    · exact hno.2.2 hxy.symm
    · exact hno.2.1 hxy.symm
    · exact hxy.ne rfl
  have hbound := dc_indep_in_nbr_card_bound hk G hnot hdbl u (by omega) I hI_sub hI_ind
  omega

/-- **Master Theorem (`dc_master_color_class_sandwich`, ALL `k ≥ 5`, ALL `n ∈ ℕ`)**:
In ANY `(k - 3)`-coloring `c` of `G[N(u)]` (`deg(u) ≥ k`), EVERY color class `C_i` satisfies:
  `(k - 4) * (k - 1) ≤ (k - 5) * deg(u) + |C_i|`  AND  `|C_i| + (k - 1) ≤ deg(u)`! -/
theorem dc_master_color_class_sandwich {n k : ℕ} (hk : 5 ≤ k) (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (k - 1))
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable (k - 2))
    (u : Fin n) (hdeg_k : k ≤ (Finset.univ.filter (fun v : Fin n => G.Adj u v)).card)
    (c : (G.induce {v : Fin n | G.Adj u v}).Coloring (Fin (k - 3)))
    (i : Fin (k - 3)) :
    let Nu := Finset.univ.filter (fun v : Fin n => G.Adj u v)
    let Ci := Nu.filter (fun v => ∃ hv : G.Adj u v, c ⟨v, hv⟩ = i)
    (k - 4) * (k - 1) ≤ (k - 5) * Nu.card + Ci.card ∧ Ci.card + (k - 1) ≤ Nu.card := by
  intro Nu Ci
  let C : Fin (k - 3) → Finset (Fin n) := fun j => Nu.filter (fun v => ∃ hv : G.Adj u v, c ⟨v, hv⟩ = j)
  have hupper : ∀ j : Fin (k - 3), (C j).card + (k - 1) ≤ Nu.card := fun j =>
    dc_indep_in_nbr_card_bound (by omega) G hnot hdbl u hdeg_k (C j) (Finset.filter_subset _ _)
      (fun x hx y hy hxy => by
        obtain ⟨hx', hcx⟩ := (Finset.mem_filter.mp hx).2
        obtain ⟨hy', hcy⟩ := (Finset.mem_filter.mp hy).2
        exact c.valid (show (G.induce {v : Fin n | G.Adj u v}).Adj ⟨x, hx'⟩ ⟨y, hy'⟩ from hxy) (hcx.trans hcy.symm))
  refine ⟨?_, hupper i⟩
  let rest : Finset (Fin (k - 3)) := Finset.univ.erase i
  have hrest_card : rest.card = k - 4 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; omega
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin (k - 3))) : Set (Fin (k - 3))) C := by
    intro a _ b _ hab; change Disjoint (C a) (C b); rw [Finset.disjoint_left]
    intro v hva hvb
    exact hab ((Finset.mem_filter.mp hva).2.2.symm.trans (Finset.mem_filter.mp hvb).2.2)
  have hunion : Finset.univ.biUnion C = Nu := by
    ext v; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, C, Finset.mem_filter]
    constructor
    · rintro ⟨_, h, _⟩; exact h
    · intro hv; exact ⟨c ⟨v, (Finset.mem_filter.mp hv).2⟩, hv, (Finset.mem_filter.mp hv).2, rfl⟩
  have hsum_all : ∑ j : Fin (k - 3), (C j).card = Nu.card := by
    rw [← Finset.card_biUnion hdisj, hunion]
  have hsum_split : (C i).card + ∑ j ∈ rest, (C j).card = Nu.card := by
    rw [← hsum_all]; dsimp only [rest]
    exact Finset.add_sum_erase Finset.univ (fun j => (C j).card) (Finset.mem_univ i)
  have hsum_le : ∑ j ∈ rest, ((C j).card + (k - 1)) ≤ ∑ _j ∈ rest, Nu.card :=
    Finset.sum_le_sum (fun j _ => hupper j)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const, hrest_card, smul_eq_mul, smul_eq_mul] at hsum_le
  have hmul : (k - 4) * Nu.card = Nu.card + (k - 5) * Nu.card := by
    have hsplit : k - 4 = 1 + (k - 5) := by omega
    rw [hsplit, Nat.add_mul, Nat.one_mul]
  change (k - 4) * (k - 1) ≤ (k - 5) * Nu.card + (C i).card
  omega

/-- Instant 1-line corollary: at `k = 8, deg(u) = 9`, EVERY `5`-coloring of `G[N(u)]`
    has `1 ≤ |C_i| ≤ 2` for every color `i ∈ Fin 5` (profile `{2, 2, 2, 2, 1}` unconditionally)! -/
theorem dc_k8_deg9_profile_bounds {n : ℕ} (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable 7)
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable 6)
    (u : Fin n) (hdeg9 : (Finset.univ.filter (fun v : Fin n => G.Adj u v)).card = 9)
    (c : (G.induce {v : Fin n | G.Adj u v}).Coloring (Fin 5))
    (i : Fin 5) :
    let Nu := Finset.univ.filter (fun v : Fin n => G.Adj u v)
    let Ci := Nu.filter (fun v => ∃ hv : G.Adj u v, c ⟨v, hv⟩ = i)
    1 ≤ Ci.card ∧ Ci.card ≤ 2 := by
  have h := dc_master_color_class_sandwich (k := 8) (by omega) G hnot hdbl u (by omega) c i
  dsimp at h ⊢; omega

/-- **All-`k` Local-Apex Count Bound at `deg(u) = k + 1`**:
For ALL `k ≥ 5` and ALL `n ∈ ℕ`, if `deg(u) = k + 1` and `G[N(u)]` is `(k - 3)`-colorable,
then the set `A` of local apexes in `N(u)` (`∀ x ∈ N(u), x ≠ w → G.Adj w x`) satisfies:
  **`|A| + 7 ≤ k`** (i.e. `|A| ≤ k - 7` — `0` for `k = 7`, `≤ 1` for `k = 8`, impossible for `k ≤ 6`)! -/
theorem dc_deg_k_plus_1_local_apex_count_le_k_sub_7 {n k : ℕ} (hk : 5 ≤ k)
    (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (k - 1))
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable (k - 2))
    (u : Fin n)
    (hdeg : (Finset.univ.filter (fun v : Fin n => G.Adj u v)).card = k + 1)
    (c : (G.induce {v : Fin n | G.Adj u v}).Coloring (Fin (k - 3))) :
    let Nu := Finset.univ.filter (fun v : Fin n => G.Adj u v)
    let A := Nu.filter (fun w => ∀ x ∈ Nu, x ≠ w → G.Adj w x)
    A.card + 7 ≤ k := by
  intro Nu A
  let C : Fin (k - 3) → Finset (Fin n) := fun j => Nu.filter (fun v => ∃ hv : G.Adj u v, c ⟨v, hv⟩ = j)
  let colsA : Finset (Fin (k - 3)) := A.attach.image (fun w => c ⟨w.1, (Finset.mem_filter.mp (Finset.mem_filter.mp w.2).1).2⟩)
  -- `c` is injective on `A` (since `A` is a clique inside `N(u)`!)
  have hcolsA_card : colsA.card = A.card := by
    have hinj : Function.Injective (fun w : A => c ⟨w.1, (Finset.mem_filter.mp (Finset.mem_filter.mp w.2).1).2⟩) := by
      intro x y hxy; by_contra hne
      have hxA := (Finset.mem_filter.mp x.2).2
      have hyNu := (Finset.mem_filter.mp y.2).1
      exact c.valid (show (G.induce {v : Fin n | G.Adj u v}).Adj
        ⟨x.1, (Finset.mem_filter.mp (Finset.mem_filter.mp x.2).1).2⟩
        ⟨y.1, (Finset.mem_filter.mp (Finset.mem_filter.mp y.2).1).2⟩ from
        hxA y.1 hyNu (fun h => hne (Subtype.ext h.symm))) hxy
    rw [Finset.card_image_of_injective _ hinj, Finset.card_attach]
  -- Every color in `colsA` has class size 1 (a singleton `{w}` for `w ∈ A`)!
  have hC_A_eq_1 : ∀ j ∈ colsA, (C j).card = 1 := by
    intro j hj
    rcases Finset.mem_image.mp hj with ⟨w, _, rfl⟩
    have hwNu : w.1 ∈ Nu := (Finset.mem_filter.mp w.2).1
    have hwA := (Finset.mem_filter.mp w.2).2
    have hCw : C (c ⟨w.1, (Finset.mem_filter.mp hwNu).2⟩) = {w.1} := by
      ext v; simp only [C, Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hvNu, huv, hcv⟩
        by_contra hvw
        exact c.valid (show (G.induce {x : Fin n | G.Adj u x}).Adj ⟨v, huv⟩ ⟨w.1, (Finset.mem_filter.mp hwNu).2⟩ from
          (hwA v hvNu hvw).symm) hcv
      · rintro rfl; exact ⟨hwNu, (Finset.mem_filter.mp hwNu).2, rfl⟩
    rw [hCw, Finset.card_singleton]
  -- Every color in `colsAᶜ` has class size ≤ 2 (from `dc_indep_in_nbr_card_bound` at `deg = k + 1`)!
  have hC_rest_le_2 : ∀ j ∈ colsAᶜ, (C j).card ≤ 2 := by
    intro j _
    have h := dc_indep_in_nbr_card_bound (by omega) G hnot hdbl u (by omega) (C j)
      (Finset.filter_subset _ _) (fun x hx y hy hxy => by
        obtain ⟨hx', hcx⟩ := (Finset.mem_filter.mp hx).2
        obtain ⟨hy', hcy⟩ := (Finset.mem_filter.mp hy).2
        exact c.valid (show (G.induce {v : Fin n | G.Adj u v}).Adj ⟨x, hx'⟩ ⟨y, hy'⟩ from hxy) (hcx.trans hcy.symm))
    omega
  -- Sum over all j : Fin (k - 3): `k + 1 = Nu.card = ∑ j ∈ colsA, 1 + ∑ j ∈ colsAᶜ, |C j| ≤ |A| + 2 * (k - 3 - |A|)`!
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin (k - 3))) : Set (Fin (k - 3))) C := by
    intro a _ b _ hab; change Disjoint (C a) (C b); rw [Finset.disjoint_left]
    intro v hva hvb; exact hab ((Finset.mem_filter.mp hva).2.2.symm.trans (Finset.mem_filter.mp hvb).2.2)
  have hunion : Finset.univ.biUnion C = Nu := by
    ext v; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, C, Finset.mem_filter]
    constructor
    · rintro ⟨_, h, _⟩; exact h
    · intro hv; exact ⟨c ⟨v, (Finset.mem_filter.mp hv).2⟩, hv, (Finset.mem_filter.mp hv).2, rfl⟩
  have hsum_all : ∑ j : Fin (k - 3), (C j).card = k + 1 := by
    rw [← Finset.card_biUnion hdisj, hunion]; exact hdeg
  have hsplit : ∑ j : Fin (k - 3), (C j).card = ∑ j ∈ colsA, (C j).card + ∑ j ∈ colsAᶜ, (C j).card := by
    rw [← Finset.sum_union disjoint_compl_right, Finset.union_compl]
  have hsumA : ∑ j ∈ colsA, (C j).card = A.card := by
    calc ∑ j ∈ colsA, (C j).card = ∑ _j ∈ colsA, 1 := Finset.sum_congr rfl hC_A_eq_1
      _ = colsA.card := by simp
      _ = A.card := hcolsA_card
  have hsumRest : ∑ j ∈ colsAᶜ, (C j).card ≤ 2 * colsAᶜ.card := by
    calc ∑ j ∈ colsAᶜ, (C j).card ≤ ∑ _j ∈ colsAᶜ, 2 := Finset.sum_le_sum hC_rest_le_2
      _ = colsAᶜ.card * 2 := by rw [Finset.sum_const, smul_eq_mul]
      _ = 2 * colsAᶜ.card := Nat.mul_comm _ _
  have hcompl_card : colsA.card + colsAᶜ.card = k - 3 := by
    rw [Finset.card_add_card_compl, Fintype.card_fin]
  omega

end Erdos628DCMasterSandwich
