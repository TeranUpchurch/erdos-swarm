import Mathlib

/-!
# Erdős Problem #628 — General-`k` `K_4`-Free Double-Critical Minimum-Degree Theorem (`δ(G) ≥ 2k - 2`)

For ANY `k ≥ 5` and ANY `n ∈ ℕ`, let `G` be a `K_4`-free `k`-chromatic
double-critical graph on `Fin n` with no isolated vertices.

**Main Theorem (`dc_K4_free_deg_ge_2k_sub_2`):**
Every vertex `u : Fin n` has degree:
  **`deg(u) ≥ 2k - 2`**!

In particular (unconditionally for ALL `n ∈ ℕ`):
- At `k = 5`: `δ(G) ≥ 8`
- At `k = 6`: **`δ(G) ≥ 10`** (massive jump from `δ ≥ 8` for `K_4`-free!)
- At `k = 7`: **`δ(G) ≥ 12`** (immediately kills `deg = 8, 9, 10, 11` for `K_4`-free!)

**Proof (elementary, zero external theorems!):**
1. Since `G` is `K_4`-free, `H = G[N(u)]` is triangle-free.
2. By double-criticality, every `v ∈ N(u)` has `deg_H(v) = |N(u) ∩ N(v)| ≥ k - 2 ≥ 3`.
3. If `deg(u) ≤ 2k - 3`, pick any edge `x y` in `H`. Then `N_H(x)` and `N_H(y)` are
   disjoint independent sets each of size `≥ k - 2`, so `|V(H) \ (N_H(x) ∪ N_H(y))| ≤ 1`.
4. If empty, `H` is bipartite (`N_H(x) ⊔ N_H(y)`). If a single vertex `z` remains,
   then `|N_H(x)| = |N_H(y)| = k - 2`, and `z` cannot have neighbors in BOTH `N_H(x)`
   and `N_H(y)` (otherwise `a ∈ N_H(z) ∩ N_H(x)` misses all of `N_H(z) ∩ N_H(y)`,
   forcing `|N_H(z) ∩ N_H(y)| ≤ 1` and symmetrically `|N_H(z) ∩ N_H(x)| ≤ 1`,
   contradicting `deg_H(z) ≥ k - 2 ≥ 3`!). Hence `H` is STILL bipartite (`2`-colorable)!
5. By the `r`-colorable neighborhood degree bound at `r = 2`, `deg(u) ≥ 2(k - 1) = 2k - 2`,
   contradicting `deg(u) ≤ 2k - 3`!

Pure-math, general-`k`, all-`n`, standard Lean 4 axioms only.
-/

open SimpleGraph Finset
open scoped Classical

namespace Erdos628DCK4FreeDelta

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

/-- If `G[N(u)]` is `2`-colorable (bipartite) in a `k`-chromatic double-critical graph (`k ≥ 4`),
    and `deg(u) ≥ k`, then `deg(u) ≥ 2 * (k - 1)`. -/
private lemma bipartite_nbr_deg_ge_2k_sub_2 {n k : ℕ} (hk : 4 ≤ k) (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (k - 1))
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable (k - 2))
    (u : Fin n)
    (hdeg_k : k ≤ (Finset.univ.filter (fun v : Fin n => G.Adj u v)).card)
    (hcol : (G.induce {v : Fin n | G.Adj u v}).Colorable 2) :
    2 * (k - 1) ≤ (Finset.univ.filter (fun v : Fin n => G.Adj u v)).card := by
  obtain ⟨c⟩ := hcol
  let Nu := Finset.univ.filter (fun v : Fin n => G.Adj u v)
  change k ≤ Nu.card at hdeg_k
  change 2 * (k - 1) ≤ Nu.card
  let C : Fin 2 → Finset (Fin n) := fun i =>
    Nu.filter (fun v => ∃ hv : G.Adj u v, c ⟨v, hv⟩ = i)
  have hC_bound : ∀ i : Fin 2, (C i).card + (k - 1) ≤ Nu.card := by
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
  have h0 := hC_bound 0
  have h1 := hC_bound 1
  have hdisj : Disjoint (C 0) (C 1) := by
    rw [Finset.disjoint_left]
    intro v hv0 hv1
    obtain ⟨_, hc0⟩ := (Finset.mem_filter.mp hv0).2
    obtain ⟨_, hc1⟩ := (Finset.mem_filter.mp hv1).2
    exact absurd (hc0.symm.trans hc1) (by decide)
  have hunion : C 0 ∪ C 1 = Nu := by
    ext v
    simp only [Finset.mem_union, C, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hv
      have hhv : G.Adj u v := (Finset.mem_filter.mp hv).2
      generalize hc : c ⟨v, hhv⟩ = col
      fin_cases col
      · left; exact ⟨hv, hhv, hc⟩
      · right; exact ⟨hv, hhv, hc⟩
  have hsum : (C 0).card + (C 1).card = Nu.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  omega

/-- **Main Theorem (`dc_K4_free_deg_ge_2k_sub_2`)**:
For ALL `k ≥ 5` and ALL `n ∈ ℕ`, if `G` is a `K_4`-free `k`-chromatic double-critical
graph on `Fin n` and `u` has at least one neighbor, then:
  **`2 * (k - 1) ≤ deg(u)`** (i.e. `δ(G) ≥ 2k - 2`)! -/
theorem dc_K4_free_deg_ge_2k_sub_2 {n k : ℕ} (hk : 5 ≤ k)
    (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (k - 1))
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable (k - 2))
    (hcf4 : G.CliqueFree 4)
    (u : Fin n) (hu_nbr : ∃ v : Fin n, G.Adj u v) :
    2 * (k - 1) ≤ (Finset.univ.filter (fun v : Fin n => G.Adj u v)).card := by
  let Nu := Finset.univ.filter (fun v : Fin n => G.Adj u v)
  change 2 * (k - 1) ≤ Nu.card
  -- Helper: G[N(u)] is triangle-free (since G is K_4-free)!
  have hNu_tf : ∀ a b c : Fin n, G.Adj u a → G.Adj u b → G.Adj u c →
      G.Adj a b → G.Adj b c → ¬ G.Adj a c := by
    intro a b c hua hub huc hab hbc hac
    let K : Finset (Fin n) := {u, a, b, c}
    have hK_card : K.card = 4 := by
      have h1 : u ≠ a := hua.ne
      have h2 : u ≠ b := hub.ne
      have h3 : u ≠ c := huc.ne
      have h4 : a ≠ b := hab.ne
      have h5 : b ≠ c := hbc.ne
      have h6 : a ≠ c := hac.ne
      simp [K, h1, h2, h3, h4, h5, h6]
    have hK_clique : G.IsClique (K : Set (Fin n)) := by
      intro p hp q hq hpq
      simp only [K, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hp hq
      rcases hp with rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl
      · exact absurd rfl hpq
      · exact hua
      · exact hub
      · exact huc
      · exact hua.symm
      · exact absurd rfl hpq
      · exact hab
      · exact hac
      · exact hub.symm
      · exact hab.symm
      · exact absurd rfl hpq
      · exact hbc
      · exact huc.symm
      · exact hac.symm
      · exact hbc.symm
      · exact absurd rfl hpq
    exact hcf4 K ⟨hK_clique, hK_card⟩
  -- Pick an edge x y inside N(u) (exists since u has neighbor x, and |N(u) ∩ N(x)| ≥ k - 2 ≥ 3 > 0)
  obtain ⟨x, hux⟩ := hu_nbr
  let Nx : Finset (Fin n) := Finset.univ.filter (fun z : Fin n => G.Adj u z ∧ G.Adj x z)
  have hNx_ge : k - 2 ≤ Nx.card := common_nbr_card_ge (by omega) G hnot hdbl hux
  obtain ⟨y, hyNx⟩ := Finset.card_pos.mp (by omega : 0 < Nx.card)
  have huy : G.Adj u y := (Finset.mem_filter.mp hyNx).2.1
  have hxy : G.Adj x y := (Finset.mem_filter.mp hyNx).2.2
  let Ny : Finset (Fin n) := Finset.univ.filter (fun z : Fin n => G.Adj u z ∧ G.Adj y z)
  have hNy_ge : k - 2 ≤ Ny.card := common_nbr_card_ge (by omega) G hnot hdbl huy
  -- Nx and Ny are disjoint independent sets inside Nu!
  have hNx_sub : Nx ⊆ Nu := fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2.1⟩
  have hNy_sub : Ny ⊆ Nu := fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2.1⟩
  have hdisj_xy : Disjoint Nx Ny := by
    rw [Finset.disjoint_left]
    intro z hzx hzy
    exact hNu_tf x y z hux huy (Finset.mem_filter.mp hzx).2.1 hxy
      (Finset.mem_filter.mp hzy).2.2 (Finset.mem_filter.mp hzx).2.2
  have hNx_ind : ∀ a ∈ Nx, ∀ b ∈ Nx, ¬ G.Adj a b := by
    intro a ha b hb hab
    exact hNu_tf x a b hux (Finset.mem_filter.mp ha).2.1 (Finset.mem_filter.mp hb).2.1
      (Finset.mem_filter.mp ha).2.2 hab (Finset.mem_filter.mp hb).2.2
  have hNy_ind : ∀ a ∈ Ny, ∀ b ∈ Ny, ¬ G.Adj a b := by
    intro a ha b hb hab
    exact hNu_tf y a b huy (Finset.mem_filter.mp ha).2.1 (Finset.mem_filter.mp hb).2.1
      (Finset.mem_filter.mp ha).2.2 hab (Finset.mem_filter.mp hb).2.2
  -- Immediate lower bound: Nu.card ≥ 2k - 4 ≥ k (since k ≥ 5)
  have hNu_ge_2k4 : 2 * (k - 2) ≤ Nu.card := by
    calc 2 * (k - 2) = (k - 2) + (k - 2) := by omega
      _ ≤ Nx.card + Ny.card := Nat.add_le_add hNx_ge hNy_ge
      _ = (Nx ∪ Ny).card := (Finset.card_union_of_disjoint hdisj_xy).symm
      _ ≤ Nu.card := Finset.card_le_card (Finset.union_subset hNx_sub hNy_sub)
  have hdeg_k : k ≤ Nu.card := by omega
  -- Now suppose for contradiction that Nu.card ≤ 2k - 3; we prove G[N(u)] is 2-colorable!
  by_contra hlt
  have hNu_le : Nu.card ≤ 2 * k - 3 := by omega
  have hcol2 : (G.induce {v : Fin n | G.Adj u v}).Colorable 2 := by
    let R : Finset (Fin n) := Nu \ (Nx ∪ Ny)
    have hR_card : R.card ≤ 1 := by
      have hsub : Nx ∪ Ny ⊆ Nu := Finset.union_subset hNx_sub hNy_sub
      have h1 : R.card = Nu.card - (Nx ∪ Ny).card := Finset.card_sdiff_of_subset hsub
      have h2 : (Nx ∪ Ny).card = Nx.card + Ny.card := Finset.card_union_of_disjoint hdisj_xy
      omega
    by_cases hR_empty : R = ∅
    · -- Every vertex in Nu is in Nx or Ny! Color Nx with 0, Ny with 1!
      refine ⟨Coloring.mk (fun v => if v.1 ∈ Nx then 0 else 1) ?_⟩
      intro a b hab
      have haNu : a.1 ∈ Nu := Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩
      have hbNu : b.1 ∈ Nu := Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩
      have haU : a.1 ∈ Nx ∪ Ny := by
        by_contra h; exact Finset.notMem_empty a.1 (hR_empty ▸ Finset.mem_sdiff.mpr ⟨haNu, h⟩)
      have hbU : b.1 ∈ Nx ∪ Ny := by
        by_contra h; exact Finset.notMem_empty b.1 (hR_empty ▸ Finset.mem_sdiff.mpr ⟨hbNu, h⟩)
      by_cases hax : a.1 ∈ Nx <;> by_cases hbx : b.1 ∈ Nx
      · exact absurd hab (hNx_ind a.1 hax b.1 hbx)
      · simp [hax, hbx]
      · simp [hax, hbx]
      · have hay : a.1 ∈ Ny := (Finset.mem_union.mp haU).resolve_left hax
        have hby : b.1 ∈ Ny := (Finset.mem_union.mp hbU).resolve_left hbx
        exact absurd hab (hNy_ind a.1 hay b.1 hby)
    · -- R has exactly 1 vertex z! And |Nx| = |Ny| = k - 2!
      obtain ⟨z, hzR⟩ := Finset.nonempty_iff_ne_empty.mpr hR_empty
      have hR_eq : R = {z} := by
        have hsub : {z} ⊆ R := Finset.singleton_subset_iff.mpr hzR
        exact (Finset.eq_of_subset_of_card_le hsub (by simp; omega)).symm
      have hNx_eq : Nx.card = k - 2 := by
        have hsub : Nx ∪ Ny ⊆ Nu := Finset.union_subset hNx_sub hNy_sub
        have h1 : R.card = Nu.card - (Nx ∪ Ny).card := Finset.card_sdiff_of_subset hsub
        have h2 : (Nx ∪ Ny).card = Nx.card + Ny.card := Finset.card_union_of_disjoint hdisj_xy
        have h3 : R.card = 1 := by rw [hR_eq]; simp
        omega
      have hNy_eq : Ny.card = k - 2 := by
        have hsub : Nx ∪ Ny ⊆ Nu := Finset.union_subset hNx_sub hNy_sub
        have h1 : R.card = Nu.card - (Nx ∪ Ny).card := Finset.card_sdiff_of_subset hsub
        have h2 : (Nx ∪ Ny).card = Nx.card + Ny.card := Finset.card_union_of_disjoint hdisj_xy
        have h3 : R.card = 1 := by rw [hR_eq]; simp
        omega
      have huz : G.Adj u z := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hzR).1).2
      let Nz : Finset (Fin n) := Finset.univ.filter (fun w : Fin n => G.Adj u w ∧ G.Adj z w)
      have hNz_ge : k - 2 ≤ Nz.card := common_nbr_card_ge (by omega) G hnot hdbl huz
      -- Every w ∈ Nz lies in Nx ∪ Ny (since w ∈ Nu and w ≠ z)
      have hNz_sub : Nz ⊆ Nx ∪ Ny := by
        intro w hw
        have hwNu : w ∈ Nu := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2.1⟩
        have hwz : w ≠ z := (Finset.mem_filter.mp hw).2.2.ne.symm
        by_contra hnotU
        have hwR : w ∈ R := Finset.mem_sdiff.mpr ⟨hwNu, hnotU⟩
        rw [hR_eq, Finset.mem_singleton] at hwR
        exact hwz hwR
      -- Show z CANNOT have neighbors in BOTH Nx and Ny!
      have hnot_both : ¬ ((Nz ∩ Nx).Nonempty ∧ (Nz ∩ Ny).Nonempty) := by
        rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
        have haNz : a ∈ Nz := (Finset.mem_inter.mp ha).1
        have haNx : a ∈ Nx := (Finset.mem_inter.mp ha).2
        have hbNz : b ∈ Nz := (Finset.mem_inter.mp hb).1
        have hbNy : b ∈ Ny := (Finset.mem_inter.mp hb).2
        -- Neighbors of a in Nu lie in {z} ∪ (Ny \ (Nz ∩ Ny))!
        have hua : G.Adj u a := (Finset.mem_filter.mp haNx).2.1
        let Na : Finset (Fin n) := Finset.univ.filter (fun w : Fin n => G.Adj u w ∧ G.Adj a w)
        have hNa_ge : k - 2 ≤ Na.card := common_nbr_card_ge (by omega) G hnot hdbl hua
        have hNa_sub : Na ⊆ insert z (Ny \ (Nz ∩ Ny)) := by
          intro w hw
          have huw : G.Adj u w := (Finset.mem_filter.mp hw).2.1
          have haw : G.Adj a w := (Finset.mem_filter.mp hw).2.2
          by_cases hwz : w = z
          · exact Finset.mem_insert.mpr (Or.inl hwz)
          · apply Finset.mem_insert.mpr; right
            have hwU : w ∈ Nx ∪ Ny := by
              by_contra hnotU
              have hwR : w ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, huw⟩, hnotU⟩
              rw [hR_eq, Finset.mem_singleton] at hwR; exact hwz hwR
            have hw_not_Nx : w ∉ Nx := fun hwNx => hNx_ind a haNx w hwNx haw
            have hwNy : w ∈ Ny := (Finset.mem_union.mp hwU).resolve_left hw_not_Nx
            refine Finset.mem_sdiff.mpr ⟨hwNy, fun hwInter => ?_⟩
            have hzw : G.Adj z w := (Finset.mem_filter.mp (Finset.mem_inter.mp hwInter).1).2.2
            have hza : G.Adj z a := (Finset.mem_filter.mp haNz).2.2
            exact hNu_tf z a w huz hua huw hza haw hzw
        have hNa_le : Na.card ≤ 1 + (Ny.card - (Nz ∩ Ny).card) := by
          have h1 := Finset.card_le_card hNa_sub
          have h2 : (insert z (Ny \ (Nz ∩ Ny))).card ≤ 1 + (Ny \ (Nz ∩ Ny)).card := by
            have := Finset.card_insert_le z (Ny \ (Nz ∩ Ny)); omega
          have h3 : (Ny \ (Nz ∩ Ny)).card = Ny.card - (Nz ∩ Ny).card :=
            Finset.card_sdiff_of_subset Finset.inter_subset_right
          omega
        -- Symmetrically for b ∈ Nz ∩ Ny!
        have hub : G.Adj u b := (Finset.mem_filter.mp hbNy).2.1
        let Nb : Finset (Fin n) := Finset.univ.filter (fun w : Fin n => G.Adj u w ∧ G.Adj b w)
        have hNb_ge : k - 2 ≤ Nb.card := common_nbr_card_ge (by omega) G hnot hdbl hub
        have hNb_sub : Nb ⊆ insert z (Nx \ (Nz ∩ Nx)) := by
          intro w hw
          have huw : G.Adj u w := (Finset.mem_filter.mp hw).2.1
          have hbw : G.Adj b w := (Finset.mem_filter.mp hw).2.2
          by_cases hwz : w = z
          · exact Finset.mem_insert.mpr (Or.inl hwz)
          · apply Finset.mem_insert.mpr; right
            have hwU : w ∈ Nx ∪ Ny := by
              by_contra hnotU
              have hwR : w ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, huw⟩, hnotU⟩
              rw [hR_eq, Finset.mem_singleton] at hwR; exact hwz hwR
            have hw_not_Ny : w ∉ Ny := fun hwNy => hNy_ind b hbNy w hwNy hbw
            have hwNx : w ∈ Nx := (Finset.mem_union.mp hwU).resolve_right hw_not_Ny
            refine Finset.mem_sdiff.mpr ⟨hwNx, fun hwInter => ?_⟩
            have hzw : G.Adj z w := (Finset.mem_filter.mp (Finset.mem_inter.mp hwInter).1).2.2
            have hzb : G.Adj z b := (Finset.mem_filter.mp hbNz).2.2
            exact hNu_tf z b w huz hub huw hzb hbw hzw
        have hNb_le : Nb.card ≤ 1 + (Nx.card - (Nz ∩ Nx).card) := by
          have h1 := Finset.card_le_card hNb_sub
          have h2 : (insert z (Nx \ (Nz ∩ Nx))).card ≤ 1 + (Nx \ (Nz ∩ Nx)).card := by
            have := Finset.card_insert_le z (Nx \ (Nz ∩ Nx)); omega
          have h3 : (Nx \ (Nz ∩ Nx)).card = Nx.card - (Nz ∩ Nx).card :=
            Finset.card_sdiff_of_subset Finset.inter_subset_right
          omega
        -- Finally, |Nz| = |Nz ∩ Nx| + |Nz ∩ Ny| ≤ 1 + 1 = 2 < 3 ≤ k - 2!
        have hNz_split : Nz = (Nz ∩ Nx) ∪ (Nz ∩ Ny) := by
          ext w; simp only [Finset.mem_union, Finset.mem_inter]
          constructor
          · intro hw; rcases Finset.mem_union.mp (hNz_sub hw) with hx | hy
            · left; exact ⟨hw, hx⟩
            · right; exact ⟨hw, hy⟩
          · rintro (⟨hw, _⟩ | ⟨hw, _⟩) <;> exact hw
        have hNz_disj : Disjoint (Nz ∩ Nx) (Nz ∩ Ny) :=
          Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hdisj_xy
        have hNz_card : Nz.card = (Nz ∩ Nx).card + (Nz ∩ Ny).card := by
          conv_lhs => rw [hNz_split]
          exact Finset.card_union_of_disjoint hNz_disj
        have hle_x : (Nz ∩ Nx).card ≤ Nx.card := Finset.card_le_card Finset.inter_subset_right
        have hle_y : (Nz ∩ Ny).card ≤ Ny.card := Finset.card_le_card Finset.inter_subset_right
        omega
      -- Therefore z has NO neighbor in Nx, OR z has NO neighbor in Ny!
      by_cases hzx_empty : ¬ (Nz ∩ Nx).Nonempty
      · -- z has no neighbor in Nx ⇒ color Nx ∪ {z} with 0, Ny with 1!
        refine ⟨Coloring.mk (fun v => if v.1 ∈ Nx ∨ v.1 = z then 0 else 1) ?_⟩
        intro a b hab
        have haNu : a.1 ∈ Nu := Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩
        have hbNu : b.1 ∈ Nu := Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩
        have ha_mem : a.1 ∈ Nx ∨ a.1 = z ∨ a.1 ∈ Ny := by
          by_cases hU : a.1 ∈ Nx ∪ Ny
          · rcases Finset.mem_union.mp hU with h | h
            · exact Or.inl h
            · exact Or.inr (Or.inr h)
          · have haR : a.1 ∈ R := Finset.mem_sdiff.mpr ⟨haNu, hU⟩
            rw [hR_eq, Finset.mem_singleton] at haR; exact Or.inr (Or.inl haR)
        have hb_mem : b.1 ∈ Nx ∨ b.1 = z ∨ b.1 ∈ Ny := by
          by_cases hU : b.1 ∈ Nx ∪ Ny
          · rcases Finset.mem_union.mp hU with h | h
            · exact Or.inl h
            · exact Or.inr (Or.inr h)
          · have hbR : b.1 ∈ R := Finset.mem_sdiff.mpr ⟨hbNu, hU⟩
            rw [hR_eq, Finset.mem_singleton] at hbR; exact Or.inr (Or.inl hbR)
        by_cases ha0 : a.1 ∈ Nx ∨ a.1 = z <;> by_cases hb0 : b.1 ∈ Nx ∨ b.1 = z
        · rcases ha0 with hax | haz <;> rcases hb0 with hbx | hbz
          · exact absurd hab (hNx_ind a.1 hax b.1 hbx)
          · exact absurd ⟨a.1, Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2, hbz ▸ hab.symm⟩, hax⟩⟩ hzx_empty
          · exact absurd ⟨b.1, Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2, haz ▸ hab⟩, hbx⟩⟩ hzx_empty
          · exact absurd (haz.trans hbz.symm) (G.ne_of_adj hab)
        · simp [ha0, hb0]
        · simp [ha0, hb0]
        · have hay : a.1 ∈ Ny := by tauto
          have hby : b.1 ∈ Ny := by tauto
          exact absurd hab (hNy_ind a.1 hay b.1 hby)
      · -- z has no neighbor in Ny ⇒ color Nx with 0, Ny ∪ {z} with 1!
        have hzy_empty : ¬ (Nz ∩ Ny).Nonempty := fun h => hnot_both ⟨not_not.mp hzx_empty, h⟩
        refine ⟨Coloring.mk (fun v => if v.1 ∈ Nx then 0 else 1) ?_⟩
        intro a b hab
        have haNu : a.1 ∈ Nu := Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩
        have hbNu : b.1 ∈ Nu := Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2⟩
        have ha_mem : a.1 ∈ Nx ∨ a.1 = z ∨ a.1 ∈ Ny := by
          by_cases hU : a.1 ∈ Nx ∪ Ny
          · rcases Finset.mem_union.mp hU with h | h
            · exact Or.inl h
            · exact Or.inr (Or.inr h)
          · have haR : a.1 ∈ R := Finset.mem_sdiff.mpr ⟨haNu, hU⟩
            rw [hR_eq, Finset.mem_singleton] at haR; exact Or.inr (Or.inl haR)
        have hb_mem : b.1 ∈ Nx ∨ b.1 = z ∨ b.1 ∈ Ny := by
          by_cases hU : b.1 ∈ Nx ∪ Ny
          · rcases Finset.mem_union.mp hU with h | h
            · exact Or.inl h
            · exact Or.inr (Or.inr h)
          · have hbR : b.1 ∈ R := Finset.mem_sdiff.mpr ⟨hbNu, hU⟩
            rw [hR_eq, Finset.mem_singleton] at hbR; exact Or.inr (Or.inl hbR)
        by_cases hax : a.1 ∈ Nx <;> by_cases hbx : b.1 ∈ Nx
        · exact absurd hab (hNx_ind a.1 hax b.1 hbx)
        · simp [hax, hbx]
        · simp [hax, hbx]
        · rcases (by tauto : a.1 = z ∨ a.1 ∈ Ny) with haz | hay <;>
            rcases (by tauto : b.1 = z ∨ b.1 ∈ Ny) with hbz | hby
          · exact absurd (haz.trans hbz.symm) (G.ne_of_adj hab)
          · exact absurd ⟨b.1, Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.2, haz ▸ hab⟩, hby⟩⟩ hzy_empty
          · exact absurd ⟨a.1, Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2, hbz ▸ hab.symm⟩, hay⟩⟩ hzy_empty
          · exact absurd hab (hNy_ind a.1 hay b.1 hby)
  have hge := bipartite_nbr_deg_ge_2k_sub_2 (by omega) G hnot hdbl u hdeg_k hcol2
  change 2 * (k - 1) ≤ Nu.card at hge
  omega

end Erdos628DCK4FreeDelta
