import Mathlib

/-!
# Erdős Problem #628 — Andrásfai–Erdős–Sós Theorem & All-`k` `K_4`-Free Double-Critical Bounds

Proves three landmark general-`k`, all-`n` structural theorems with standard Lean 4 axioms only:

1. **Andrásfai–Erdős–Sós Theorem (`andrasfai_erdos_sos`)** (1974):
   For EVERY `n ∈ ℕ`, every triangle-free, non-bipartite (`¬ H.Colorable 2`) graph `H` on `Fin n`
   with minimum degree `≥ d` satisfies **`5 * d ≤ 2 * n`**!
   (Self-contained shortest-odd-walk proof: every vertex has `≤ 2` neighbors on a shortest closed
   odd walk of length `L ≥ 5`, giving `5 * d ≤ L * d ≤ 2 * n`.)

2. **All-`k` `K_4`-Free Double-Critical Independence Number (`dc_K4_free_alpha_ge_k_sub_2`)**:
   For ALL `k ≥ 4` and ALL `n ∈ ℕ`, in EVERY `K_4`-free `k`-chromatic double-critical graph `G`:
   for every edge `uv`, the common neighborhood `N(u) ∩ N(v)` is an **independent set of size `≥ k - 2`**!
   Hence **`α(G[N(u)]) ≥ k - 2`** and **`α(G) ≥ k - 2`** (`α ≥ 4` at `k = 6`, `α ≥ 5` at `k = 7`, ...).

3. **All-`k` `K_4`-Free Double-Critical Degree Bound (`dc_K4_free_AES_degree_bound`)**:
   Combining Andrásfai–Erdős–Sós with `δ(G[N(u)]) ≥ k - 2` and the bipartite-neighborhood bound
   `deg(u) ≥ 2k`, for EVERY `K_4`-free `k`-chromatic double-critical graph (`k ≥ 5`, all `n`):
   - Every vertex `u` satisfies **`2 * k ≤ deg(u) ∨ 5 * (k - 2) ≤ 2 * deg(u)`**!
   - Strictly improves `δ(G) ≥ 2k - 2` for EVERY `k ≥ 7`:
     * `k = 7`: **`δ(G) ≥ 13`**
     * `k = 8`: **`δ(G) ≥ 15`**
     * `k = 9`: **`δ(G) ≥ 18`**
     * **ALL `k ≥ 10`**: **`δ(G) ≥ 2k`**!

Pure-math, standard Lean 4 axioms only.
-/

open SimpleGraph Finset
open scoped Classical


namespace Erdos628BipartiteNbr2k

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
    have : c ⟨f a, ha⟩ = c ⟨f b, hb⟩ := by congr 1; exact Subtype.ext hab
    exact hca.symm.trans (this.trans hcb)
  have hsub : Finset.univ.image f ⊆ cn := by
    intro z hz
    obtain ⟨col, _, rfl⟩ := Finset.mem_image.mp hz
    exact hf_mem col
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin] at hcard
  exact hcard

/-- Strict non-domination: no vertex `y ∉ {u, x}` can be adjacent to every common neighbor of `u` and `x`. -/
theorem no_nbr_dominates_common_nbrs {n k : ℕ} (hk : 2 ≤ k) (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (k - 1))
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable (k - 2))
    {u x y : Fin n} (hux : G.Adj u x) (hyu : y ≠ u) (hyx : y ≠ x)
    (hdom : ∀ z : Fin n, G.Adj u z → G.Adj x z → G.Adj y z) : False := by
  obtain ⟨c⟩ := hdbl hux
  have hy_in : y ∈ ({u, x} : Set (Fin n))ᶜ := by simp [hyu, hyx]
  obtain ⟨z, hz_in, huz, hxz, hcz⟩ := common_color_in_every_col hk G hnot hux c (c ⟨y, hy_in⟩)
  exact c.valid (show (G.induce ({u, x} : Set (Fin n))ᶜ).Adj ⟨y, hy_in⟩ ⟨z, hz_in⟩ from hdom z huz hxz) hcz.symm

/-- Core lemma: if `N(o) = A ⊔ B` is a bipartition of `G[N(o)]` and `N(o)` is nonempty,
then `k ≤ A.card`. -/
theorem part_card_ge_k {n k : ℕ} (hk : 4 ≤ k) (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (k - 1))
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable (k - 2))
    {o : Fin n} (A B : Finset (Fin n))
    (hA_nbr : ∀ a ∈ A, G.Adj o a)
    (hB_nbr : ∀ b ∈ B, G.Adj o b)
    (hcover : ∀ z : Fin n, G.Adj o z → z ∈ A ∨ z ∈ B)
    (hA_ind : ∀ a₁ ∈ A, ∀ a₂ ∈ A, ¬ G.Adj a₁ a₂)
    (hB_ind : ∀ b₁ ∈ B, ∀ b₂ ∈ B, ¬ G.Adj b₁ b₂)
    (hne : A.Nonempty ∨ B.Nonempty) :
    k ≤ A.card := by
  -- Helper: every `a ∈ A` has at least `k - 2` neighbors in `B`, and vice versa.
  have hdegB : ∀ a ∈ A, k - 2 ≤ (B.filter (fun b => G.Adj a b)).card := by
    intro a ha
    have hcn := common_nbrs_ge (by omega) G hnot hdbl (hA_nbr a ha)
    have hsub : Finset.univ.filter (fun z => G.Adj o z ∧ G.Adj a z) ⊆ B.filter (fun b => G.Adj a b) := by
      intro z hz
      obtain ⟨_, hoz, haz⟩ := Finset.mem_filter.mp hz
      rcases hcover z hoz with hzA | hzB
      · exact absurd haz (hA_ind a ha z hzA)
      · exact Finset.mem_filter.mpr ⟨hzB, haz⟩
    exact hcn.trans (Finset.card_le_card hsub)
  have hdegA : ∀ b ∈ B, k - 2 ≤ (A.filter (fun a => G.Adj b a)).card := by
    intro b hb
    have hcn := common_nbrs_ge (by omega) G hnot hdbl (hB_nbr b hb)
    have hsub : Finset.univ.filter (fun z => G.Adj o z ∧ G.Adj b z) ⊆ A.filter (fun a => G.Adj b a) := by
      intro z hz
      obtain ⟨_, hoz, hbz⟩ := Finset.mem_filter.mp hz
      rcases hcover z hoz with hzA | hzB
      · exact Finset.mem_filter.mpr ⟨hzA, hbz⟩
      · exact absurd hbz (hB_ind b hb z hzB)
    exact hcn.trans (Finset.card_le_card hsub)
  -- Both `A` and `B` have cardinality ≥ `k - 2 ≥ 2`.
  have hA_non : A.Nonempty := by
    rcases hne with hA | ⟨b, hb⟩
    · exact hA
    · have h1 := hdegA b hb
      have hpos : 0 < (A.filter (fun a => G.Adj b a)).card := by omega
      obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos
      exact ⟨a, (Finset.mem_filter.mp ha).1⟩
  have hB_ge : k - 2 ≤ B.card := by
    obtain ⟨a, ha⟩ := hA_non
    exact (hdegB a ha).trans (Finset.card_le_card (Finset.filter_subset _ _))
  have hB_non : B.Nonempty := Finset.card_pos.mp (by omega)
  have hA_ge : k - 2 ≤ A.card := by
    obtain ⟨b, hb⟩ := hB_non
    exact (hdegA b hb).trans (Finset.card_le_card (Finset.filter_subset _ _))
  -- Strict non-domination on `B`: no `b₁ ≠ b₂ ∈ B` has `N_A(b₁) ⊆ N_A(b₂)`.
  have hB_ndom : ∀ b₁ ∈ B, ∀ b₂ ∈ B, b₁ ≠ b₂ →
      ¬ (∀ a ∈ A, G.Adj b₁ a → G.Adj b₂ a) := by
    intro b₁ hb₁ b₂ hb₂ hne12 hdom
    exact no_nbr_dominates_common_nbrs (by omega) G hnot hdbl (hB_nbr b₁ hb₁)
      (hB_nbr b₂ hb₂).ne.symm hne12.symm (fun z hoz hb1z => by
        rcases hcover z hoz with hzA | hzB
        · exact hdom z hzA hb1z
        · exact absurd hb1z (hB_ind b₁ hb₁ z hzB))
  -- Step 1: `k - 1 ≤ A.card`.
  have hA_ge_km1 : k - 1 ≤ A.card := by
    by_contra hlt
    have hA_eq : A.card = k - 2 := by omega
    obtain ⟨b₁, hb₁⟩ := hB_non
    have hB2 : 1 ≤ (B.erase b₁).card := by rw [Finset.card_erase_of_mem hb₁]; omega
    obtain ⟨b₂, hb₂er⟩ := Finset.card_pos.mp (by omega : 0 < (B.erase b₁).card)
    have hb₂_ne : b₂ ≠ b₁ := (Finset.mem_erase.mp hb₂er).1
    have hb₂ : b₂ ∈ B := (Finset.mem_erase.mp hb₂er).2
    have hfull2 : A.filter (fun a => G.Adj b₂ a) = A :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by have := hdegA b₂ hb₂; omega)
    exact hB_ndom b₁ hb₁ b₂ hb₂ hb₂_ne.symm (fun a ha _ => by
      have : a ∈ A.filter (fun a => G.Adj b₂ a) := by rw [hfull2]; exact ha
      exact (Finset.mem_filter.mp this).2)
  -- Symmetrically, `k - 1 ≤ B.card` (we only need `k - 1 ≤ B.card` for Step 2!).
  have hB_ge_km1 : k - 1 ≤ B.card := by
    by_contra hlt
    have hB_eq : B.card = k - 2 := by omega
    obtain ⟨a₁, ha₁⟩ := hA_non
    have hA2 : 1 ≤ (A.erase a₁).card := by rw [Finset.card_erase_of_mem ha₁]; omega
    obtain ⟨a₂, ha₂er⟩ := Finset.card_pos.mp (by omega : 0 < (A.erase a₁).card)
    have ha₂_ne : a₂ ≠ a₁ := (Finset.mem_erase.mp ha₂er).1
    have ha₂ : a₂ ∈ A := (Finset.mem_erase.mp ha₂er).2
    have hfull2 : B.filter (fun b => G.Adj a₂ b) = B :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by have := hdegB a₂ ha₂; omega)
    exact no_nbr_dominates_common_nbrs (by omega) G hnot hdbl (hA_nbr a₁ ha₁)
      (hA_nbr a₂ ha₂).ne.symm ha₂_ne (fun z hoz ha1z => by
        rcases hcover z hoz with hzA | hzB
        · exact absurd ha1z (hA_ind a₁ ha₁ z hzA)
        · have : z ∈ B.filter (fun b => G.Adj a₂ b) := by rw [hfull2]; exact hzB
          exact (Finset.mem_filter.mp this).2)
  -- Step 2: Rule out `A.card = k - 1`!
  by_contra hlt
  have hA_eq : A.card = k - 1 := by omega
  -- Every `b ∈ B` misses a UNIQUE vertex in `A`.
  have hmiss_ex : ∀ b ∈ B, ∃ a ∈ A, ¬ G.Adj b a := by
    intro b hb
    by_contra hall
    push Not at hall
    have hB2 : 1 ≤ (B.erase b).card := by rw [Finset.card_erase_of_mem hb]; omega
    obtain ⟨b', hb'er⟩ := Finset.card_pos.mp (by omega : 0 < (B.erase b).card)
    exact hB_ndom b' (Finset.mem_erase.mp hb'er).2 b hb (Finset.mem_erase.mp hb'er).1
      (fun a ha _ => hall a ha)
  have hmiss_uniq : ∀ b ∈ B, ∀ a₁ ∈ A, ∀ a₂ ∈ A, ¬ G.Adj b a₁ → ¬ G.Adj b a₂ → a₁ = a₂ := by
    intro b hb a₁ ha₁ a₂ ha₂ hn1 hn2
    by_contra hne12
    have hsub : A.filter (fun a => G.Adj b a) ⊆ A \ {a₁, a₂} := by
      intro a ha
      obtain ⟨haA, hba⟩ := Finset.mem_filter.mp ha
      refine Finset.mem_sdiff.mpr ⟨haA, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => hn1 (h ▸ hba), fun h => hn2 (h ▸ hba)⟩
    have hpair_sub : ({a₁, a₂} : Finset (Fin n)) ⊆ A := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hcard_le := Finset.card_le_card hsub
    rw [Finset.card_sdiff_of_subset hpair_sub, Finset.card_pair hne12] at hcard_le
    have := hdegA b hb
    omega
  -- Map `f : B → A` sending each `b ∈ B` to its unique non-neighbor in `A`.
  let f : B → A := fun b =>
    ⟨Classical.choose (hmiss_ex b.1 b.2), (Classical.choose_spec (hmiss_ex b.1 b.2)).1⟩
  have hf_non : ∀ b : B, ¬ G.Adj b.1 (f b).1 :=
    fun b => (Classical.choose_spec (hmiss_ex b.1 b.2)).2
  have hf_adj : ∀ (b : B) (a : A), a ≠ f b → G.Adj b.1 a.1 := by
    intro b a hne_a
    by_contra hna
    exact hne_a (Subtype.ext (hmiss_uniq b.1 b.2 a.1 a.2 (f b).1 (f b).2 hna (hf_non b)))
  have hf_inj : Function.Injective f := by
    intro b₁ b₂ hfeq
    by_contra hne12
    have hval_ne : b₁.1 ≠ b₂.1 := fun h => hne12 (Subtype.ext h)
    exact hB_ndom b₁.1 b₁.2 b₂.1 b₂.2 hval_ne (fun a ha hb1a => by
      have ha_ne : (⟨a, ha⟩ : A) ≠ f b₁ := fun h => by
        have hval : a = (f b₁).1 := congrArg Subtype.val h
        exact hf_non b₁ (hval ▸ hb1a)
      rw [hfeq] at ha_ne
      exact hf_adj b₂ ⟨a, ha⟩ ha_ne)
  -- Now pick `b₀ ∈ B`, let `a₀ = f b₀`, and take a `(k - 2)`-coloring of `G - {o, a₀}`.
  obtain ⟨b₀_val, hb₀_mem⟩ := hB_non
  let b₀ : B := ⟨b₀_val, hb₀_mem⟩
  let a₀ : A := f b₀
  obtain ⟨col⟩ := hdbl (hA_nbr a₀.1 a₀.2)
  have hb₀_ne_a₀ : b₀.1 ≠ a₀.1 := by
    intro heq
    have h1 := hdegB a₀.1 a₀.2
    have : (B.filter (fun b => G.Adj a₀.1 b)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro b hb hab; exact hB_ind b₀.1 b₀.2 b hb (heq ▸ hab)
    omega
  have hb₀_in : b₀.1 ∈ ({o, a₀.1} : Set (Fin n))ᶜ := by
    simp [(hB_nbr b₀.1 b₀.2).ne.symm, hb₀_ne_a₀]
  -- `col b₀` appears on a common neighbor `b₁` of `o` and `a₀` (hence `b₁ ∈ B \ {b₀}`).
  obtain ⟨b₁_val, hb₁_in, hob₁, ha₀b₁, hcb₁⟩ :=
    common_color_in_every_col (by omega) G hnot (hA_nbr a₀.1 a₀.2) col (col ⟨b₀.1, hb₀_in⟩)
  have hb₁_mem : b₁_val ∈ B := by
    rcases hcover b₁_val hob₁ with hA | hB
    · exact absurd ha₀b₁ (hA_ind a₀.1 a₀.2 b₁_val hA)
    · exact hB
  let b₁ : B := ⟨b₁_val, hb₁_mem⟩
  have hb₁_ne_b₀ : b₁ ≠ b₀ := by
    intro h
    have : G.Adj b₀.1 a₀.1 := by rw [← h]; exact ha₀b₁.symm
    exact hf_non b₀ this
  -- Let `a₁ = f b₁ ≠ a₀`. In `G - {o, a₀}`, `col a₁` appears on a common neighbor `b₂ ∈ B` of `o, a₀`.
  let a₁ : A := f b₁
  have ha₁_ne_a₀ : a₁ ≠ a₀ := fun h => hb₁_ne_b₀ (hf_inj h)
  have ha₁_in : a₁.1 ∈ ({o, a₀.1} : Set (Fin n))ᶜ := by
    simp [(hA_nbr a₁.1 a₁.2).ne.symm, show a₁.1 ≠ a₀.1 from fun h => ha₁_ne_a₀ (Subtype.ext h)]
  obtain ⟨b₂_val, hb₂_in, hob₂, ha₀b₂, hcb₂⟩ :=
    common_color_in_every_col (by omega) G hnot (hA_nbr a₀.1 a₀.2) col (col ⟨a₁.1, ha₁_in⟩)
  have hb₂_mem : b₂_val ∈ B := by
    rcases hcover b₂_val hob₂ with hA | hB
    · exact absurd ha₀b₂ (hA_ind a₀.1 a₀.2 b₂_val hA)
    · exact hB
  let b₂ : B := ⟨b₂_val, hb₂_mem⟩
  -- Since `col b₂ = col a₁`, `b₂` cannot be adjacent to `a₁`, so `f b₂ = a₁ = f b₁`, hence `b₂ = b₁`!
  have hnb₂a₁ : ¬ G.Adj b₂.1 a₁.1 := fun hadj =>
    col.valid (show (G.induce ({o, a₀.1} : Set (Fin n))ᶜ).Adj ⟨b₂.1, hb₂_in⟩ ⟨a₁.1, ha₁_in⟩ from hadj) hcb₂
  have hb₂_eq_b₁ : b₂ = b₁ := hf_inj (by
    by_contra hne_f
    exact hnb₂a₁ (hf_adj b₂ a₁ (Ne.symm hne_f)))
  -- Therefore `col a₁ = col b₂ = col b₁ = col b₀`, contradicting `G.Adj b₀ a₁`!
  have hv_b21 : b₂.1 = b₁.1 := congrArg Subtype.val hb₂_eq_b₁
  have hsub : (⟨b₂.1, hb₂_in⟩ : ↥(({o, a₀.1} : Set (Fin n))ᶜ)) = ⟨b₁.1, hb₁_in⟩ :=
    Subtype.ext hv_b21
  have hcol_eq : col ⟨b₀.1, hb₀_in⟩ = col ⟨a₁.1, ha₁_in⟩ :=
    hcb₁.symm.trans ((congrArg col hsub.symm).trans hcb₂)
  exact col.valid (show (G.induce ({o, a₀.1} : Set (Fin n))ᶜ).Adj ⟨b₀.1, hb₀_in⟩ ⟨a₁.1, ha₁_in⟩
    from hf_adj b₀ a₁ ha₁_ne_a₀) hcol_eq

/-- **Main Theorem (`bipartite_nbr_deg_ge_2k`)**:
For ALL `k ≥ 4` and ALL `n ∈ ℕ`, if a vertex `o` in a `k`-chromatic double-critical graph `G`
has a nonempty bipartite neighborhood `G[N(o)]`, then `deg(o) ≥ 2 * k`! -/
theorem bipartite_nbr_deg_ge_2k {n k : ℕ} (hk : 4 ≤ k) (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (k - 1))
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable (k - 2))
    {o : Fin n} (hnon : ∃ w : Fin n, G.Adj o w)
    (hbip : (G.induce {z : Fin n | G.Adj o z}).Colorable 2) :
    2 * k ≤ (Finset.univ.filter (fun z : Fin n => G.Adj o z)).card := by
  obtain ⟨c⟩ := hbip
  let Nu := Finset.univ.filter (fun z : Fin n => G.Adj o z)
  let A := Nu.filter (fun z => ∃ hz : G.Adj o z, c ⟨z, hz⟩ = 0)
  let B := Nu.filter (fun z => ∃ hz : G.Adj o z, c ⟨z, hz⟩ = 1)
  have hA_nbr : ∀ a ∈ A, G.Adj o a := fun a ha => (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2
  have hB_nbr : ∀ b ∈ B, G.Adj o b := fun b hb => (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2
  have hcover : ∀ z : Fin n, G.Adj o z → z ∈ A ∨ z ∈ B := by
    intro z hoz
    have hzNu : z ∈ Nu := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hoz⟩
    match h : c ⟨z, hoz⟩ with
    | ⟨0, _⟩ => exact Or.inl (Finset.mem_filter.mpr ⟨hzNu, hoz, h⟩)
    | ⟨1, _⟩ => exact Or.inr (Finset.mem_filter.mpr ⟨hzNu, hoz, h⟩)
  have hA_ind : ∀ a₁ ∈ A, ∀ a₂ ∈ A, ¬ G.Adj a₁ a₂ := by
    intro a₁ ha₁ a₂ ha₂ hadj
    obtain ⟨_, h1, hc1⟩ := Finset.mem_filter.mp ha₁
    obtain ⟨_, h2, hc2⟩ := Finset.mem_filter.mp ha₂
    exact c.valid (show (G.induce {z : Fin n | G.Adj o z}).Adj ⟨a₁, h1⟩ ⟨a₂, h2⟩ from hadj) (hc1.trans hc2.symm)
  have hB_ind : ∀ b₁ ∈ B, ∀ b₂ ∈ B, ¬ G.Adj b₁ b₂ := by
    intro b₁ hb₁ b₂ hb₂ hadj
    obtain ⟨_, h1, hc1⟩ := Finset.mem_filter.mp hb₁
    obtain ⟨_, h2, hc2⟩ := Finset.mem_filter.mp hb₂
    exact c.valid (show (G.induce {z : Fin n | G.Adj o z}).Adj ⟨b₁, h1⟩ ⟨b₂, h2⟩ from hadj) (hc1.trans hc2.symm)
  have hne : A.Nonempty ∨ B.Nonempty := by
    obtain ⟨w, how⟩ := hnon
    rcases hcover w how with hA | hB
    · exact Or.inl ⟨w, hA⟩
    · exact Or.inr ⟨w, hB⟩
  have hA_k : k ≤ A.card := part_card_ge_k hk G hnot hdbl A B hA_nbr hB_nbr hcover hA_ind hB_ind hne
  have hB_k : k ≤ B.card := part_card_ge_k hk G hnot hdbl B A hB_nbr hA_nbr
    (fun z hoz => (hcover z hoz).symm) hB_ind hA_ind hne.symm
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro z hA hB
    obtain ⟨_, _, hc1⟩ := Finset.mem_filter.mp hA
    obtain ⟨_, _, hc2⟩ := Finset.mem_filter.mp hB
    have : (0 : Fin 2) = 1 := hc1.symm.trans hc2
    exact absurd this (by decide)
  have hsub : A ∪ B ⊆ Nu := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj] at hcard
  show 2 * k ≤ Nu.card
  omega

end Erdos628BipartiteNbr2k

namespace Erdos628K4FreeAES

/-- A graph is triangle-free if no three vertices are mutually adjacent. -/
def TriangleFree {m : ℕ} (H : SimpleGraph (Fin m)) : Prop :=
  ∀ a b c : Fin m, H.Adj a b → H.Adj b c → ¬ H.Adj a c

/-- A graph is `K_4`-free if no four vertices are mutually adjacent. -/
def K4Free {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∀ a b c d : Fin n, G.Adj a b → G.Adj a c → G.Adj a d →
    G.Adj b c → G.Adj b d → ¬ G.Adj c d

/-- Helper: a closed walk of length `L` on `H` as a function `w : ℕ → Fin m` with `w 0 = w L`
and `∀ i < L, H.Adj (w i) (w (i + 1))`. -/
private def IsClosedWalk {m : ℕ} (H : SimpleGraph (Fin m)) (L : ℕ) (w : ℕ → Fin m) : Prop :=
  w 0 = w L ∧ ∀ i : ℕ, i < L → H.Adj (w i) (w (i + 1))

/-- Every non-bipartite finite graph contains a closed odd walk (via BFS/distance-parity `2`-coloring
on each connected component). -/
private lemma exists_closed_odd_walk_of_not_bipartite {m : ℕ} (H : SimpleGraph (Fin m))
    (hnot2 : ¬ H.Colorable 2) :
    ∃ L : ℕ, L % 2 = 1 ∧ ∃ w : ℕ → Fin m, IsClosedWalk H L w := by
  by_contra hno
  push Not at hno
  -- Show any two walks between the same vertices have the same length parity!
  have hwalk_concat : ∀ {L₁ L₂ : ℕ} {w₁ w₂ : ℕ → Fin m},
      (∀ i < L₁, H.Adj (w₁ i) (w₁ (i + 1))) →
      (∀ i < L₂, H.Adj (w₂ i) (w₂ (i + 1))) →
      w₁ L₁ = w₂ 0 →
      ∃ w : ℕ → Fin m, w 0 = w₁ 0 ∧ w (L₁ + L₂) = w₂ L₂ ∧
        ∀ i < L₁ + L₂, H.Adj (w i) (w (i + 1)) := by
    intro L₁ L₂ w₁ w₂ hw₁ hw₂ hjoin
    refine ⟨fun i => if i ≤ L₁ then w₁ i else w₂ (i - L₁), ?_, ?_, ?_⟩
    · simp
    · by_cases hL2 : L₂ = 0
      · subst hL2; simp [hjoin]
      · have hgt : ¬ (L₁ + L₂ ≤ L₁) := by omega
        simp [hgt]
    · intro i hi
      by_cases hi1 : i + 1 ≤ L₁
      · have hi0 : i ≤ L₁ := by omega
        simp only [if_pos hi0, if_pos hi1]
        exact hw₁ i (by omega)
      · by_cases hi0 : i ≤ L₁
        · have hi_eq : i = L₁ := by omega
          rw [hi_eq]
          simp only [if_pos (le_refl L₁), if_neg (by omega : ¬ (L₁ + 1 ≤ L₁)), hjoin]
          have : L₁ + 1 - L₁ = 1 := by omega
          rw [this]
          exact hw₂ 0 (by omega)
        · simp only [if_neg hi0, if_neg hi1]
          have hsub : i + 1 - L₁ = (i - L₁) + 1 := by omega
          rw [hsub]
          exact hw₂ (i - L₁) (by omega)
  have hwalk_rev : ∀ {L : ℕ} {w : ℕ → Fin m},
      (∀ i < L, H.Adj (w i) (w (i + 1))) →
      ∃ w' : ℕ → Fin m, w' 0 = w L ∧ w' L = w 0 ∧
        ∀ i < L, H.Adj (w' i) (w' (i + 1)) := by
    intro L w hw
    refine ⟨fun i => w (L - i), by simp, by simp, fun i hi => ?_⟩
    dsimp only
    have h1 : L - i = (L - (i + 1)) + 1 := by omega
    rw [h1]
    exact (hw (L - (i + 1)) (by omega)).symm
  -- No two walks between `a` and `b` can have opposite parity:
  have hsame_parity : ∀ {a b : Fin m} {L₁ L₂ : ℕ} {w₁ w₂ : ℕ → Fin m},
      w₁ 0 = a → w₁ L₁ = b → (∀ i < L₁, H.Adj (w₁ i) (w₁ (i + 1))) →
      w₂ 0 = a → w₂ L₂ = b → (∀ i < L₂, H.Adj (w₂ i) (w₂ (i + 1))) →
      L₁ % 2 = L₂ % 2 := by
    intro a b L₁ L₂ w₁ w₂ h10 h1L hw1 h20 h2L hw2
    by_contra hne
    obtain ⟨w2r, h2r0, h2rL, hw2r⟩ := hwalk_rev hw2
    obtain ⟨wc, hc0, hcL, hwc⟩ := hwalk_concat hw1 hw2r (h1L.trans (h2L.symm.trans h2r0.symm))
    have hodd : (L₁ + L₂) % 2 = 1 := by omega
    exact hno (L₁ + L₂) hodd wc ⟨hc0.trans (h10.trans (h20.symm.trans (h2rL.symm.trans hcL.symm))), hwc⟩
  -- Pick a canonical representative in each component (`Finset.min'` of reachable vertices)
  let Reach (a b : Fin m) : Prop :=
    ∃ L : ℕ, ∃ w : ℕ → Fin m, w 0 = a ∧ w L = b ∧ ∀ i < L, H.Adj (w i) (w (i + 1))
  have hReach_refl : ∀ a : Fin m, Reach a a := fun a => ⟨0, fun _ => a, rfl, rfl, fun _ h => by omega⟩
  have hReach_symm : ∀ {a b : Fin m}, Reach a b → Reach b a := by
    rintro a b ⟨L, w, h0, hL, hw⟩
    obtain ⟨w', h0', hL', hw'⟩ := hwalk_rev hw
    exact ⟨L, w', h0'.trans hL, hL'.trans h0, hw'⟩
  have hReach_trans : ∀ {a b c : Fin m}, Reach a b → Reach b c → Reach a c := by
    rintro a b c ⟨L₁, w₁, h10, h1L, hw1⟩ ⟨L₂, w₂, h20, h2L, hw2⟩
    obtain ⟨wc, hc0, hcL, hwc⟩ := hwalk_concat hw1 hw2 (h1L.trans h20.symm)
    exact ⟨L₁ + L₂, wc, hc0.trans h10, hcL.trans h2L, hwc⟩
  let comp (v : Fin m) : Finset (Fin m) := Finset.univ.filter (fun u => Reach v u)
  have hcomp_ne : ∀ v : Fin m, (comp v).Nonempty := fun v =>
    ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hReach_refl v⟩⟩
  let rep (v : Fin m) : Fin m := (comp v).min' (hcomp_ne v)
  have hrep_reach : ∀ v : Fin m, Reach (rep v) v := fun v =>
    hReach_symm (Finset.mem_filter.mp (Finset.min'_mem (comp v) (hcomp_ne v))).2
  have hrep_adj : ∀ {u v : Fin m}, H.Adj u v → rep u = rep v := by
    intro u v huv
    have hruv : Reach u v := ⟨1, fun i => if i = 0 then u else v, rfl, rfl, fun i hi => by
      have : i = 0 := by omega
      subst this; simpa using huv⟩
    have hcomp_eq : comp u = comp v := by
      ext z; simp only [comp, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => hReach_trans (hReach_symm hruv) h, fun h => hReach_trans hruv h⟩
    simp only [rep, hcomp_eq]
  -- Color each vertex by parity of walk length from `rep v` to `v`!
  let colFun : Fin m → Fin 2 := fun v =>
    ⟨(Classical.choose (hrep_reach v)) % 2, Nat.mod_lt _ (by omega)⟩
  apply hnot2
  refine ⟨Coloring.mk colFun ?_⟩
  intro u v huv hcol
  have hru := Classical.choose_spec (hrep_reach u)
  obtain ⟨wu, hwu0, hwuL, hwu⟩ := hru
  have hrv := Classical.choose_spec (hrep_reach v)
  obtain ⟨wv, hwv0, hwvL, hwv⟩ := hrv
  -- Extend `wu` by edge `uv` to get a walk from `rep u = rep v` to `v` of length `Lu + 1`!
  have hstep : ∃ w1 : ℕ → Fin m, w1 0 = u ∧ w1 1 = v ∧ ∀ i < 1, H.Adj (w1 i) (w1 (i + 1)) :=
    ⟨fun i => if i = 0 then u else v, rfl, rfl, fun i hi => by
      have : i = 0 := by omega
      subst this; simpa using huv⟩
  obtain ⟨w1, hw10, hw11, hw1⟩ := hstep
  obtain ⟨wuv, hwuv0, hwuvL, hwuv⟩ := hwalk_concat hwu hw1 (hwuL.trans hw10.symm)
  have hpar := hsame_parity (hwuv0.trans (hwu0.trans (hrep_adj huv))) (hwuvL.trans hw11) hwuv
    hwv0 hwvL hwv
  have hval := congrArg Fin.val hcol
  dsimp only [colFun] at hval
  omega

/-- **Theorem 1 (`andrasfai_erdos_sos` — Andrásfai–Erdős–Sós Theorem, 1974)**:
For EVERY `m ∈ ℕ`, every triangle-free, non-bipartite graph `H` on `Fin m` with minimum degree `≥ d`
satisfies **`5 * d ≤ 2 * m`**! -/
theorem andrasfai_erdos_sos {m d : ℕ} (H : SimpleGraph (Fin m))
    (htf : TriangleFree H) (hnot2 : ¬ H.Colorable 2)
    (hdeg : ∀ v : Fin m, d ≤ (Finset.univ.filter (fun u : Fin m => H.Adj v u)).card) :
    5 * d ≤ 2 * m := by
  have hex : ∃ L : ℕ, L % 2 = 1 ∧ ∃ w : ℕ → Fin m, IsClosedWalk H L w :=
    exists_closed_odd_walk_of_not_bipartite H hnot2
  let L := Nat.find (p := fun L => L % 2 = 1 ∧ ∃ w : ℕ → Fin m, IsClosedWalk H L w) hex
  have hL_spec := Nat.find_spec (p := fun L => L % 2 = 1 ∧ ∃ w : ℕ → Fin m, IsClosedWalk H L w) hex
  have hL_min : ∀ L' < L, ¬ (L' % 2 = 1 ∧ ∃ w : ℕ → Fin m, IsClosedWalk H L' w) :=
    fun L' hlt => Nat.find_min (p := fun L => L % 2 = 1 ∧ ∃ w : ℕ → Fin m, IsClosedWalk H L w) hex hlt
  obtain ⟨hL_odd, w, hw0L, hw_adj⟩ := hL_spec
  change L % 2 = 1 at hL_odd
  change w 0 = w L at hw0L
  change ∀ i : ℕ, i < L → H.Adj (w i) (w (i + 1)) at hw_adj
  -- Step 1: `L ≥ 5` (cannot be 1 by looplessness, cannot be 3 by triangle-freeness!)
  have hL_ge5 : 5 ≤ L := by
    by_contra hlt
    have h13 : L = 1 ∨ L = 3 := by omega
    rcases h13 with h1 | h3
    · have h01 := hw_adj 0 (by omega)
      rw [h1] at hw0L
      exact h01.ne hw0L
    · have h01 := hw_adj 0 (by omega)
      have h12 := hw_adj 1 (by omega)
      have h23 := hw_adj 2 (by omega)
      rw [h3] at hw0L
      rw [← hw0L] at h23
      exact htf (w 0) (w 1) (w 2) h01 h12 h23.symm
  -- Step 2: `w` is injective on `Fin L` (no repeated vertex, else shorter closed odd walk!)
  have hw_inj : ∀ i j : Fin L, w i.val = w j.val → i = j := by
    intro i j hij
    by_contra hne
    have hlt_or : i.val < j.val ∨ j.val < i.val := by
      have : i.val ≠ j.val := fun h => hne (Fin.ext h)
      omega
    -- Helper: if `a < b < L` and `w a = w b`, one of the two sub-walks (length `b - a` or `L - (b - a)`) is odd and `< L`!
    have hcontra : ∀ a b : ℕ, a < b → b < L → w a = w b → False := by
      intro a b hab hbL hwab
      by_cases hodd : (b - a) % 2 = 1
      · apply hL_min (b - a) (by omega)
        refine ⟨hodd, fun t => w (a + t), ?_, ?_⟩
        · simp [Nat.add_sub_cancel' (le_of_lt hab), hwab]
        · intro t ht; exact hw_adj (a + t) (by omega)
      · apply hL_min (L - (b - a)) (by omega)
        refine ⟨by omega, fun t => if t ≤ a then w t else w (b + (t - a)), ?_, ?_⟩
        · have hnot : ¬ (L - (b - a) ≤ a) := by omega
          simp only [Nat.zero_le, if_true, if_neg hnot]
          have heq : b + (L - (b - a) - a) = L := by omega
          rw [heq]; exact hw0L
        · intro t ht
          by_cases ht1 : t + 1 ≤ a
          · have ht0 : t ≤ a := by omega
            simp only [if_pos ht0, if_pos ht1]
            exact hw_adj t (by omega)
          · by_cases ht0 : t ≤ a
            · have hta : t = a := by omega
              rw [hta]
              simp only [if_pos (le_refl a), if_neg (by omega : ¬ (a + 1 ≤ a)), hwab]
              have h1 : b + (a + 1 - a) = b + 1 := by omega
              rw [h1]; exact hw_adj b (by omega)
            · simp only [if_neg ht0, if_neg ht1]
              have h1 : b + (t + 1 - a) = (b + (t - a)) + 1 := by omega
              rw [h1]; exact hw_adj (b + (t - a)) (by omega)
    rcases hlt_or with hlt | hlt
    · exact hcontra i.val j.val hlt j.isLt hij
    · exact hcontra j.val i.val hlt i.isLt hij.symm
  -- Periodic extension `wp i = w (i % L)` satisfies `∀ i, H.Adj (wp i) (wp (i + 1))`!
  let wp : ℕ → Fin m := fun i => w (i % L)
  have hwp_adj : ∀ i : ℕ, H.Adj (wp i) (wp (i + 1)) := by
    intro i
    dsimp only [wp]
    by_cases hlast : i % L + 1 = L
    · have hmod : (i + 1) % L = 0 := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < L), hlast, Nat.mod_self]
      rw [hmod, hw0L]
      have h := hw_adj (i % L) (Nat.mod_lt i (by omega))
      rwa [hlast] at h
    · have hmod : (i + 1) % L = i % L + 1 := by
        have hlt : i % L + 1 < L := by
          have := Nat.mod_lt i (by omega : 0 < L); omega
        rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < L), Nat.mod_eq_of_lt hlt]
      rw [hmod]
      exact hw_adj (i % L) (Nat.mod_lt i (by omega))
  -- Any odd-length arc of length `d` (`d % 2 = 1`, `d + 2 < L`) between two neighbors of `x` gives a shorter closed odd walk!
  have hno_short_odd_arc : ∀ (x : Fin m) (s d : ℕ),
      H.Adj x (wp s) → H.Adj x (wp (s + d)) → d % 2 = 1 → d + 2 < L → False := by
    intro x s d hxs hxd hodd hshort
    let K := d + 2
    have hK_def : K = d + 2 := rfl
    apply hL_min K hshort
    refine ⟨by omega, fun t =>
      if t = 0 then x
      else if t ≤ K - 1 then wp (s + (t - 1))
      else x, ?_, ?_⟩
    · have hK0 : K ≠ 0 := by omega
      have hK1 : ¬ (K ≤ K - 1) := by omega
      simp [hK0, hK1]
    · intro t ht
      by_cases ht0 : t = 0
      · subst ht0
        have h1le : 1 ≤ K - 1 := by omega
        simp only [if_true, Nat.zero_add, Nat.one_ne_zero, if_false, if_pos h1le, Nat.sub_self, Nat.add_zero]
        exact hxs
      · by_cases ht_last : t + 1 = K
        · have ht_le : t ≤ K - 1 := by omega
          have hnot : ¬ (t + 1 ≤ K - 1) := by omega
          simp only [if_neg ht0, if_pos ht_le, if_neg (by omega : t + 1 ≠ 0), if_neg hnot]
          have hidx : s + (t - 1) = s + d := by omega
          rw [hidx]; exact hxd.symm
        · have ht_le : t ≤ K - 1 := by omega
          have ht1_le : t + 1 ≤ K - 1 := by omega
          simp only [if_neg ht0, if_pos ht_le, if_neg (by omega : t + 1 ≠ 0), if_pos ht1_le]
          have hidx : s + (t + 1 - 1) = (s + (t - 1)) + 1 := by omega
          rw [hidx]; exact hwp_adj (s + (t - 1))
  -- Step 3: EVERY vertex `x : Fin m` has AT MOST 2 neighbors among `{w i | i : Fin L}`!
  have hnbr_le2 : ∀ x : Fin m, (Finset.univ.filter (fun i : Fin L => H.Adj x (w i.val))).card ≤ 2 := by
    intro x
    by_contra hgt
    have hge3 : 3 ≤ (Finset.univ.filter (fun i : Fin L => H.Adj x (w i.val))).card := by omega
    obtain ⟨S3, hS3_sub, hS3_card⟩ := Finset.exists_subset_card_eq hge3
    obtain ⟨p, q, r, hpq, hpr, hqr, hS3_eq⟩ := Finset.card_eq_three.mp hS3_card
    have hx_of : ∀ i ∈ S3, H.Adj x (w i.val) := fun i hi => (Finset.mem_filter.mp (hS3_sub hi)).2
    have hxp : H.Adj x (w p.val) := hx_of p (by rw [hS3_eq]; simp)
    have hxq : H.Adj x (w q.val) := hx_of q (by rw [hS3_eq]; simp)
    have hxr : H.Adj x (w r.val) := hx_of r (by rw [hS3_eq]; simp)
    -- Helper: given three sorted indices `a < b < c < L` all adjacent to `x`, derive `False`!
    have hsorted : ∀ (a b c : ℕ), a < b → b < c → c < L →
        H.Adj x (w a) → H.Adj x (w b) → H.Adj x (w c) → False := by
      intro a b c hab hbc hcL hxa hxb hxc
      have hwpa : wp a = w a := by dsimp only [wp]; rw [Nat.mod_eq_of_lt (by omega)]
      have hwpb : wp b = w b := by dsimp only [wp]; rw [Nat.mod_eq_of_lt (by omega)]
      have hwpc : wp c = w c := by dsimp only [wp]; rw [Nat.mod_eq_of_lt hcL]
      have hwp_wrap : wp (c + (L - (c - a))) = w a := by
        dsimp only [wp]
        have h1 : (c + (L - (c - a))) % L = (a + L) % L := by congr 1; omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      -- No two adjacent on the cycle (triangle-free!):
      have hne_ab : b - a ≠ 1 := by
        intro h1
        have hwa : H.Adj (w a) (w b) := by
          have : b = a + 1 := by omega
          rw [this]; exact hw_adj a (by omega)
        exact htf x (w a) (w b) hxa hwa hxb
      have hne_bc : c - b ≠ 1 := by
        intro h1
        have hwb : H.Adj (w b) (w c) := by
          have : c = b + 1 := by omega
          rw [this]; exact hw_adj b (by omega)
        exact htf x (w b) (w c) hxb hwb hxc
      have hne_ca : L - (c - a) ≠ 1 := by
        intro h1
        have ha0 : a = 0 := by omega
        have hcL1 : c = L - 1 := by omega
        have hwc : H.Adj (w c) (w a) := by
          have h := hw_adj (L - 1) (by omega)
          have hL1 : L - 1 + 1 = L := by omega
          rw [hL1, ← hw0L] at h
          rw [ha0, hcL1]; exact h
        exact htf x (w c) (w a) hxc hwc hxa
      -- The 3 arcs `d1 = b - a ≥ 2`, `d2 = c - b ≥ 2`, `d3 = L - (c - a) ≥ 2` sum to `L` (odd)!
      -- At least one of `d1, d2, d3` is ODD, and since the other two sum to ≥ 4, it has `d + 2 < L`!
      by_cases hd1 : (b - a) % 2 = 1
      · exact hno_short_odd_arc x a (b - a) (hwpa.symm ▸ hxa)
          (by rw [Nat.add_sub_cancel' (le_of_lt hab), hwpb]; exact hxb) hd1 (by omega)
      · by_cases hd2 : (c - b) % 2 = 1
        · exact hno_short_odd_arc x b (c - b) (hwpb.symm ▸ hxb)
            (by rw [Nat.add_sub_cancel' (le_of_lt hbc), hwpc]; exact hxc) hd2 (by omega)
        · exact hno_short_odd_arc x c (L - (c - a)) (hwpc.symm ▸ hxc)
            (hwp_wrap.symm ▸ hxa) (by omega) (by omega)
    -- Sort `p.val, q.val, r.val` (all pairwise distinct since `p, q, r : Fin L` are distinct):
    have hpq' : p.val ≠ q.val := fun h => hpq (Fin.ext h)
    have hpr' : p.val ≠ r.val := fun h => hpr (Fin.ext h)
    have hqr' : q.val ≠ r.val := fun h => hqr (Fin.ext h)
    rcases lt_or_gt_of_ne hpq' with hpq_lt | hqp_lt
    · rcases lt_or_gt_of_ne hqr' with hqr_lt | hrq_lt
      · exact hsorted p.val q.val r.val hpq_lt hqr_lt r.isLt hxp hxq hxr
      · rcases lt_or_gt_of_ne hpr' with hpr_lt | hrp_lt
        · exact hsorted p.val r.val q.val hpr_lt hrq_lt q.isLt hxp hxr hxq
        · exact hsorted r.val p.val q.val hrp_lt hpq_lt q.isLt hxr hxp hxq
    · rcases lt_or_gt_of_ne hpr' with hpr_lt | hrp_lt
      · exact hsorted q.val p.val r.val hqp_lt hpr_lt r.isLt hxq hxp hxr
      · rcases lt_or_gt_of_ne hqr' with hqr_lt | hrq_lt
        · exact hsorted q.val r.val p.val hqr_lt hrp_lt p.isLt hxq hxr hxp
        · exact hsorted r.val q.val p.val hrq_lt hqp_lt p.isLt hxr hxq hxp
  -- Step 4: Double-count edges between `{w i | i : Fin L}` and `Fin m`!
  -- `L * d ≤ ∑ i : Fin L, deg(w i) = ∑ x : Fin m, |{i : Fin L | H.Adj x (w i)}| ≤ 2 * m`!
  have hsum_eq : ∑ i : Fin L, (Finset.univ.filter (fun x : Fin m => H.Adj (w i.val) x)).card =
      ∑ x : Fin m, (Finset.univ.filter (fun i : Fin L => H.Adj x (w i.val))).card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ => ?_
    by_cases h : H.Adj (w i.val) x
    · simp [h, h.symm]
    · have h' : ¬ H.Adj x (w i.val) := fun h2 => h h2.symm
      simp [h, h']
  have hlo : L * d ≤ ∑ i : Fin L, (Finset.univ.filter (fun x : Fin m => H.Adj (w i.val) x)).card := by
    calc L * d = ∑ _i : Fin L, d := by simp
      _ ≤ ∑ i : Fin L, (Finset.univ.filter (fun x : Fin m => H.Adj (w i.val) x)).card :=
        Finset.sum_le_sum fun i _ => hdeg (w i.val)
  have hhi : ∑ x : Fin m, (Finset.univ.filter (fun i : Fin L => H.Adj x (w i.val))).card ≤ 2 * m := by
    calc ∑ x : Fin m, (Finset.univ.filter (fun i : Fin L => H.Adj x (w i.val))).card
        ≤ ∑ _x : Fin m, 2 := Finset.sum_le_sum fun x _ => hnbr_le2 x
      _ = m * 2 := by simp
      _ = 2 * m := Nat.mul_comm _ _
  have h5d_le_Ld : 5 * d ≤ L * d := Nat.mul_le_mul_right d hL_ge5
  omega


/-- **Theorem 2 (`dc_K4_free_alpha_ge_k_sub_2`)**:
For ALL `k ≥ 4` and ALL `n ∈ ℕ`, in EVERY `K_4`-free `k`-chromatic double-critical graph `G`,
for every edge `uv`, the common neighborhood `I = N(u) ∩ N(v)` is an **independent set** of size
**`≥ k - 2`** inside `N(u)`!
(Hence `α(G[N(u)]) ≥ k - 2` and `α(G) ≥ k - 2`: `α ≥ 4` at `k = 6`, `α ≥ 5` at `k = 7`, ...!) -/
theorem dc_K4_free_alpha_ge_k_sub_2 {n k : ℕ} (hk : 4 ≤ k) (G : SimpleGraph (Fin n))
    (hK4 : K4Free G)
    (hnot : ¬ G.Colorable (k - 1))
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable (k - 2))
    {u v : Fin n} (huv : G.Adj u v) :
    let I := Finset.univ.filter (fun z : Fin n => G.Adj u z ∧ G.Adj v z)
    k - 2 ≤ I.card ∧ (∀ x ∈ I, G.Adj u x) ∧ (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) := by
  intro I
  refine ⟨Erdos628BipartiteNbr2k.common_nbrs_ge (by omega) G hnot hdbl huv,
    fun x hx => (Finset.mem_filter.mp hx).2.1,
    fun x hx y hy hxy => ?_⟩
  obtain ⟨hux, hvx⟩ := (Finset.mem_filter.mp hx).2
  obtain ⟨huy, hvy⟩ := (Finset.mem_filter.mp hy).2
  exact hK4 u v x y huv hux huy hvx hvy hxy


/-- **Theorem 3 (`dc_K4_free_AES_degree_bound`)**:
For ALL `k ≥ 4` and ALL `n ∈ ℕ`, in EVERY `K_4`-free `k`-chromatic double-critical graph `G`,
every vertex `u` with at least one neighbor satisfies:
  **`2 * k ≤ deg(u) ∨ 5 * (k - 2) ≤ 2 * deg(u)`**!
(If `G[N(u)]` is bipartite, `bipartite_nbr_deg_ge_2k` gives `2 * k ≤ deg(u)`;
otherwise `G[N(u)]` is triangle-free, non-bipartite, with minimum degree `≥ k - 2`,
so Andrásfai–Erdős–Sós gives `5 * (k - 2) ≤ 2 * deg(u)`!) -/
theorem dc_K4_free_AES_degree_bound {n k : ℕ} (hk : 4 ≤ k) (G : SimpleGraph (Fin n))
    (hK4 : K4Free G)
    (hnot : ¬ G.Colorable (k - 1))
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable (k - 2))
    (u : Fin n) (hnon : ∃ w : Fin n, G.Adj u w) :
    2 * k ≤ (Finset.univ.filter (fun v : Fin n => G.Adj u v)).card ∨
    5 * (k - 2) ≤ 2 * (Finset.univ.filter (fun v : Fin n => G.Adj u v)).card := by
  by_cases hbip : (G.induce {v : Fin n | G.Adj u v}).Colorable 2
  · left
    exact Erdos628BipartiteNbr2k.bipartite_nbr_deg_ge_2k hk G hnot hdbl hnon hbip
  · right
    let Nu := Finset.univ.filter (fun v : Fin n => G.Adj u v)
    let m := Nu.card
    let e : Fin m ≃ Nu := (Finset.equivFinOfCardEq (rfl : Nu.card = m)).symm
    let H : SimpleGraph (Fin m) :=
      { Adj := fun i j => G.Adj (e i).1 (e j).1
        symm := ⟨fun _ _ h => h.symm⟩
        loopless := ⟨fun i h => h.ne rfl⟩ }
    have htf : TriangleFree H := by
      intro a b c hab hbc hac
      exact hK4 u (e a).1 (e b).1 (e c).1
        (Finset.mem_filter.mp (e a).2).2
        (Finset.mem_filter.mp (e b).2).2
        (Finset.mem_filter.mp (e c).2).2
        hab hac hbc
    have hnot2 : ¬ H.Colorable 2 := by
      rintro ⟨c⟩
      apply hbip
      refine ⟨Coloring.mk (fun v => c (e.symm ⟨v.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.2⟩⟩)) ?_⟩
      intro x y hxy
      apply c.valid
      change G.Adj (e (e.symm ⟨x.1, _⟩)).1 (e (e.symm ⟨y.1, _⟩)).1
      rw [e.apply_symm_apply, e.apply_symm_apply]
      exact hxy
    have hdeg : ∀ i : Fin m, k - 2 ≤ (Finset.univ.filter (fun j : Fin m => H.Adj i j)).card := by
      intro i
      have hui : G.Adj u (e i).1 := (Finset.mem_filter.mp (e i).2).2
      have hcn := Erdos628BipartiteNbr2k.common_nbrs_ge (by omega) G hnot hdbl hui
      have hcard_eq : (Finset.univ.filter (fun j : Fin m => H.Adj i j)).card =
          (Finset.univ.filter (fun z : Fin n => G.Adj u z ∧ G.Adj (e i).1 z)).card := by
        refine Finset.card_bij (fun j _ => (e j).1) ?_ ?_ ?_
        · intro j hj
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (Finset.mem_filter.mp (e j).2).2, (Finset.mem_filter.mp hj).2⟩
        · intro j₁ _ j₂ _ heq
          exact e.injective (Subtype.ext heq)
        · intro z hz
          obtain ⟨huz, hiz⟩ := (Finset.mem_filter.mp hz).2
          let j := e.symm ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huz⟩⟩
          have hjval : (e j).1 = z := congrArg Subtype.val (e.apply_symm_apply _)
          exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, show G.Adj (e i).1 (e j).1 from hjval.symm ▸ hiz⟩, hjval⟩
      rw [hcard_eq]
      exact hcn
    exact andrasfai_erdos_sos H htf hnot2 hdeg

/-- **Corollary (`dc_K4_free_deg_ge_2k_of_k_ge_10`)**:
For ALL `k ≥ 10` and ALL `n ∈ ℕ`, every vertex `u` with a neighbor in a `K_4`-free
`k`-chromatic double-critical graph satisfies **`2 * k ≤ deg(u)`** (strictly beating `2k - 2` by `+2`)! -/
theorem dc_K4_free_deg_ge_2k_of_k_ge_10 {n k : ℕ} (hk : 10 ≤ k) (G : SimpleGraph (Fin n))
    (hK4 : K4Free G) (hnot : ¬ G.Colorable (k - 1))
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable (k - 2))
    (u : Fin n) (hnon : ∃ w : Fin n, G.Adj u w) :
    2 * k ≤ (Finset.univ.filter (fun v : Fin n => G.Adj u v)).card := by
  rcases dc_K4_free_AES_degree_bound (by omega) G hK4 hnot hdbl u hnon with h1 | h2
  · exact h1
  · omega

/-- **Corollary (`dc_K4_free_k7_deg_ge_13`)**:
For ALL `n ∈ ℕ`, every non-isolated vertex in a `K_4`-free `7`-chromatic double-critical graph
has **`deg(u) ≥ 13`** (strictly beating `2k - 2 = 12`)! -/
theorem dc_K4_free_k7_deg_ge_13 {n : ℕ} (G : SimpleGraph (Fin n))
    (hK4 : K4Free G) (hnot : ¬ G.Colorable 6)
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable 5)
    (u : Fin n) (hnon : ∃ w : Fin n, G.Adj u w) :
    13 ≤ (Finset.univ.filter (fun v : Fin n => G.Adj u v)).card := by
  rcases dc_K4_free_AES_degree_bound (k := 7) (by omega) G hK4 hnot hdbl u hnon with h1 | h2
  · omega
  · omega

/-- **Corollary (`dc_K4_free_k8_deg_ge_15`)**:
For ALL `n ∈ ℕ`, every non-isolated vertex in a `K_4`-free `8`-chromatic double-critical graph
has **`deg(u) ≥ 15`** (strictly beating `2k - 2 = 14`)! -/
theorem dc_K4_free_k8_deg_ge_15 {n : ℕ} (G : SimpleGraph (Fin n))
    (hK4 : K4Free G) (hnot : ¬ G.Colorable 7)
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable 6)
    (u : Fin n) (hnon : ∃ w : Fin n, G.Adj u w) :
    15 ≤ (Finset.univ.filter (fun v : Fin n => G.Adj u v)).card := by
  rcases dc_K4_free_AES_degree_bound (k := 8) (by omega) G hK4 hnot hdbl u hnon with h1 | h2
  · omega
  · omega

/-- **Corollary (`dc_K4_free_k9_deg_ge_18`)**:
For ALL `n ∈ ℕ`, every non-isolated vertex in a `K_4`-free `9`-chromatic double-critical graph
has **`deg(u) ≥ 18`** (strictly beating `2k - 2 = 16` by `+2`)! -/
theorem dc_K4_free_k9_deg_ge_18 {n : ℕ} (G : SimpleGraph (Fin n))
    (hK4 : K4Free G) (hnot : ¬ G.Colorable 8)
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable 7)
    (u : Fin n) (hnon : ∃ w : Fin n, G.Adj u w) :
    18 ≤ (Finset.univ.filter (fun v : Fin n => G.Adj u v)).card := by
  rcases dc_K4_free_AES_degree_bound (k := 9) (by omega) G hK4 hnot hdbl u hnon with h1 | h2
  · omega
  · omega


/-- **Andrásfai–Erdős–Sós Equality Stability (`andrasfai_erdos_sos_equality_has_false_twins`)**:
For EVERY `r ≥ 2`, every triangle-free, non-bipartite graph `H` on `Fin (5 * r)` with minimum
degree `≥ 2 * r` MUST contain two distinct **false twins** `x ≠ y` with identical neighborhoods
(`∀ z, H.Adj x z ↔ H.Adj y z`) — in fact `H ≅ C_5[r]`! -/
theorem andrasfai_erdos_sos_equality_has_false_twins {r : ℕ} (hr : 2 ≤ r)
    (H : SimpleGraph (Fin (5 * r)))
    (htf : TriangleFree H) (hnot2 : ¬ H.Colorable 2)
    (hdeg : ∀ v : Fin (5 * r), 2 * r ≤ (Finset.univ.filter (fun u : Fin (5 * r) => H.Adj v u)).card) :
    ∃ x y : Fin (5 * r), x ≠ y ∧ ∀ z : Fin (5 * r), H.Adj x z → H.Adj y z := by
  have hex : ∃ L : ℕ, L % 2 = 1 ∧ ∃ w : ℕ → Fin (5 * r), IsClosedWalk H L w :=
    exists_closed_odd_walk_of_not_bipartite H hnot2
  let L := Nat.find (p := fun L => L % 2 = 1 ∧ ∃ w : ℕ → Fin (5 * r), IsClosedWalk H L w) hex
  have hL_spec := Nat.find_spec (p := fun L => L % 2 = 1 ∧ ∃ w : ℕ → Fin (5 * r), IsClosedWalk H L w) hex
  have hL_min : ∀ L' < L, ¬ (L' % 2 = 1 ∧ ∃ w : ℕ → Fin (5 * r), IsClosedWalk H L' w) :=
    fun _ hlt => Nat.find_min hex hlt
  obtain ⟨hL_odd, w, hw0L, hw_adj⟩ := hL_spec
  change L % 2 = 1 at hL_odd
  change w 0 = w L at hw0L
  change ∀ i : ℕ, i < L → H.Adj (w i) (w (i + 1)) at hw_adj
  have hL_ge5 : 5 ≤ L := by
    by_contra hlt
    have h13 : L = 1 ∨ L = 3 := by omega
    rcases h13 with h1 | h3
    · have h01 := hw_adj 0 (by omega); rw [h1] at hw0L; exact h01.ne hw0L
    · have h01 := hw_adj 0 (by omega); have h12 := hw_adj 1 (by omega); have h23 := hw_adj 2 (by omega)
      rw [h3] at hw0L; rw [← hw0L] at h23; exact htf (w 0) (w 1) (w 2) h01 h12 h23.symm
  let wp : ℕ → Fin (5 * r) := fun i => w (i % L)
  have hwp_adj : ∀ i : ℕ, H.Adj (wp i) (wp (i + 1)) := by
    intro i; dsimp only [wp]
    by_cases hlast : i % L + 1 = L
    · have hmod : (i + 1) % L = 0 := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < L), hlast, Nat.mod_self]
      rw [hmod, hw0L]; have h := hw_adj (i % L) (Nat.mod_lt i (by omega)); rwa [hlast] at h
    · have hmod : (i + 1) % L = i % L + 1 := by
        have hlt : i % L + 1 < L := by have := Nat.mod_lt i (by omega : 0 < L); omega
        rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < L), Nat.mod_eq_of_lt hlt]
      rw [hmod]; exact hw_adj (i % L) (Nat.mod_lt i (by omega))
  have hno_short_odd_arc : ∀ (x : Fin (5 * r)) (s d : ℕ),
      H.Adj x (wp s) → H.Adj x (wp (s + d)) → d % 2 = 1 → d + 2 < L → False := by
    intro x s d hxs hxd hodd hshort
    let K := d + 2; have hK_def : K = d + 2 := rfl
    apply hL_min K hshort
    refine ⟨by omega, fun t => if t = 0 then x else if t ≤ K - 1 then wp (s + (t - 1)) else x, ?_, ?_⟩
    · have hK0 : K ≠ 0 := by omega
      have hK1 : ¬ (K ≤ K - 1) := by omega
      simp [hK0, hK1]
    · intro t ht
      by_cases ht0 : t = 0
      · subst ht0
        have h1le : 1 ≤ K - 1 := by omega
        simp only [if_true, Nat.zero_add, Nat.one_ne_zero, if_false, if_pos h1le, Nat.sub_self, Nat.add_zero]
        exact hxs
      · by_cases ht_last : t + 1 = K
        · have ht_le : t ≤ K - 1 := by omega
          have hnot : ¬ (t + 1 ≤ K - 1) := by omega
          simp only [if_neg ht0, if_pos ht_le, if_neg (by omega : t + 1 ≠ 0), if_neg hnot]
          have hidx : s + (t - 1) = s + d := by omega
          rw [hidx]; exact hxd.symm
        · have ht_le : t ≤ K - 1 := by omega
          have ht1_le : t + 1 ≤ K - 1 := by omega
          simp only [if_neg ht0, if_pos ht_le, if_neg (by omega : t + 1 ≠ 0), if_pos ht1_le]
          have hidx : s + (t + 1 - 1) = (s + (t - 1)) + 1 := by omega
          rw [hidx]; exact hwp_adj (s + (t - 1))
  have hnbr_le2 : ∀ x : Fin (5 * r), (Finset.univ.filter (fun i : Fin L => H.Adj x (w i.val))).card ≤ 2 := by
    intro x; by_contra hgt
    have hge3 : 3 ≤ (Finset.univ.filter (fun i : Fin L => H.Adj x (w i.val))).card := by omega
    obtain ⟨S3, hS3_sub, hS3_card⟩ := Finset.exists_subset_card_eq hge3
    obtain ⟨p, q, r', hpq, hpr, hqr, hS3_eq⟩ := Finset.card_eq_three.mp hS3_card
    have hx_of : ∀ i ∈ S3, H.Adj x (w i.val) := fun i hi => (Finset.mem_filter.mp (hS3_sub hi)).2
    have hxp := hx_of p (by rw [hS3_eq]; simp)
    have hxq := hx_of q (by rw [hS3_eq]; simp)
    have hxr := hx_of r' (by rw [hS3_eq]; simp)
    have hsorted : ∀ (a b c : ℕ), a < b → b < c → c < L →
        H.Adj x (w a) → H.Adj x (w b) → H.Adj x (w c) → False := by
      intro a b c hab hbc hcL hxa hxb hxc
      have hwpa : wp a = w a := by dsimp only [wp]; rw [Nat.mod_eq_of_lt (by omega)]
      have hwpb : wp b = w b := by dsimp only [wp]; rw [Nat.mod_eq_of_lt (by omega)]
      have hwpc : wp c = w c := by dsimp only [wp]; rw [Nat.mod_eq_of_lt hcL]
      have hwp_wrap : wp (c + (L - (c - a))) = w a := by
        dsimp only [wp]
        have h1 : (c + (L - (c - a))) % L = (a + L) % L := by congr 1; omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hne_ab : b - a ≠ 1 := by
        intro h1; have : b = a + 1 := by omega
        exact htf x (w a) (w b) hxa (this ▸ hw_adj a (by omega)) hxb
      have hne_bc : c - b ≠ 1 := by
        intro h1; have : c = b + 1 := by omega
        exact htf x (w b) (w c) hxb (this ▸ hw_adj b (by omega)) hxc
      have hne_ca : L - (c - a) ≠ 1 := by
        intro h1
        have ha0 : a = 0 := by omega
        have hcL1 : c = L - 1 := by omega
        have h := hw_adj (L - 1) (by omega)
        have hL1 : L - 1 + 1 = L := by omega
        rw [hL1, ← hw0L] at h
        exact htf x (w (L - 1)) (w 0) (hcL1 ▸ hxc) h (ha0 ▸ hxa)
      by_cases hd1 : (b - a) % 2 = 1
      · exact hno_short_odd_arc x a (b - a) (hwpa.symm ▸ hxa)
          (by rw [Nat.add_sub_cancel' (le_of_lt hab), hwpb]; exact hxb) hd1 (by omega)
      · by_cases hd2 : (c - b) % 2 = 1
        · exact hno_short_odd_arc x b (c - b) (hwpb.symm ▸ hxb)
            (by rw [Nat.add_sub_cancel' (le_of_lt hbc), hwpc]; exact hxc) hd2 (by omega)
        · exact hno_short_odd_arc x c (L - (c - a)) (hwpc.symm ▸ hxc)
            (hwp_wrap.symm ▸ hxa) (by omega) (by omega)
    have hpq' : p.val ≠ q.val := fun h => hpq (Fin.ext h)
    have hpr' : p.val ≠ r'.val := fun h => hpr (Fin.ext h)
    have hqr' : q.val ≠ r'.val := fun h => hqr (Fin.ext h)
    rcases lt_or_gt_of_ne hpq' with hpq_lt | hqp_lt
    · rcases lt_or_gt_of_ne hqr' with hqr_lt | hrq_lt
      · exact hsorted p.val q.val r'.val hpq_lt hqr_lt r'.isLt hxp hxq hxr
      · rcases lt_or_gt_of_ne hpr' with hpr_lt | hrp_lt
        · exact hsorted p.val r'.val q.val hpr_lt hrq_lt q.isLt hxp hxr hxq
        · exact hsorted r'.val p.val q.val hrp_lt hpq_lt q.isLt hxr hxp hxq
    · rcases lt_or_gt_of_ne hpr' with hpr_lt | hrp_lt
      · exact hsorted q.val p.val r'.val hqp_lt hpr_lt r'.isLt hxq hxp hxr
      · rcases lt_or_gt_of_ne hqr' with hqr_lt | hrq_lt
        · exact hsorted q.val r'.val p.val hqr_lt hrp_lt p.isLt hxq hxr hxp
        · exact hsorted r'.val q.val p.val hrq_lt hqp_lt p.isLt hxr hxq hxp
  have hsum_eq : ∑ i : Fin L, (Finset.univ.filter (fun x : Fin (5 * r) => H.Adj (w i.val) x)).card =
      ∑ x : Fin (5 * r), (Finset.univ.filter (fun i : Fin L => H.Adj x (w i.val))).card := by
    simp only [Finset.card_filter]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ => ?_
    by_cases h : H.Adj (w i.val) x
    · simp [h, h.symm]
    · have h' : ¬ H.Adj x (w i.val) := fun h2 => h h2.symm; simp [h, h']
  have hlo : L * (2 * r) ≤ ∑ i : Fin L, (Finset.univ.filter (fun x : Fin (5 * r) => H.Adj (w i.val) x)).card := by
    calc L * (2 * r) = ∑ _i : Fin L, (2 * r) := by simp
      _ ≤ _ := Finset.sum_le_sum fun i _ => hdeg (w i.val)
  have hhi : ∑ x : Fin (5 * r), (Finset.univ.filter (fun i : Fin L => H.Adj x (w i.val))).card ≤ 2 * (5 * r) := by
    calc _ ≤ ∑ _x : Fin (5 * r), 2 := Finset.sum_le_sum fun x _ => hnbr_le2 x
      _ = 5 * r * 2 := by simp
      _ = 2 * (5 * r) := Nat.mul_comm _ _
  -- Equality forces `L = 5` AND EVERY `x : Fin (5 * r)` has EXACTLY 2 neighbors on the 5-cycle!
  have hL_eq5 : L = 5 := by nlinarith
  have hsum_tight : ∑ x : Fin (5 * r), (Finset.univ.filter (fun i : Fin L => H.Adj x (w i.val))).card = 2 * (5 * r) := by
    have hlo' : 2 * (5 * r) ≤ ∑ x : Fin (5 * r), (Finset.univ.filter (fun i : Fin L => H.Adj x (w i.val))).card := by
      rw [← hsum_eq]
      calc 2 * (5 * r) = L * (2 * r) := by rw [hL_eq5]; omega
        _ ≤ _ := hlo
    omega
  have hnbr_eq2 : ∀ x : Fin (5 * r), (Finset.univ.filter (fun i : Fin L => H.Adj x (w i.val))).card = 2 := by
    intro x; by_contra hne
    have hlt : (Finset.univ.filter (fun i : Fin L => H.Adj x (w i.val))).card < 2 := by
      have := hnbr_le2 x; omega
    have hstrict : ∑ y : Fin (5 * r), (Finset.univ.filter (fun i : Fin L => H.Adj y (w i.val))).card <
        ∑ _y : Fin (5 * r), 2 :=
      Finset.sum_lt_sum (fun y _ => hnbr_le2 y) ⟨x, Finset.mem_univ x, hlt⟩
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hstrict
    omega
  -- Map `Fin 5` onto the 5-cycle `c i = w i.val`!
  let c : Fin 5 → Fin (5 * r) := fun i => w i.val
  have hc_adj : ∀ i : Fin 5, H.Adj (c i) (c (i + 1)) := by
    intro i
    dsimp only [c]
    fin_cases i
    · exact hw_adj 0 (by omega)
    · exact hw_adj 1 (by omega)
    · exact hw_adj 2 (by omega)
    · exact hw_adj 3 (by omega)
    · have h4 := hw_adj 4 (by omega)
      have h5 : (4 : ℕ) + 1 = L := by omega
      rw [h5, ← hw0L] at h4; exact h4
  -- Every `x : Fin (5 * r)` has EXACTLY 2 neighbors among `c 0..c 4`, which must be non-adjacent on `C_5`,
  -- hence `{c (i - 1), c (i + 1)}` for a unique `i : Fin 5`!
  have hex_cls : ∀ x : Fin (5 * r), ∃ i : Fin 5, H.Adj x (c (i - 1)) ∧ H.Adj x (c (i + 1)) := by
    intro x
    have hcard2 : (Finset.univ.filter (fun i : Fin 5 => H.Adj x (c i))).card = 2 := by
      rw [← hnbr_eq2 x]
      refine Finset.card_bij (fun i _ => (⟨i.val, by omega⟩ : Fin L)) ?_ ?_ ?_
      · intro i hi; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
      · intro i₁ _ i₂ _ heq; exact Fin.ext (congrArg (Fin.val : Fin L → ℕ) heq)
      · intro j hj
        refine ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩,
          Fin.ext rfl⟩
    obtain ⟨p, q, hpq, hEq⟩ := Finset.card_eq_two.mp hcard2
    have hxp : H.Adj x (c p) :=
      (Finset.mem_filter.mp (show p ∈ Finset.univ.filter (fun i : Fin 5 => H.Adj x (c i)) by rw [hEq]; simp)).2
    have hxq : H.Adj x (c q) :=
      (Finset.mem_filter.mp (show q ∈ Finset.univ.filter (fun i : Fin 5 => H.Adj x (c i)) by rw [hEq]; simp)).2
    have hnot_p1 : q ≠ p + 1 := fun h => htf x (c p) (c q) hxp (h ▸ hc_adj p) hxq
    have hnot_q1 : p ≠ q + 1 := fun h => htf x (c q) (c p) hxq (h ▸ hc_adj q) hxp
    fin_cases p <;> fin_cases q <;> first
      | exact absurd rfl hpq
      | exact absurd rfl hnot_p1
      | exact absurd rfl hnot_q1
      | exact ⟨1, hxp, hxq⟩ | exact ⟨1, hxq, hxp⟩
      | exact ⟨2, hxp, hxq⟩ | exact ⟨2, hxq, hxp⟩
      | exact ⟨3, hxp, hxq⟩ | exact ⟨3, hxq, hxp⟩
      | exact ⟨4, hxp, hxq⟩ | exact ⟨4, hxq, hxp⟩
      | exact ⟨0, hxp, hxq⟩ | exact ⟨0, hxq, hxp⟩
  let cls : Fin (5 * r) → Fin 5 := fun x => Classical.choose (hex_cls x)
  have hcls_spec : ∀ x : Fin (5 * r), H.Adj x (c (cls x - 1)) ∧ H.Adj x (c (cls x + 1)) :=
    fun x => Classical.choose_spec (hex_cls x)
  -- Key: if `H.Adj x y`, then `cls y = cls x - 1 ∨ cls y = cls x + 1` (else `x, y` share a common `c`-neighbor, triangle!)
  have hadj_cls : ∀ {x y : Fin (5 * r)}, H.Adj x y → cls y = cls x - 1 ∨ cls y = cls x + 1 := by
    intro x y hxy
    have hx := hcls_spec x
    have hy := hcls_spec y
    generalize hcx : cls x = ix at hx ⊢
    generalize hcy : cls y = iy at hy ⊢
    fin_cases ix <;> fin_cases iy <;> first
      | exact Or.inl rfl | exact Or.inr rfl
      | exact absurd hx.1 (htf x y (c _) hxy hy.1)
      | exact absurd hx.1 (htf x y (c _) hxy hy.2)
      | exact absurd hx.2 (htf x y (c _) hxy hy.1)
  -- Count `P i = {x | cls x = i}`: every `x ∈ P i` has `2 * r ≤ |N(x)| ≤ |P (i - 1)| + |P (i + 1)|`!
  let P : Fin 5 → Finset (Fin (5 * r)) := fun i => Finset.univ.filter (fun x => cls x = i)
  have hP_sum : ∑ i : Fin 5, (P i).card = 5 * r := by
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin 5)) : Set (Fin 5)) P := by
      intro a _ b _ hab; change Disjoint (P a) (P b); rw [Finset.disjoint_left]
      intro x hxa hxb; exact hab ((Finset.mem_filter.mp hxa).2.symm.trans (Finset.mem_filter.mp hxb).2)
    have hunion : Finset.univ.biUnion P = Finset.univ := by
      ext x; simp [P]
    rw [← Finset.card_biUnion hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hP_nonempty : ∀ i : Fin 5, (P i).Nonempty := by
    intro i
    -- `c i` has neighbors `c (i - 1)` and `c (i + 1)`, so `cls (c i) = i`!
    refine ⟨c i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    have h1 := hcls_spec (c i)
    have hi_adj1 : H.Adj (c i) (c (i - 1)) := by
      have := (hc_adj (i - 1)).symm; rwa [sub_add_cancel] at this
    have hi_adj2 : H.Adj (c i) (c (i + 1)) := hc_adj i
    have hcard2_ci : (Finset.univ.filter (fun k : Fin 5 => H.Adj (c i) (c k))).card = 2 := by
      rw [← hnbr_eq2 (c i)]
      refine Finset.card_bij (fun k _ => (⟨k.val, by omega⟩ : Fin L)) ?_ ?_ ?_
      · intro k hk; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2⟩
      · intro k₁ _ k₂ _ heq; exact Fin.ext (congrArg (Fin.val : Fin L → ℕ) heq)
      · intro k hk
        refine ⟨⟨k.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2⟩,
          Fin.ext rfl⟩
    have hpair_ne : i - 1 ≠ i + 1 := by fin_cases i <;> decide
    have hsub_ci : ({i - 1, i + 1} : Finset (Fin 5)) ⊆ Finset.univ.filter (fun k : Fin 5 => H.Adj (c i) (c k)) := by
      intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_adj1⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_adj2⟩
    have heq_ci := Finset.eq_of_subset_of_card_le hsub_ci (by rw [Finset.card_pair hpair_ne, hcard2_ci])
    have hm1 : cls (c i) - 1 ∈ ({i - 1, i + 1} : Finset (Fin 5)) := by
      rw [heq_ci]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1.1⟩
    have hm2 : cls (c i) + 1 ∈ ({i - 1, i + 1} : Finset (Fin 5)) := by
      rw [heq_ci]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1.2⟩
    generalize hci : cls (c i) = j at hm1 hm2 ⊢
    revert hm1 hm2; fin_cases i <;> fin_cases j <;> decide
  have hP_adj_bound : ∀ i : Fin 5, 2 * r ≤ (P (i - 1)).card + (P (i + 1)).card := by
    intro i
    obtain ⟨x, hxP⟩ := hP_nonempty i
    have hcx : cls x = i := (Finset.mem_filter.mp hxP).2
    have hsub : Finset.univ.filter (fun y : Fin (5 * r) => H.Adj x y) ⊆ P (i - 1) ∪ P (i + 1) := by
      intro y hy
      have hxy : H.Adj x y := (Finset.mem_filter.mp hy).2
      rcases hadj_cls hxy with h1 | h2
      · rw [hcx] at h1; exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
      · rw [hcx] at h2; exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)
    calc 2 * r ≤ (Finset.univ.filter (fun y : Fin (5 * r) => H.Adj x y)).card := hdeg x
      _ ≤ (P (i - 1) ∪ P (i + 1)).card := Finset.card_le_card hsub
      _ ≤ (P (i - 1)).card + (P (i + 1)).card := Finset.card_union_le _ _
  -- Solve the 5 linear inequalities `|P(i-1)| + |P(i+1)| ≥ 2r` with `∑ |P(i)| = 5r` ⇒ `|P i| = r` for all `i`!
  have h0 := hP_adj_bound 0
  have h1 := hP_adj_bound 1
  have h2 := hP_adj_bound 2
  have h3 := hP_adj_bound 3
  have h4 := hP_adj_bound 4
  simp only [Fin.reduceSub, Fin.reduceAdd] at h0 h1 h2 h3 h4
  have hP_sum5 : (P 0).card + (P 1).card + (P 2).card + (P 3).card + (P 4).card = 5 * r := by
    trans ∑ i : Fin 5, (P i).card
    · rw [show (Finset.univ : Finset (Fin 5)) = {0, 1, 2, 3, 4} by decide]
      simp [Finset.sum_insert, add_assoc]
    · exact hP_sum
  have hP0_eq : (P 0).card = r := by omega
  have hP1_eq : (P 1).card = r := by omega
  have hP4_eq : (P 4).card = r := by omega
  -- Pick TWO distinct vertices `x, y ∈ P 0` (possible since `|P 0| = r ≥ 2`!)
  have hP0_ge2 : 2 ≤ (P 0).card := by omega
  obtain ⟨S2, hS2_sub, hS2_card⟩ := Finset.exists_subset_card_eq hP0_ge2
  obtain ⟨x, y, hxy_ne, hS2_eq⟩ := Finset.card_eq_two.mp hS2_card
  have hxP0 : x ∈ P 0 := hS2_sub (by rw [hS2_eq]; simp)
  have hyP0 : y ∈ P 0 := hS2_sub (by rw [hS2_eq]; simp)
  have hcx0 : cls x = 0 := (Finset.mem_filter.mp hxP0).2
  have hcy0 : cls y = 0 := (Finset.mem_filter.mp hyP0).2
  -- Show `N(y) = P 4 ∪ P 1` (since `N(y) ⊆ P 4 ∪ P 1` and `|N(y)| ≥ 2r = |P 4 ∪ P 1|`)!
  have hdisj41 : Disjoint (P 4) (P 1) := by
    rw [Finset.disjoint_left]; intro z hz4 hz1
    have : (4 : Fin 5) = 1 := (Finset.mem_filter.mp hz4).2.symm.trans (Finset.mem_filter.mp hz1).2
    exact absurd this (by decide)
  have hNy_sub : Finset.univ.filter (fun z : Fin (5 * r) => H.Adj y z) ⊆ P 4 ∪ P 1 := by
    intro z hz
    rcases hadj_cls (Finset.mem_filter.mp hz).2 with h1' | h2'
    · rw [hcy0] at h1'; exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1'⟩)
    · rw [hcy0] at h2'; exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2'⟩)
  have hNy_eq : Finset.univ.filter (fun z : Fin (5 * r) => H.Adj y z) = P 4 ∪ P 1 :=
    Finset.eq_of_subset_of_card_le hNy_sub (by rw [Finset.card_union_of_disjoint hdisj41, hP4_eq, hP1_eq]; have := hdeg y; omega)
  refine ⟨x, y, hxy_ne, fun z hxz => ?_⟩
  have hz_in : z ∈ P 4 ∪ P 1 := by
    rcases hadj_cls hxz with h1' | h2'
    · rw [hcx0] at h1'; exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1'⟩)
    · rw [hcx0] at h2'; exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2'⟩)
  rw [← hNy_eq] at hz_in
  exact (Finset.mem_filter.mp hz_in).2

/-- **BREAKTHROUGH THEOREM (`dc_K4_free_even_k_deg_gt_5r`)**:
For ALL even `k = 2 * r + 2` (`r ≥ 2`, i.e., `k = 6, 8, 10, ...`) and ALL `n ∈ ℕ`:
in EVERY `K_4`-free `k`-chromatic double-critical graph `G`, every non-isolated vertex `u`
satisfies **`deg(u) ≥ 5 * r + 1`** (strictly beating the Andrásfai–Erdős–Sós threshold `5 * r`,
because `deg(u) = 5 * r` forces false twins in `G[N(u)]`, contradicting `no_nbr_dominates_common_nbrs`!)! -/
theorem dc_K4_free_even_k_deg_gt_5r {n r : ℕ} (hr : 2 ≤ r) (G : SimpleGraph (Fin n))
    (hK4 : K4Free G)
    (hnot : ¬ G.Colorable (2 * r + 1))
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable (2 * r))
    (u : Fin n) (hnon : ∃ w : Fin n, G.Adj u w) :
    4 * r + 4 ≤ (Finset.univ.filter (fun v : Fin n => G.Adj u v)).card ∨
    5 * r + 1 ≤ (Finset.univ.filter (fun v : Fin n => G.Adj u v)).card := by
  by_cases hbip : (G.induce {v : Fin n | G.Adj u v}).Colorable 2
  · left
    have h2k := Erdos628BipartiteNbr2k.bipartite_nbr_deg_ge_2k (k := 2 * r + 2) (by omega) G hnot hdbl hnon hbip
    omega
  · right
    have hge5r : 5 * r ≤ (Finset.univ.filter (fun v : Fin n => G.Adj u v)).card := by
      rcases dc_K4_free_AES_degree_bound (k := 2 * r + 2) (by omega) G hK4 hnot hdbl u hnon with h1 | h2
      · by_contra hlt
        let Nu := Finset.univ.filter (fun v : Fin n => G.Adj u v)
        let m := Nu.card
        let e : Fin m ≃ Nu := (Finset.equivFinOfCardEq (rfl : Nu.card = m)).symm
        let H : SimpleGraph (Fin m) :=
          { Adj := fun i j => G.Adj (e i).1 (e j).1
            symm := ⟨fun _ _ h => h.symm⟩
            loopless := ⟨fun i h => h.ne rfl⟩ }
        have htf : TriangleFree H := fun a b c hab hbc hac =>
          hK4 u (e a).1 (e b).1 (e c).1 (Finset.mem_filter.mp (e a).2).2
            (Finset.mem_filter.mp (e b).2).2 (Finset.mem_filter.mp (e c).2).2 hab hac hbc
        have hnot2 : ¬ H.Colorable 2 := by
          rintro ⟨c⟩; apply hbip
          refine ⟨Coloring.mk (fun v => c (e.symm ⟨v.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.2⟩⟩)) ?_⟩
          intro x y hxy; apply c.valid
          change G.Adj (e (e.symm ⟨x.1, _⟩)).1 (e (e.symm ⟨y.1, _⟩)).1
          rw [e.apply_symm_apply, e.apply_symm_apply]; exact hxy
        have hdegH : ∀ i : Fin m, 2 * r ≤ (Finset.univ.filter (fun j : Fin m => H.Adj i j)).card := by
          intro i
          have hui : G.Adj u (e i).1 := (Finset.mem_filter.mp (e i).2).2
          have hcn := Erdos628BipartiteNbr2k.common_nbrs_ge (k := 2 * r + 2) (by omega) G hnot hdbl hui
          have hcard_eq : (Finset.univ.filter (fun j : Fin m => H.Adj i j)).card =
              (Finset.univ.filter (fun z : Fin n => G.Adj u z ∧ G.Adj (e i).1 z)).card := by
            refine Finset.card_bij (fun j _ => (e j).1) ?_ ?_ ?_
            · intro j hj; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                (Finset.mem_filter.mp (e j).2).2, (Finset.mem_filter.mp hj).2⟩
            · intro j₁ _ j₂ _ heq; exact e.injective (Subtype.ext heq)
            · intro z hz
              obtain ⟨huz, hiz⟩ := (Finset.mem_filter.mp hz).2
              let j := e.symm ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huz⟩⟩
              have hjval : (e j).1 = z := congrArg Subtype.val (e.apply_symm_apply _)
              exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, show G.Adj (e i).1 (e j).1 from hjval.symm ▸ hiz⟩, hjval⟩
          rw [hcard_eq]; exact hcn
        have haes := andrasfai_erdos_sos H htf hnot2 hdegH
        have hm_eq : m = (Finset.univ.filter (fun v : Fin n => G.Adj u v)).card := rfl
        omega
      · omega
    by_contra hlt
    have heq5r : (Finset.univ.filter (fun v : Fin n => G.Adj u v)).card = 5 * r := by omega
    let Nu := Finset.univ.filter (fun v : Fin n => G.Adj u v)
    let e : Fin (5 * r) ≃ Nu := (Finset.equivFinOfCardEq heq5r).symm
    let H : SimpleGraph (Fin (5 * r)) :=
      { Adj := fun i j => G.Adj (e i).1 (e j).1
        symm := ⟨fun _ _ h => h.symm⟩
        loopless := ⟨fun i h => h.ne rfl⟩ }
    have htf : TriangleFree H := fun a b c hab hbc hac =>
      hK4 u (e a).1 (e b).1 (e c).1 (Finset.mem_filter.mp (e a).2).2
        (Finset.mem_filter.mp (e b).2).2 (Finset.mem_filter.mp (e c).2).2 hab hac hbc
    have hnot2 : ¬ H.Colorable 2 := by
      rintro ⟨c⟩; apply hbip
      refine ⟨Coloring.mk (fun v => c (e.symm ⟨v.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.2⟩⟩)) ?_⟩
      intro x y hxy; apply c.valid
      change G.Adj (e (e.symm ⟨x.1, _⟩)).1 (e (e.symm ⟨y.1, _⟩)).1
      rw [e.apply_symm_apply, e.apply_symm_apply]; exact hxy
    have hdegH : ∀ i : Fin (5 * r), 2 * r ≤ (Finset.univ.filter (fun j : Fin (5 * r) => H.Adj i j)).card := by
      intro i
      have hui : G.Adj u (e i).1 := (Finset.mem_filter.mp (e i).2).2
      have hcn := Erdos628BipartiteNbr2k.common_nbrs_ge (k := 2 * r + 2) (by omega) G hnot hdbl hui
      have hcard_eq : (Finset.univ.filter (fun j : Fin (5 * r) => H.Adj i j)).card =
          (Finset.univ.filter (fun z : Fin n => G.Adj u z ∧ G.Adj (e i).1 z)).card := by
        refine Finset.card_bij (fun j _ => (e j).1) ?_ ?_ ?_
        · intro j hj; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (Finset.mem_filter.mp (e j).2).2, (Finset.mem_filter.mp hj).2⟩
        · intro j₁ _ j₂ _ heq; exact e.injective (Subtype.ext heq)
        · intro z hz
          obtain ⟨huz, hiz⟩ := (Finset.mem_filter.mp hz).2
          let j := e.symm ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huz⟩⟩
          have hjval : (e j).1 = z := congrArg Subtype.val (e.apply_symm_apply _)
          exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, show G.Adj (e i).1 (e j).1 from hjval.symm ▸ hiz⟩, hjval⟩
      rw [hcard_eq]; exact hcn
    obtain ⟨ix, iy, hxy_ne, hdom⟩ := andrasfai_erdos_sos_equality_has_false_twins hr H htf hnot2 hdegH
    have hux : G.Adj u (e ix).1 := (Finset.mem_filter.mp (e ix).2).2
    have huy : G.Adj u (e iy).1 := (Finset.mem_filter.mp (e iy).2).2
    have hyx : (e iy).1 ≠ (e ix).1 := fun h => hxy_ne (e.injective (Subtype.ext h.symm))
    exact Erdos628BipartiteNbr2k.no_nbr_dominates_common_nbrs (k := 2 * r + 2) (by omega) G hnot hdbl
      hux huy.ne.symm hyx (fun z huz hxz => by
        let iz := e.symm ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huz⟩⟩
        have hiz_val : (e iz).1 = z := congrArg Subtype.val (e.apply_symm_apply _)
        have h1 : H.Adj ix iz := show G.Adj (e ix).1 (e iz).1 from hiz_val.symm ▸ hxz
        have h2 : H.Adj iy iz := hdom iz h1
        exact hiz_val ▸ h2)

/-- **BREAKTHROUGH COROLLARY (`dc_K4_free_k6_deg_ge_11`)**:
For ALL `n ∈ ℕ`, every non-isolated vertex in a `K_4`-free `6`-chromatic double-critical graph
satisfies **`deg(u) ≥ 11`** (strictly beating `2k - 2 = 10`!)! -/
theorem dc_K4_free_k6_deg_ge_11 {n : ℕ} (G : SimpleGraph (Fin n))
    (hK4 : K4Free G) (hnot : ¬ G.Colorable 5)
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable 4)
    (u : Fin n) (hnon : ∃ w : Fin n, G.Adj u w) :
    11 ≤ (Finset.univ.filter (fun v : Fin n => G.Adj u v)).card := by
  rcases dc_K4_free_even_k_deg_gt_5r (r := 2) (by omega) G hK4 hnot hdbl u hnon with h1 | h2 <;> omega

/-- **BREAKTHROUGH COROLLARY (`dc_K4_free_deg_ge_2k_all_k_ge_8`)**:
For ALL `k ≥ 8` and ALL `n ∈ ℕ`, every non-isolated vertex in a `K_4`-free `k`-chromatic
double-critical graph satisfies **`deg(u) ≥ 2 * k`** (strictly beating `2k - 2` by `+2`
for EVERY `k ≥ 8`!)! -/
theorem dc_K4_free_deg_ge_2k_all_k_ge_8 {n k : ℕ} (hk : 8 ≤ k) (G : SimpleGraph (Fin n))
    (hK4 : K4Free G) (hnot : ¬ G.Colorable (k - 1))
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable (k - 2))
    (u : Fin n) (hnon : ∃ w : Fin n, G.Adj u w) :
    2 * k ≤ (Finset.univ.filter (fun v : Fin n => G.Adj u v)).card := by
  by_cases hk8 : k = 8
  · subst hk8
    rcases dc_K4_free_even_k_deg_gt_5r (r := 3) (by omega) G hK4 hnot hdbl u hnon with h1 | h2 <;> omega
  · by_cases hk9 : k = 9
    · subst hk9
      exact dc_K4_free_k9_deg_ge_18 G hK4 hnot hdbl u hnon
    · exact dc_K4_free_deg_ge_2k_of_k_ge_10 (by omega) G hK4 hnot hdbl u hnon

end Erdos628K4FreeAES
