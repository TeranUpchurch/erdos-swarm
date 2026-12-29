import Mathlib

/-!
# Erdős Problem #628 — All-`k` Maximum-Clique (`K_{k-2}`) Common-Neighbor Double-Counting

For ALL `k ≥ 4` and ALL `n ∈ ℕ` (with NO claw-free assumption!), in ANY non-complete
`k`-chromatic double-critical graph `G` containing a `(k - 2)`-clique `Q` (the top clique
branch `ω(G) = k - 2`, OMA `R1.H1.R1.H3.R1.H1`, and the `ω = 6` branch of `k = 8` claw-free):

1. **`dc_max_clique_pair_outside_common_nbrs_ge_2`**:
   Every distinct pair `q₁, q₂ ∈ Q` has **at least `2` common neighbors outside `Q`**:
     `2 ≤ |{z ∉ Q | G.Adj q₁ z ∧ G.Adj q₂ z}|`.
2. **`dc_max_clique_outside_pair_double_count`**:
   Double-counting ordered pairs `(q₁, q₂)` in `Q` against outside vertices `z ∉ Q` gives:
     **`2 * (k - 2) * (k - 3) ≤ ∑ z ∈ Qᶜ, d_Q(z) * (d_Q(z) - 1)`**,
   where `d_Q(z) = |N(z) ∩ Q| ≤ k - 3` (since `G` is `K_{k-1}`-free).
3. **`dc_max_clique_cross_edges_lower_bound`**:
   Consequently, if `G` is `K_{k-1}`-free (`d_Q(z) ≤ k - 3` for all `z ∉ Q`), then for `k ≥ 5`:
     **`2 * (k - 2) * (k - 3) ≤ (k - 4) * (∑ z ∈ Qᶜ, d_Q(z))`**!
   (At `k = 6`: `12 ≤ e(Q, V \ Q)`; at `k = 8`: `15 ≤ e(Q, V \ Q)`, with `60 ≤ ∑ d_Q(z)(d_Q(z) - 1)`!)

Pure-math, standard Lean 4 axioms only.
-/

open SimpleGraph Finset
open scoped Classical

namespace Erdos628DCMaxCliqueDoubleCount

/-- Self-contained common-color lemma. -/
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

/-- Every edge `uv` has at least `k - 2` common neighbors. -/
private lemma common_nbrs_ge {n k : ℕ} (hk : 2 ≤ k) (G : SimpleGraph (Fin n))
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
    rw [hca, hcb] at this; exact this
  calc k - 2 = (Finset.univ.image f).card := by rw [Finset.card_image_of_injective _ hf_inj, Finset.card_fin]
    _ ≤ cn.card := Finset.card_le_card (fun x hx => by
        rcases Finset.mem_image.mp hx with ⟨col, _, rfl⟩; exact hf_mem col)

/-- **Theorem 1 (`dc_max_clique_pair_outside_common_nbrs_ge_2`)**:
For ALL `k ≥ 4` and ALL `n ∈ ℕ`, in ANY `k`-chromatic double-critical graph `G` containing a
`(k - 2)`-clique `Q`, every distinct pair `q₁, q₂ ∈ Q` has **at least `2` common neighbors
outside `Q`**! -/
theorem dc_max_clique_pair_outside_common_nbrs_ge_2 {n k : ℕ} (hk : 4 ≤ k)
    (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (k - 1))
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable (k - 2))
    (Q : Finset (Fin n)) (hQ : G.IsClique (Q : Set (Fin n))) (hQcard : Q.card = k - 2)
    {q₁ q₂ : Fin n} (hq1 : q₁ ∈ Q) (hq2 : q₂ ∈ Q) (h12 : q₁ ≠ q₂) :
    2 ≤ (Qᶜ.filter (fun z : Fin n => G.Adj q₁ z ∧ G.Adj q₂ z)).card := by
  have hcn := common_nbrs_ge (by omega) G hnot hdbl (hQ hq1 hq2 h12)
  let cn := Finset.univ.filter (fun z : Fin n => G.Adj q₁ z ∧ G.Adj q₂ z)
  let inQ := (Q.erase q₁).erase q₂
  let outQ := Qᶜ.filter (fun z : Fin n => G.Adj q₁ z ∧ G.Adj q₂ z)
  have hsub : cn ⊆ inQ ∪ outQ := by
    intro z hz
    obtain ⟨h1z, h2z⟩ := (Finset.mem_filter.mp hz).2
    by_cases hzQ : z ∈ Q
    · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨h2z.ne.symm, Finset.mem_erase.mpr ⟨h1z.ne.symm, hzQ⟩⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr hzQ, h1z, h2z⟩)
  have hinQ_card : inQ.card = k - 4 := by
    have hq2_in : q₂ ∈ Q.erase q₁ := Finset.mem_erase.mpr ⟨h12.symm, hq2⟩
    rw [Finset.card_erase_of_mem hq2_in, Finset.card_erase_of_mem hq1, hQcard]
    omega
  have hle : cn.card ≤ inQ.card + outQ.card :=
    le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
  have hcn' : k - 2 ≤ cn.card := hcn
  show 2 ≤ outQ.card
  omega

/-- **Theorem 2 (`dc_max_clique_outside_pair_double_count`)**:
For ALL `k ≥ 4` and ALL `n ∈ ℕ`, in ANY `k`-chromatic double-critical graph `G` containing a
`(k - 2)`-clique `Q`:
  **`2 * (k - 2) * (k - 3) ≤ ∑ z ∈ Qᶜ, d_Q(z) * (d_Q(z) - 1)`**,
where `d_Q(z) = (Q.filter (fun q => G.Adj z q)).card`. -/
theorem dc_max_clique_outside_pair_double_count {n k : ℕ} (hk : 4 ≤ k)
    (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (k - 1))
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable (k - 2))
    (Q : Finset (Fin n)) (hQ : G.IsClique (Q : Set (Fin n))) (hQcard : Q.card = k - 2) :
    2 * (k - 2) * (k - 3) ≤
      ∑ z ∈ Qᶜ, (Q.filter (fun q => G.Adj z q)).card * ((Q.filter (fun q => G.Adj z q)).card - 1) := by
  let P := Q.offDiag
  have hP_card : P.card = (k - 2) * (k - 3) := by
    rw [Finset.offDiag_card, hQcard]
    have h1 : (k - 2) * (k - 2) - (k - 2) = (k - 2) * (k - 3) := by
      cases h : k - 2 with
      | zero => omega
      | succ m =>
        have hm : k - 3 = m := by omega
        rw [hm, Nat.mul_succ, Nat.add_sub_cancel]
    exact h1
  have hlo : 2 * (k - 2) * (k - 3) ≤
      ∑ p ∈ P, (Qᶜ.filter (fun z : Fin n => G.Adj p.1 z ∧ G.Adj p.2 z)).card := by
    calc 2 * (k - 2) * (k - 3) = P.card * 2 := by rw [hP_card]; ring
      _ = ∑ _p ∈ P, 2 := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ p ∈ P, (Qᶜ.filter (fun z : Fin n => G.Adj p.1 z ∧ G.Adj p.2 z)).card := by
          refine Finset.sum_le_sum fun p hp => ?_
          obtain ⟨hp1, hp2, hne⟩ := Finset.mem_offDiag.mp hp
          exact dc_max_clique_pair_outside_common_nbrs_ge_2 hk G hnot hdbl Q hQ hQcard hp1 hp2 hne
  have hswap : ∑ p ∈ P, (Qᶜ.filter (fun z : Fin n => G.Adj p.1 z ∧ G.Adj p.2 z)).card =
      ∑ z ∈ Qᶜ, (Q.filter (fun q => G.Adj z q)).card * ((Q.filter (fun q => G.Adj z q)).card - 1) := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    let Nz := Q.filter (fun q => G.Adj z q)
    have hEq : (∑ p ∈ P, if G.Adj p.1 z ∧ G.Adj p.2 z then 1 else 0) = Nz.offDiag.card := by
      rw [← Finset.card_filter]
      congr 1; ext p
      simp only [P, Nz, Finset.mem_filter, Finset.mem_offDiag]
      constructor
      · rintro ⟨⟨hp1, hp2, hne⟩, h1, h2⟩
        exact ⟨⟨hp1, h1.symm⟩, ⟨hp2, h2.symm⟩, hne⟩
      · rintro ⟨⟨hp1, h1⟩, ⟨hp2, h2⟩, hne⟩
        exact ⟨⟨hp1, hp2, hne⟩, h1.symm, h2.symm⟩
    rw [hEq, Finset.offDiag_card]
    have hNz_eq : (∑ i ∈ Q, if G.Adj z i then 1 else 0) = Nz.card := (Finset.card_filter _ _).symm
    rw [hNz_eq]
    cases h : Nz.card with
    | zero => simp
    | succ m => rw [Nat.mul_succ, Nat.add_sub_cancel]; simp
  omega

/-- **Theorem 3 (`dc_max_clique_cross_edges_lower_bound`)**:
For ALL `k ≥ 5` and ALL `n ∈ ℕ`, if `G` is `k`-chromatic double-critical, `K_{k-1}`-free
(guaranteed for every non-complete `G` by `dc_cliqueFree`!), and contains a `(k - 2)`-clique `Q`:
  **`2 * (k - 2) * (k - 3) ≤ (k - 4) * (∑ z ∈ Qᶜ, |N(z) ∩ Q|)`**!
(At `k = 6`: `12 ≤ e(Q, Qᶜ)`; at `k = 8`: `30 ≤ e(Q, Qᶜ)`!) -/
theorem dc_max_clique_cross_edges_lower_bound {n k : ℕ} (hk : 5 ≤ k)
    (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (k - 1))
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable (k - 2))
    (Q : Finset (Fin n)) (hQ : G.IsClique (Q : Set (Fin n))) (hQcard : Q.card = k - 2)
    (hKfree : ∀ z ∈ Qᶜ, (Q.filter (fun q => G.Adj z q)).card ≤ k - 3) :
    2 * (k - 2) * (k - 3) ≤ (k - 4) * ∑ z ∈ Qᶜ, (Q.filter (fun q => G.Adj z q)).card := by
  have hdc := dc_max_clique_outside_pair_double_count (by omega) G hnot hdbl Q hQ hQcard
  have hhi : ∑ z ∈ Qᶜ, (Q.filter (fun q => G.Adj z q)).card * ((Q.filter (fun q => G.Adj z q)).card - 1) ≤
      (k - 4) * ∑ z ∈ Qᶜ, (Q.filter (fun q => G.Adj z q)).card := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun z hz => ?_
    have hdz := hKfree z hz
    have h1 : (Q.filter (fun q => G.Adj z q)).card - 1 ≤ k - 4 := by omega
    calc (Q.filter (fun q => G.Adj z q)).card * ((Q.filter (fun q => G.Adj z q)).card - 1)
        ≤ (Q.filter (fun q => G.Adj z q)).card * (k - 4) := Nat.mul_le_mul_left _ h1
      _ = (k - 4) * (Q.filter (fun q => G.Adj z q)).card := Nat.mul_comm _ _
  exact le_trans hdc hhi

end Erdos628DCMaxCliqueDoubleCount
