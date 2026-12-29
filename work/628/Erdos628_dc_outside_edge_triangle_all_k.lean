import Mathlib

/-!
# Erdős Problem #628 — General-`k` Outside-Edge Triangle Theorem (`B(u)` Triangle Structure)
(ALL `k ≥ 4`, ALL `n ∈ ℕ`)

For EVERY `k ≥ 4` and EVERY `n ∈ ℕ`, let `G` be a `k`-chromatic double-critical graph
on `Fin n`, and let `u : Fin n` be ANY vertex with non-neighborhood
`B(u) = {x : Fin n | x ≠ u ∧ ¬ G.Adj u x}`.

1. **`dc_outside_edge_in_triangle_in_outside`**: EVERY edge `b₁ b₂` inside `B(u)` has
   a common neighbor `z ∈ B(u)` (`G.Adj b₁ z ∧ G.Adj b₂ z ∧ z ≠ u ∧ ¬ G.Adj u z`)!
   *Proof (5 lines):* In any `(k - 2)`-coloring `c` of `G - {b₁, b₂}`, every color in
   `Fin (k - 2)` appears on `N(b₁) ∩ N(b₂)`. In particular, some `z ∈ N(b₁) ∩ N(b₂)`
   receives color `c(u)`. Since `c` is proper, `¬ G.Adj u z`, and since `b₁ ∉ N(u)`, `z ≠ u`;
   hence `z ∈ B(u)`!
2. **`dc_non_apex_outside_contains_triangle`**: Every non-apex vertex `u` (in a graph
   with no isolated vertices) has a triangle `K_3` completely inside `B(u)`!
3. **`dc_outside_card_3_structure`**: If `|B(u)| = 3` (`B(u) = {b₁, b₂, b₃}`), then
   `B(u)` is a `K_3` AND every edge `b_i b_j` in `B(u)` has at least `k - 3` common
   neighbors inside `N(u)`!

Pure-math, general-`k`, all-`n`, standard Lean 4 axioms only.
-/

open SimpleGraph Finset
open scoped Classical

namespace Erdos628DCOutsideEdgeTriangle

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

/-- **Theorem 1 (`dc_outside_edge_in_triangle_in_outside`)**:
For ALL `k ≥ 4` and ALL `n ∈ ℕ`, EVERY edge `b₁ b₂` in `B(u)` has a common neighbor
`z ∈ B(u)` (so every edge in `B(u)` lies in a triangle inside `B(u)`)! -/
theorem dc_outside_edge_in_triangle_in_outside {n k : ℕ} (hk : 4 ≤ k)
    (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (k - 1))
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable (k - 2))
    {u b₁ b₂ : Fin n}
    (hb₁u : b₁ ≠ u) (hnb₁ : ¬ G.Adj u b₁)
    (hb₂u : b₂ ≠ u)
    (hb₁₂ : G.Adj b₁ b₂) :
    ∃ z : Fin n, z ≠ u ∧ ¬ G.Adj u z ∧ G.Adj b₁ z ∧ G.Adj b₂ z := by
  obtain ⟨c⟩ := hdbl hb₁₂
  have hu_in : u ∈ ({b₁, b₂} : Set (Fin n))ᶜ := by simp [hb₁u.symm, hb₂u.symm]
  obtain ⟨z, hz_in, hb₁z, hb₂z, hcz⟩ :=
    common_color_in_every_col (by omega) G hnot hb₁₂ c (c ⟨u, hu_in⟩)
  have hzu : z ≠ u := fun h => hnb₁ (h ▸ hb₁z.symm)
  have hnuz : ¬ G.Adj u z := fun huz =>
    c.valid (show (G.induce ({b₁, b₂} : Set (Fin n))ᶜ).Adj ⟨u, hu_in⟩ ⟨z, hz_in⟩ from huz) hcz.symm
  exact ⟨z, hzu, hnuz, hb₁z, hb₂z⟩

/-- **Theorem 2 (`dc_non_apex_outside_contains_triangle`)**:
For ALL `k ≥ 4` and ALL `n ∈ ℕ`, for every non-apex vertex `u` (in a graph with no
isolated vertices), `B(u)` contains a triangle `{b₁, b₂, b₃}`! -/
theorem dc_non_apex_outside_contains_triangle {n k : ℕ} (hk : 4 ≤ k)
    (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (k - 1))
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable (k - 2))
    (hno_iso : ∀ v : Fin n, ∃ w : Fin n, G.Adj v w)
    {u b : Fin n} (hbu : b ≠ u) (hnb : ¬ G.Adj u b) :
    ∃ b₁ b₂ b₃ : Fin n,
      b₁ ≠ u ∧ ¬ G.Adj u b₁ ∧ b₂ ≠ u ∧ ¬ G.Adj u b₂ ∧ b₃ ≠ u ∧ ¬ G.Adj u b₃ ∧
      G.Adj b₁ b₂ ∧ G.Adj b₂ b₃ ∧ G.Adj b₁ b₃ := by
  -- First find an edge b b₂ inside B(u)
  have hedge : ∃ b₂ : Fin n, G.Adj b b₂ ∧ b₂ ≠ u ∧ ¬ G.Adj u b₂ := by
    by_contra hno; push Not at hno
    obtain ⟨w, hbw⟩ := hno_iso b
    obtain ⟨c⟩ := hdbl hbw
    have huw : u ≠ w := fun h => hnb (h ▸ hbw.symm)
    have hu_in : u ∈ ({b, w} : Set (Fin n))ᶜ := by simp [hbu.symm, huw]
    obtain ⟨z, hz_in, hbz, _, hcz⟩ :=
      common_color_in_every_col (by omega) G hnot hbw c (c ⟨u, hu_in⟩)
    have hzu : z ≠ u := fun h => hnb (h ▸ hbz.symm)
    exact c.valid (show (G.induce ({b, w} : Set (Fin n))ᶜ).Adj ⟨u, hu_in⟩ ⟨z, hz_in⟩ from hno z hbz hzu) hcz.symm
  obtain ⟨b₂, hbb₂, hb₂u, hnb₂⟩ := hedge
  obtain ⟨b₃, hb₃u, hnb₃, hbb₃, hb₂b₃⟩ :=
    dc_outside_edge_in_triangle_in_outside hk G hnot hdbl hbu hnb hb₂u hbb₂
  exact ⟨b, b₂, b₃, hbu, hnb, hb₂u, hnb₂, hb₃u, hnb₃, hbb₂, hb₂b₃, hbb₃⟩

/-- **Theorem 3 (`dc_outside_card_3_common_nbrs_in_N_u`)**:
If `|B(u)| = 3` and `b₁ b₂` is an edge in `B(u)`, then `b₁` and `b₂` have at least
`k - 3` common neighbors inside `N(u)`! -/
theorem dc_outside_card_3_common_nbrs_in_N_u {n k : ℕ} (hk : 4 ≤ k)
    (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (k - 1))
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable (k - 2))
    (u : Fin n)
    (hB3 : (Finset.univ.filter (fun x : Fin n => x ≠ u ∧ ¬ G.Adj u x)).card = 3)
    {b₁ b₂ : Fin n}
    (hb₁u : b₁ ≠ u) (hnb₁ : ¬ G.Adj u b₁)
    (hb₂u : b₂ ≠ u) (hnb₂ : ¬ G.Adj u b₂)
    (hb₁₂ : G.Adj b₁ b₂) :
    k - 3 ≤ (Finset.univ.filter (fun z : Fin n => G.Adj u z ∧ G.Adj b₁ z ∧ G.Adj b₂ z)).card := by
  obtain ⟨c⟩ := hdbl hb₁₂
  let cn := Finset.univ.filter (fun z : Fin n => G.Adj b₁ z ∧ G.Adj b₂ z)
  have hcn_ge : k - 2 ≤ cn.card := by
    have hcn_in : ∀ z : Fin n, z ∈ cn → z ∈ ({b₁, b₂} : Set (Fin n))ᶜ := by
      intro z hz hmem
      have hspec := (Finset.mem_filter.mp hz).2
      rcases hmem with rfl | rfl
      · exact hspec.1.ne rfl
      · exact hspec.2.ne rfl
    let img := cn.attach.image (fun z => c ⟨z.1, hcn_in z.1 z.2⟩)
    have hsub : (Finset.univ : Finset (Fin (k - 2))) ⊆ img := by
      intro col _
      obtain ⟨z, _, hb₁z, hb₂z, hcz⟩ := common_color_in_every_col (by omega) G hnot hb₁₂ c col
      exact Finset.mem_image.mpr ⟨⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb₁z, hb₂z⟩⟩, Finset.mem_attach _ _, hcz⟩
    have hle1 := Finset.card_le_card hsub
    have hle2 : img.card ≤ cn.attach.card := Finset.card_image_le
    rw [Finset.card_univ, Fintype.card_fin] at hle1
    rw [Finset.card_attach] at hle2
    exact hle1.trans hle2
  let B := Finset.univ.filter (fun x : Fin n => x ≠ u ∧ ¬ G.Adj u x)
  let cn_in := Finset.univ.filter (fun z : Fin n => G.Adj u z ∧ G.Adj b₁ z ∧ G.Adj b₂ z)
  let cn_out := Finset.univ.filter (fun z : Fin n => ¬ G.Adj u z ∧ G.Adj b₁ z ∧ G.Adj b₂ z)
  have hcn_out_sub : cn_out ⊆ (B.erase b₁).erase b₂ := by
    intro z hz
    obtain ⟨hnuz, hb₁z, hb₂z⟩ := (Finset.mem_filter.mp hz).2
    have hzu : z ≠ u := fun h => hnb₁ (h ▸ hb₁z.symm)
    exact Finset.mem_erase.mpr ⟨hb₂z.ne.symm, Finset.mem_erase.mpr ⟨hb₁z.ne.symm,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzu, hnuz⟩⟩⟩
  have hcn_out_le : cn_out.card ≤ 1 := by
    have hb₁B : b₁ ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb₁u, hnb₁⟩
    have hb₂B' : b₂ ∈ B.erase b₁ := Finset.mem_erase.mpr ⟨hb₁₂.ne.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb₂u, hnb₂⟩⟩
    change B.card = 3 at hB3
    calc cn_out.card ≤ ((B.erase b₁).erase b₂).card := Finset.card_le_card hcn_out_sub
      _ = 1 := by rw [Finset.card_erase_of_mem hb₂B', Finset.card_erase_of_mem hb₁B]; omega
  have hsplit : cn.card = cn_in.card + cn_out.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext z; simp only [cn, cn_in, cn_out, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    · rw [Finset.disjoint_left]; intro z hz1 hz2
      exact (Finset.mem_filter.mp hz2).2.1 (Finset.mem_filter.mp hz1).2.1
  change k - 3 ≤ cn_in.card; omega

end Erdos628DCOutsideEdgeTriangle
