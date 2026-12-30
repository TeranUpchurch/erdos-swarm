import Mathlib

/-!
# Erdős Problem #628 — `C_4`-Free Bisimplicial Chain-Graph Nesting & Exact Degree Theorem
(Structural core of Song's 2026 Even-Hole-Free Erdős–Lovász Tihany Theorem!)

Proves four general, all-`n` structural theorems for bisimplicial vertices (`N(v) = A ∪ B`
where `A, B` are cliques) in `C_4`-free graphs and `k`-critical Tihany counterexamples:

1. **`critical_no_simplicial_vertex`** (All `k ≥ 2`, all `n`):
   In ANY `k`-critical graph `G` (`¬ G.Colorable (k - 1)`, `∀ v, (G - v).Colorable (k - 1)`),
   if `G` is `K_k`-free (`ω(G) < k`), then NO vertex `v` is simplicial (`N(v)` is never a clique).
2. **`C4_free_bisimplicial_chain_nesting`** (All `n`):
   In ANY `C_4`-free graph `G` (no induced `4`-cycle `a₁ - a₂ - b₁ - b₂ - a₁`), if `A, B` are
   cliques, then the neighborhoods of `A \ B` into `B \ A` are **linearly ordered by inclusion**:
   for all `x₁, x₂ ∈ A \ B`, EITHER `N(x₁) ∩ (B \ A) ⊆ N(x₂) ∩ (B \ A)` OR vice versa!
3. **`C4_free_bisimplicial_anticomplete_witness`** (All `n`):
   Consequently, if `A \ B` is nonempty and every `x ∈ A \ B` has at least one non-neighbor
   in `B \ A`, then there exists a vertex `y₀ ∈ B \ A` that is **non-adjacent to EVERY vertex
   of `A \ B`**!
4. **`tihany_3_b_critical_bisimplicial_deg_exact`** (All `b ∈ {3, 4, 5}`, all `n`):
   In ANY `(b + 2)`-critical `K_{b+2}`-free `(3, b)`-counterexample (no disjoint `K_3, K_b`),
   EVERY bisimplicial vertex `v` (`N(v) = A ∪ B`, `A, B` cliques) MUST have
   **`deg(v) = b + 1` EXACTLY** (combining `δ(G) ≥ b + 1` with `tihany_bisimplicial_vertex_split`)!

Pure-math, standard Lean 4 axioms only.
-/

open SimpleGraph Finset
open scoped Classical

namespace Erdos628C4FreeBisimplicial

/-- A graph is `C_4`-free if it has no induced `4`-cycle (`a₁ ~ a₂ ~ b₁ ~ b₂ ~ a₁` with
`a₁ ≁ b₁` and `a₂ ≁ b₂`). -/
def C4Free {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∀ a₁ a₂ b₁ b₂ : Fin n,
    a₁ ≠ b₁ → a₂ ≠ b₂ →
    G.Adj a₁ a₂ → G.Adj a₂ b₁ → G.Adj b₁ b₂ → G.Adj b₂ a₁ →
    G.Adj a₁ b₁ ∨ G.Adj a₂ b₂

/-- Every vertex in a `k`-critical graph has degree at least `k - 1`. -/
private lemma critical_deg_ge {n k : ℕ} (_hk : 2 ≤ k) (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (k - 1))
    (hcrit : ∀ v : Fin n, (G.induce ({v} : Set (Fin n))ᶜ).Colorable (k - 1))
    (v : Fin n) :
    k - 1 ≤ (Finset.univ.filter (fun w : Fin n => G.Adj v w)).card := by
  obtain ⟨c⟩ := hcrit v
  let Nv := Finset.univ.filter (fun w : Fin n => G.Adj v w)
  have hsurj : ∀ col : Fin (k - 1), ∃ w ∈ Nv, ∃ hw : w ∈ ({v} : Set (Fin n))ᶜ, c ⟨w, hw⟩ = col := by
    intro col; by_contra hno; push Not at hno
    apply hnot
    let dFun : Fin n → Fin (k - 1) := fun x =>
      if hx : x ∈ ({v} : Set (Fin n))ᶜ then c ⟨x, hx⟩ else col
    refine ⟨Coloring.mk dFun ?_⟩
    intro p q hpq
    by_cases hp : p = v
    · subst hp
      have hq : q ∈ ({p} : Set (Fin n))ᶜ := by simp [hpq.ne.symm]
      dsimp only [dFun]; rw [dif_neg (by simp), dif_pos hq]
      exact (hno q (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpq⟩) hq).symm
    · by_cases hq : q = v
      · subst hq
        have hp' : p ∈ ({q} : Set (Fin n))ᶜ := by simp [hp]
        dsimp only [dFun]; rw [dif_pos hp', dif_neg (by simp)]
        exact hno p (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpq.symm⟩) hp'
      · have hp' : p ∈ ({v} : Set (Fin n))ᶜ := by simp [hp]
        have hq' : q ∈ ({v} : Set (Fin n))ᶜ := by simp [hq]
        dsimp only [dFun]; rw [dif_pos hp', dif_pos hq']
        exact c.valid (show (G.induce ({v} : Set (Fin n))ᶜ).Adj ⟨p, hp'⟩ ⟨q, hq'⟩ from hpq)
  let f : Fin (k - 1) → Fin n := fun col => Classical.choose (hsurj col)
  have hf_mem : ∀ col : Fin (k - 1), f col ∈ Nv := fun col => (Classical.choose_spec (hsurj col)).1
  have hf_inj : Function.Injective f := by
    intro a b hab
    obtain ⟨_, ha, hca⟩ := Classical.choose_spec (hsurj a)
    obtain ⟨_, hb, hcb⟩ := Classical.choose_spec (hsurj b)
    have : c ⟨f a, ha⟩ = c ⟨f b, hb⟩ := by congr 1; exact Subtype.ext hab
    rw [hca, hcb] at this; exact this
  calc k - 1 = (Finset.univ.image f).card := by rw [Finset.card_image_of_injective _ hf_inj, Finset.card_fin]
    _ ≤ Nv.card := Finset.card_le_card (fun x hx => by
        rcases Finset.mem_image.mp hx with ⟨col, _, rfl⟩; exact hf_mem col)

/-- **Theorem 1 (`critical_no_simplicial_vertex`)**:
For ALL `k ≥ 2` and ALL `n ∈ ℕ`, in ANY `k`-critical graph `G` with `ω(G) < k` (no `K_k`),
NO vertex `v` is simplicial (`N(v)` is never a clique)! -/
theorem critical_no_simplicial_vertex {n k : ℕ} (hk : 2 ≤ k) (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (k - 1))
    (hcrit : ∀ v : Fin n, (G.induce ({v} : Set (Fin n))ᶜ).Colorable (k - 1))
    (hKfree : ∀ K : Finset (Fin n), G.IsClique (K : Set (Fin n)) → K.card < k)
    (v : Fin n)
    (hsimp : G.IsClique {w : Fin n | G.Adj v w}) :
    False := by
  let Nv := Finset.univ.filter (fun w : Fin n => G.Adj v w)
  have hv_not : v ∉ Nv := by simp [Nv]
  have hclq : G.IsClique ((insert v Nv : Finset (Fin n)) : Set (Fin n)) := by
    intro x hx y hy hxy
    simp only [Finset.mem_coe, Finset.mem_insert, Nv, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    rcases hx with rfl | hx'
    · rcases hy with rfl | hy'
      · exact absurd rfl hxy
      · exact hy'
    · rcases hy with rfl | hy'
      · exact hx'.symm
      · exact hsimp hx' hy' hxy
  have hlt := hKfree (insert v Nv) hclq
  rw [Finset.card_insert_of_notMem hv_not] at hlt
  have hge := critical_deg_ge hk G hnot hcrit v
  have hNv_ge : k - 1 ≤ Nv.card := hge
  omega

/-- **Theorem 2 (`C4_free_bisimplicial_chain_nesting`)**:
In ANY `C_4`-free graph `G`, for ANY two cliques `A, B`, the neighborhoods of vertices in `A \ B`
into `B \ A` are **linearly ordered by inclusion**:
for all `x₁, x₂ ∈ A \ B`, EITHER `∀ y ∈ B \ A, G.Adj x₁ y → G.Adj x₂ y`
OR `∀ y ∈ B \ A, G.Adj x₂ y → G.Adj x₁ y`! -/
theorem C4_free_bisimplicial_chain_nesting {n : ℕ} (G : SimpleGraph (Fin n))
    (hC4 : C4Free G) (A B : Finset (Fin n))
    (hA : G.IsClique (A : Set (Fin n))) (hB : G.IsClique (B : Set (Fin n)))
    {x₁ x₂ : Fin n} (hx₁ : x₁ ∈ A \ B) (hx₂ : x₂ ∈ A \ B) :
    (∀ y ∈ B \ A, G.Adj x₁ y → G.Adj x₂ y) ∨
    (∀ y ∈ B \ A, G.Adj x₂ y → G.Adj x₁ y) := by
  by_contra hno
  push Not at hno
  obtain ⟨⟨y₁, hy₁, hx₁y₁, hnx₂y₁⟩, ⟨y₂, hy₂, hx₂y₂, hnx₁y₂⟩⟩ := hno
  have hx12 : x₁ ≠ x₂ := fun h => hnx₂y₁ (h ▸ hx₁y₁)
  have hy12 : y₁ ≠ y₂ := fun h => hnx₁y₂ (h ▸ hx₁y₁)
  have hx1_y2 : x₁ ≠ y₂ := fun h => (Finset.mem_sdiff.mp hx₁).2 (h ▸ (Finset.mem_sdiff.mp hy₂).1)
  have hx2_y1 : x₂ ≠ y₁ := fun h => (Finset.mem_sdiff.mp hx₂).2 (h ▸ (Finset.mem_sdiff.mp hy₁).1)
  have hx1x2_adj : G.Adj x₁ x₂ := hA (Finset.mem_sdiff.mp hx₁).1 (Finset.mem_sdiff.mp hx₂).1 hx12
  have hy1y2_adj : G.Adj y₁ y₂ := hB (Finset.mem_sdiff.mp hy₁).1 (Finset.mem_sdiff.mp hy₂).1 hy12
  rcases hC4 x₁ x₂ y₂ y₁ hx1_y2 hx2_y1 hx1x2_adj hx₂y₂ hy1y2_adj.symm hx₁y₁.symm with h1 | h2
  · exact hnx₁y₂ h1
  · exact hnx₂y₁ h2

/-- **Theorem 3 (`C4_free_bisimplicial_anticomplete_witness`)**:
In ANY `C_4`-free graph `G` with cliques `A, B`: if `A \ B` is nonempty and every `x ∈ A \ B`
has at least one non-neighbor in `B \ A`, then there exists `y₀ ∈ B \ A` that is
**non-adjacent to EVERY vertex of `A \ B`**! -/
theorem C4_free_bisimplicial_anticomplete_witness {n : ℕ} (G : SimpleGraph (Fin n))
    (hC4 : C4Free G) (A B : Finset (Fin n))
    (hA : G.IsClique (A : Set (Fin n))) (hB : G.IsClique (B : Set (Fin n)))
    (hne : (A \ B).Nonempty)
    (hmiss : ∀ x ∈ A \ B, ∃ y ∈ B \ A, ¬ G.Adj x y) :
    ∃ y₀ ∈ B \ A, ∀ x ∈ A \ B, ¬ G.Adj x y₀ := by
  -- Pick `x₀ ∈ A \ B` maximizing `|(B \ A).filter (G.Adj x₀)|`!
  obtain ⟨x₀, hx₀, hmax⟩ := Finset.exists_max_image (A \ B)
    (fun x => ((B \ A).filter (fun y => G.Adj x y)).card) hne
  obtain ⟨y₀, hy₀, hnx₀y₀⟩ := hmiss x₀ hx₀
  refine ⟨y₀, hy₀, fun x hx hxy₀ => ?_⟩
  rcases C4_free_bisimplicial_chain_nesting G hC4 A B hA hB hx₀ hx with h1 | h2
  · -- `N(x₀) ∩ (B \ A) ⊆ N(x) ∩ (B \ A)` AND `y₀ ∈ N(x) \ N(x₀)` ⇒ strictly larger card, contradicting `hmax`!
    have hssub : (B \ A).filter (fun y => G.Adj x₀ y) ⊂ (B \ A).filter (fun y => G.Adj x y) := by
      rw [Finset.ssubset_iff_of_subset (fun y hy =>
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy).1, h1 y (Finset.mem_filter.mp hy).1 (Finset.mem_filter.mp hy).2⟩)]
      exact ⟨y₀, Finset.mem_filter.mpr ⟨hy₀, hxy₀⟩, fun h => hnx₀y₀ (Finset.mem_filter.mp h).2⟩
    have hlt := Finset.card_lt_card hssub
    have hle := hmax x hx
    omega
  · exact hnx₀y₀ (h2 y₀ hy₀ hxy₀)

/-- Helper: splitting two cliques with center `v` (from File #69). -/
private lemma split_two_cliques_with_center {n a b : ℕ} (ha : 1 ≤ a)
    (G : SimpleGraph (Fin n)) (v : Fin n) (A B : Finset (Fin n))
    (hA : G.IsClique (A : Set (Fin n))) (hB : G.IsClique (B : Set (Fin n)))
    (hvA : v ∉ A) (hvB : v ∉ B) (hv_adjA : ∀ x ∈ A, G.Adj v x)
    (hA_card : a - 1 ≤ A.card) (hB_card : b ≤ B.card) (hU_card : a + b - 1 ≤ (A ∪ B).card) :
    ∃ S T : Finset (Fin n), Disjoint S T ∧
      G.IsClique (S : Set (Fin n)) ∧ G.IsClique (T : Set (Fin n)) ∧ S.card = a ∧ T.card = b := by
  let X := A \ B; let Y := B \ A; let Z := A ∩ B
  have hAZ : X.card + Z.card = A.card := Finset.card_sdiff_add_card_inter A B
  have hBZ : Y.card + Z.card = B.card := by
    have h1 := Finset.card_sdiff_add_card_inter B A; rw [Finset.inter_comm] at h1; simpa [Y, Z] using h1
  have hUZ : X.card + Y.card + Z.card = (A ∪ B).card := by
    have h1 := Finset.card_union_add_card_inter A B; have hZ : Z.card = (A ∩ B).card := rfl; omega
  let k1 : ℕ := (a - 1) - X.card
  obtain ⟨Z1, hZ1_sub, hZ1_card⟩ := Finset.exists_subset_card_eq (by omega : k1 ≤ Z.card)
  let Z2 := Z \ Z1; let S0 := insert v (X ∪ Z1); let T0 := Y ∪ Z2
  have hXZ1_subA : X ∪ Z1 ⊆ A := fun x hx => by
    rcases Finset.mem_union.mp hx with h | h
    · exact (Finset.mem_sdiff.mp h).1
    · exact (Finset.mem_inter.mp (hZ1_sub h)).1
  have hYZ2_subB : Y ∪ Z2 ⊆ B := fun x hx => by
    rcases Finset.mem_union.mp hx with h | h
    · exact (Finset.mem_sdiff.mp h).1
    · exact (Finset.mem_inter.mp (Finset.mem_sdiff.mp h).1).2
  have hdisj : Disjoint S0 T0 := by
    rw [Finset.disjoint_left]; intro x hxS hxT
    rcases Finset.mem_insert.mp hxS with rfl | hxXZ1
    · exact hvB (hYZ2_subB hxT)
    · rcases Finset.mem_union.mp hxXZ1 with hxX | hxZ1 <;> rcases Finset.mem_union.mp hxT with hxY | hxZ2
      · exact (Finset.mem_sdiff.mp hxX).2 (Finset.mem_sdiff.mp hxY).1
      · exact (Finset.mem_sdiff.mp hxX).2 (Finset.mem_inter.mp (Finset.mem_sdiff.mp hxZ2).1).2
      · exact (Finset.mem_sdiff.mp hxY).2 (Finset.mem_inter.mp (hZ1_sub hxZ1)).1
      · exact (Finset.mem_sdiff.mp hxZ2).2 hxZ1
  have hS0_clq : G.IsClique (S0 : Set (Fin n)) := by
    intro x hx y hy hxy; simp only [Finset.mem_coe, S0, Finset.mem_insert] at hx hy
    rcases hx with rfl | hx' <;> rcases hy with rfl | hy'
    · exact absurd rfl hxy
    · exact hv_adjA y (hXZ1_subA hy')
    · exact (hv_adjA x (hXZ1_subA hx')).symm
    · exact hA (hXZ1_subA hx') (hXZ1_subA hy') hxy
  have hT0_clq : G.IsClique (T0 : Set (Fin n)) := fun x hx y hy hxy => hB (hYZ2_subB hx) (hYZ2_subB hy) hxy
  have hdisj_XZ1 : Disjoint X Z1 := by
    rw [Finset.disjoint_left]; intro x h1 h2; exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp (hZ1_sub h2)).2
  have hdisj_YZ2 : Disjoint Y Z2 := by
    rw [Finset.disjoint_left]; intro x h1 h2; exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp (Finset.mem_sdiff.mp h2).1).1
  have hS0_card : a ≤ S0.card := by
    simp only [S0]
    rw [Finset.card_insert_of_notMem (fun h => hvA (hXZ1_subA h)), Finset.card_union_of_disjoint hdisj_XZ1, hZ1_card]; omega
  have hT0_card : b ≤ T0.card := by
    simp only [T0]; rw [Finset.card_union_of_disjoint hdisj_YZ2, Finset.card_sdiff_of_subset hZ1_sub, hZ1_card]; omega
  obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hS0_card
  obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq hT0_card
  exact ⟨S, T, Disjoint.mono hS_sub hT_sub hdisj,
    fun x hx y hy hxy => hS0_clq (hS_sub hx) (hS_sub hy) hxy,
    fun x hx y hy hxy => hT0_clq (hT_sub hx) (hT_sub hy) hxy, hS_card, hT_card⟩

/-- **Theorem 4 (`tihany_3_b_critical_bisimplicial_deg_exact`)**:
For ALL `b ∈ {3, 4, 5}` and ALL `n ∈ ℕ`, in ANY `(b + 2)`-critical `K_{b+2}`-free graph `G`
with no disjoint cliques `(K_3, K_b)`, EVERY bisimplicial vertex `v` (`N(v) = A ∪ B` for
cliques `A, B`) MUST have **`deg(v) = b + 1` EXACTLY**! -/
theorem tihany_3_b_critical_bisimplicial_deg_exact {n b : ℕ} (hb3 : 3 ≤ b) (hb5 : b ≤ 5)
    (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (b + 1))
    (hcrit : ∀ v : Fin n, (G.induce ({v} : Set (Fin n))ᶜ).Colorable (b + 1))
    (hKfree : ∀ K : Finset (Fin n), G.IsClique (K : Set (Fin n)) → K.card < b + 2)
    (hno_split : ∀ S T : Finset (Fin n), Disjoint S T →
      G.IsClique (S : Set (Fin n)) → G.IsClique (T : Set (Fin n)) → S.card = 3 → T.card = b → False)
    (v : Fin n) (A B : Finset (Fin n))
    (hA : G.IsClique (A : Set (Fin n))) (hB : G.IsClique (B : Set (Fin n)))
    (hN : Finset.univ.filter (fun w : Fin n => G.Adj v w) = A ∪ B) :
    (Finset.univ.filter (fun w : Fin n => G.Adj v w)).card = b + 1 := by
  have hge : b + 1 ≤ (Finset.univ.filter (fun w : Fin n => G.Adj v w)).card := by
    have := critical_deg_ge (k := b + 2) (by omega) G hnot hcrit v; omega
  by_contra hne
  have hge2 : b + 2 ≤ (A ∪ B).card := by rw [← hN]; omega
  have hv_adj : ∀ x ∈ A ∪ B, G.Adj v x := fun x hx => by
    rw [← hN] at hx; exact (Finset.mem_filter.mp hx).2
  have hvA : v ∉ A := fun h => (hv_adj v (Finset.mem_union_left B h)).ne rfl
  have hvB : v ∉ B := fun h => (hv_adj v (Finset.mem_union_right A h)).ne rfl
  have hmain : ∀ (A' B' : Finset (Fin n)),
      G.IsClique (A' : Set (Fin n)) → G.IsClique (B' : Set (Fin n)) →
      v ∉ A' → v ∉ B' → (∀ x ∈ A', G.Adj v x) → (∀ x ∈ B', G.Adj v x) →
      b + 2 ≤ (A' ∪ B').card → A'.card ≤ B'.card → False := by
    intro A' B' hA' hB' hvA' hvB' hadjA' hadjB' hdeg' hle
    by_cases hAsmall : A'.card ≤ 1
    · have hclq : G.IsClique ((insert v B' : Finset (Fin n)) : Set (Fin n)) := by
        intro x hx y hy hxy; simp only [Finset.mem_coe, Finset.mem_insert] at hx hy
        rcases hx with rfl | hx' <;> rcases hy with rfl | hy'
        · exact absurd rfl hxy
        · exact hadjB' y hy'
        · exact (hadjB' x hx').symm
        · exact hB' hx' hy' hxy
      have hlt := hKfree (insert v B') hclq
      rw [Finset.card_insert_of_notMem hvB'] at hlt
      have h1 := Finset.card_union_le A' B'; omega
    · have h1 := Finset.card_union_le A' B'
      by_cases hBge : b ≤ B'.card
      · obtain ⟨S, T, hd, hS, hT, hSc, hTc⟩ :=
          split_two_cliques_with_center (a := 3) (b := b) (by omega) G v A' B' hA' hB' hvA' hvB' hadjA'
            (by omega) hBge (by omega)
        exact hno_split S T hd hS hT hSc hTc
      · have hB_eq : B'.card = b - 1 := by omega
        have hA_ge3 : 3 ≤ A'.card := by omega
        obtain ⟨T, S, hd, hT, hS, hTc, hSc⟩ :=
          split_two_cliques_with_center (a := b) (b := 3) (by omega) G v B' A' hB' hA' hvB' hvA' hadjB'
            (by omega) hA_ge3 (by rw [Finset.union_comm]; omega)
        exact hno_split S T hd.symm hS hT hSc hTc
  by_cases hle : A.card ≤ B.card
  · exact hmain A B hA hB hvA hvB (fun x hx => hv_adj x (Finset.mem_union_left B hx))
      (fun x hx => hv_adj x (Finset.mem_union_right A hx)) hge2 hle
  · exact hmain B A hB hA hvB hvA (fun x hx => hv_adj x (Finset.mem_union_right A hx))
      (fun x hx => hv_adj x (Finset.mem_union_left B hx)) (by rw [Finset.union_comm]; exact hge2) (by omega)

end Erdos628C4FreeBisimplicial
