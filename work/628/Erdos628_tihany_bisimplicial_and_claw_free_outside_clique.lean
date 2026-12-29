import Mathlib

/-!
# Erdős Problem #628 — Bisimplicial Vertex Splitting & Claw-Free Outside-Neighborhood Clique

Two general, all-`n` structural theorems for Erdős–Lovász Tihany & Double-Critical Graphs:

1. **Bisimplicial Vertex Splitting (`tihany_bisimplicial_vertex_split`)** (inspired by Song 2026):
   For ALL `a, b` with `2 ≤ a ≤ b ≤ a + 2` and ALL `n ∈ ℕ`:
   if a graph `G` on `Fin n` has a **bisimplicial vertex** `v` (`N(v) = A ∪ B` for two cliques
   `A, B`) with `deg(v) ≥ a + b - 1`, then EITHER:
   - `G` contains a clique of size `b + 2` (impossible when `a = 3` and `ω(G) < a + b - 1`), OR
   - `N(v) ∪ {v}` splits into two **vertex-disjoint cliques** `S` (size `a`) and `T` (size `b`)!
   In particular, for `a = 3` and `b ∈ {3, 4, 5}`, NO counterexample with `ω(G) < b + 2` can
   contain a bisimplicial vertex of degree `≥ b + 2`.

2. **Claw-Free Outside-Neighborhood Clique & True-Twin `C_4` Obstruction**:
   - `claw_free_outside_nbrs_is_clique`: in EVERY claw-free graph `G` (all `n`), for every
     vertex `u` and every neighbor `w ∈ N(u)`, the outside neighborhood `N(w) ∩ B(u)` is a
     **clique**!
   - `claw_free_true_twin_outside_C4_in_complement`: if `u, a` are adjacent true twins
     (`N[u] = N[a]`) in a claw-free graph and `w ∈ N(u) \ {a}` has `≥ 2` neighbors in `B(u)`,
     then the complement of `G[N(w)]` contains an induced **`C_4`** (`u - b1 - a - b2 - u`),
     immediately ruling out `deg(w) = k + 1` in any `k`-chromatic double-critical graph (via
     `no_non_nbr_C4` from `Erdos628_delta_k_plus_1.lean`).

Pure-math, standard Lean 4 axioms only.
-/

open SimpleGraph Finset
open scoped Classical

namespace Erdos628BisimplicialAndClawFree

/-- A vertex `v` is claw-free if its neighborhood has no independent set of size `3`. -/
def ClawFree {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∀ w x y z : Fin n,
    G.Adj w x → G.Adj w y → G.Adj w z →
    x ≠ y → x ≠ z → y ≠ z →
    G.Adj x y ∨ G.Adj x z ∨ G.Adj y z

/-- Helper: given disjoint `X, Y, Z` where `X ∪ Z ∪ {v}` and `Y ∪ Z` are cliques (with `v ∉ X ∪ Y ∪ Z`),
if `a - 1 ≤ |X| + |Z|`, `b ≤ |Y| + |Z|`, and `a + b - 1 ≤ |X| + |Y| + |Z|`, then we can split
`Z` into `Z1 ⊔ Z2` to get vertex-disjoint cliques `S` of size `a` and `T` of size `b`. -/
private lemma split_two_cliques_with_center {n a b : ℕ} (ha : 1 ≤ a)
    (G : SimpleGraph (Fin n)) (v : Fin n) (A B : Finset (Fin n))
    (hA : G.IsClique (A : Set (Fin n))) (hB : G.IsClique (B : Set (Fin n)))
    (hvA : v ∉ A) (hvB : v ∉ B)
    (hv_adjA : ∀ x ∈ A, G.Adj v x)
    (hA_card : a - 1 ≤ A.card) (hB_card : b ≤ B.card)
    (hU_card : a + b - 1 ≤ (A ∪ B).card) :
    ∃ S T : Finset (Fin n), Disjoint S T ∧
      G.IsClique (S : Set (Fin n)) ∧ G.IsClique (T : Set (Fin n)) ∧
      S.card = a ∧ T.card = b := by
  let X := A \ B
  let Y := B \ A
  let Z := A ∩ B
  have hAZ : X.card + Z.card = A.card := Finset.card_sdiff_add_card_inter A B
  have hBZ : Y.card + Z.card = B.card := by
    have h1 := Finset.card_sdiff_add_card_inter B A
    rw [Finset.inter_comm] at h1; simpa [Y, Z] using h1
  have hUZ : X.card + Y.card + Z.card = (A ∪ B).card := by
    have h1 := Finset.card_union_add_card_inter A B
    have hZ : Z.card = (A ∩ B).card := rfl
    omega
  let k1 : ℕ := (a - 1) - X.card
  have hk1_le : k1 ≤ Z.card := by omega
  obtain ⟨Z1, hZ1_sub, hZ1_card⟩ := Finset.exists_subset_card_eq hk1_le
  let Z2 := Z \ Z1
  let S0 := insert v (X ∪ Z1)
  let T0 := Y ∪ Z2
  have hXZ1_subA : X ∪ Z1 ⊆ A := by
    intro x hx
    rcases Finset.mem_union.mp hx with hxX | hxZ1
    · exact (Finset.mem_sdiff.mp hxX).1
    · exact (Finset.mem_inter.mp (hZ1_sub hxZ1)).1
  have hYZ2_subB : Y ∪ Z2 ⊆ B := by
    intro x hx
    rcases Finset.mem_union.mp hx with hxY | hxZ2
    · exact (Finset.mem_sdiff.mp hxY).1
    · exact (Finset.mem_inter.mp (Finset.mem_sdiff.mp hxZ2).1).2
  have hdisj : Disjoint S0 T0 := by
    rw [Finset.disjoint_left]
    intro x hxS hxT
    rcases Finset.mem_insert.mp hxS with rfl | hxXZ1
    · exact hvB (hYZ2_subB hxT)
    · rcases Finset.mem_union.mp hxXZ1 with hxX | hxZ1
      · rcases Finset.mem_union.mp hxT with hxY | hxZ2
        · exact (Finset.mem_sdiff.mp hxX).2 (Finset.mem_sdiff.mp hxY).1
        · exact (Finset.mem_sdiff.mp hxX).2 (Finset.mem_inter.mp (Finset.mem_sdiff.mp hxZ2).1).2
      · rcases Finset.mem_union.mp hxT with hxY | hxZ2
        · exact (Finset.mem_sdiff.mp hxY).2 (Finset.mem_inter.mp (hZ1_sub hxZ1)).1
        · exact (Finset.mem_sdiff.mp hxZ2).2 hxZ1
  have hS0_clique : G.IsClique (S0 : Set (Fin n)) := by
    intro x hx y hy hxy
    simp only [Finset.mem_coe, S0, Finset.mem_insert] at hx hy
    rcases hx with rfl | hx'
    · rcases hy with rfl | hy'
      · exact absurd rfl hxy
      · exact hv_adjA y (hXZ1_subA hy')
    · rcases hy with rfl | hy'
      · exact (hv_adjA x (hXZ1_subA hx')).symm
      · exact hA (hXZ1_subA hx') (hXZ1_subA hy') hxy
  have hT0_clique : G.IsClique (T0 : Set (Fin n)) := fun x hx y hy hxy =>
    hB (hYZ2_subB hx) (hYZ2_subB hy) hxy
  have hdisj_XZ1 : Disjoint X Z1 := by
    rw [Finset.disjoint_left]; intro x hxX hxZ1
    exact (Finset.mem_sdiff.mp hxX).2 (Finset.mem_inter.mp (hZ1_sub hxZ1)).2
  have hdisj_YZ2 : Disjoint Y Z2 := by
    rw [Finset.disjoint_left]; intro x hxY hxZ2
    exact (Finset.mem_sdiff.mp hxY).2 (Finset.mem_inter.mp (Finset.mem_sdiff.mp hxZ2).1).1
  have hv_not_XZ1 : v ∉ X ∪ Z1 := fun h => hvA (hXZ1_subA h)
  have hS0_card : a ≤ S0.card := by
    simp only [S0]
    rw [Finset.card_insert_of_notMem hv_not_XZ1, Finset.card_union_of_disjoint hdisj_XZ1, hZ1_card]
    omega
  have hZ2_card : Z2.card = Z.card - k1 := by
    simp only [Z2]
    rw [Finset.card_sdiff_of_subset hZ1_sub, hZ1_card]
  have hT0_card : b ≤ T0.card := by
    simp only [T0]
    rw [Finset.card_union_of_disjoint hdisj_YZ2, hZ2_card]
    omega
  obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hS0_card
  obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq hT0_card
  exact ⟨S, T, Disjoint.mono hS_sub hT_sub hdisj,
    fun x hx y hy hxy => hS0_clique (hS_sub hx) (hS_sub hy) hxy,
    fun x hx y hy hxy => hT0_clique (hT_sub hx) (hT_sub hy) hxy,
    hS_card, hT_card⟩

/-- **Theorem 1 (`tihany_bisimplicial_vertex_split`)**:
For ALL `a, b` with `2 ≤ a ≤ b ≤ a + 2` and ALL `n ∈ ℕ`:
if `v` is a bisimplicial vertex (`N(v) = A ∪ B` with `A, B` cliques not containing `v`)
and `a + b - 1 ≤ (A ∪ B).card`, then EITHER `G` contains a clique of size `b + 2`,
OR `N(v) ∪ {v}` contains vertex-disjoint cliques `S` (size `a`) and `T` (size `b`). -/
theorem tihany_bisimplicial_vertex_split {n a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) (hba : b ≤ a + 2)
    (G : SimpleGraph (Fin n)) (v : Fin n) (A B : Finset (Fin n))
    (hA : G.IsClique (A : Set (Fin n))) (hB : G.IsClique (B : Set (Fin n)))
    (hvA : v ∉ A) (hvB : v ∉ B)
    (hv_adjA : ∀ x ∈ A, G.Adj v x) (hv_adjB : ∀ x ∈ B, G.Adj v x)
    (hdeg : a + b - 1 ≤ (A ∪ B).card) :
    (∃ K : Finset (Fin n), G.IsClique (K : Set (Fin n)) ∧ b + 2 ≤ K.card) ∨
    (∃ S T : Finset (Fin n), Disjoint S T ∧
      G.IsClique (S : Set (Fin n)) ∧ G.IsClique (T : Set (Fin n)) ∧
      S.card = a ∧ T.card = b) := by
  -- Helper when `A.card ≤ B.card`
  have hmain : ∀ (A' B' : Finset (Fin n)),
      G.IsClique (A' : Set (Fin n)) → G.IsClique (B' : Set (Fin n)) →
      v ∉ A' → v ∉ B' →
      (∀ x ∈ A', G.Adj v x) → (∀ x ∈ B', G.Adj v x) →
      a + b - 1 ≤ (A' ∪ B').card → A'.card ≤ B'.card →
      (∃ K : Finset (Fin n), G.IsClique (K : Set (Fin n)) ∧ b + 2 ≤ K.card) ∨
      (∃ S T : Finset (Fin n), Disjoint S T ∧
        G.IsClique (S : Set (Fin n)) ∧ G.IsClique (T : Set (Fin n)) ∧
        S.card = a ∧ T.card = b) := by
    intro A' B' hA' hB' hvA' hvB' hadjA' hadjB' hdeg' hle
    by_cases hAsmall : A'.card ≤ a - 2
    · left
      refine ⟨insert v B', ?_, ?_⟩
      · intro x hx y hy hxy
        simp only [Finset.mem_coe, Finset.mem_insert] at hx hy
        rcases hx with rfl | hx'
        · rcases hy with rfl | hy'
          · exact absurd rfl hxy
          · exact hadjB' y hy'
        · rcases hy with rfl | hy'
          · exact (hadjB' x hx').symm
          · exact hB' hx' hy' hxy
      · rw [Finset.card_insert_of_notMem hvB']
        have h1 := Finset.card_union_le A' B'
        omega
    · right
      have hAge : a - 1 ≤ A'.card := by omega
      have h1 := Finset.card_union_le A' B'
      by_cases hBge : b ≤ B'.card
      · exact split_two_cliques_with_center (by omega) G v A' B' hA' hB' hvA' hvB' hadjA'
          hAge hBge hdeg'
      · have hB_eq : B'.card = b - 1 := by omega
        have hA_ge_a : a ≤ A'.card := by omega
        obtain ⟨T, S, hdisj, hT, hS, hTc, hSc⟩ :=
          split_two_cliques_with_center (a := b) (b := a) (by omega) G v B' A' hB' hA' hvB' hvA' hadjB'
            (by omega) hA_ge_a (by rw [Finset.union_comm]; omega)
        exact ⟨S, T, hdisj.symm, hS, hT, hSc, hTc⟩
  by_cases hle : A.card ≤ B.card
  · exact hmain A B hA hB hvA hvB hv_adjA hv_adjB hdeg hle
  · exact hmain B A hB hA hvB hvA hv_adjB hv_adjA (by rw [Finset.union_comm]; exact hdeg) (by omega)

/-- **Theorem 2 (`claw_free_outside_nbrs_is_clique`)**:
In ANY claw-free graph `G` (all `n ∈ ℕ`), for EVERY vertex `u` and EVERY neighbor `w ∈ N(u)`,
the outside neighborhood `{b : Fin n | G.Adj w b ∧ b ≠ u ∧ ¬ G.Adj u b}` is a **CLIQUE**! -/
theorem claw_free_outside_nbrs_is_clique {n : ℕ} (G : SimpleGraph (Fin n))
    (hcf : ClawFree G) {u w : Fin n} (huw : G.Adj u w) :
    G.IsClique {b : Fin n | G.Adj w b ∧ b ≠ u ∧ ¬ G.Adj u b} := by
  intro b1 hb1 b2 hb2 hne
  rcases hcf w u b1 b2 huw.symm hb1.1 hb2.1 hb1.2.1.symm hb2.2.1.symm hne with h1 | h2 | h3
  · exact absurd h1 hb1.2.2
  · exact absurd h2 hb2.2.2
  · exact h3

/-- **Theorem 3 (`claw_free_true_twin_outside_C4_in_complement`)**:
In ANY claw-free graph `G` (all `n ∈ ℕ`), if `u, a` are adjacent true twins
(`G.Adj u a ∧ ∀ x, x ≠ u → x ≠ a → (G.Adj u x ↔ G.Adj a x)`), and `w ∈ N(u) \ {a}` has
two distinct neighbors `b1, b2 ∈ B(u)` (`b1, b2 ≠ u` and `¬ G.Adj u b1, ¬ G.Adj u b2`),
then `u, b1, a, b2` are FOUR distinct vertices in `N(w)` forming an **induced `C_4` in the
complement of `G[N(w)]`**!
(Immediately rules out `deg(w) = k + 1` in any `k`-chromatic double-critical graph via
`no_non_nbr_C4`!) -/
theorem claw_free_true_twin_outside_C4_in_complement {n : ℕ} (G : SimpleGraph (Fin n))
    (hcf : ClawFree G) {u a w b1 b2 : Fin n}
    (hua : G.Adj u a)
    (htwin : ∀ x : Fin n, x ≠ u → x ≠ a → (G.Adj u x ↔ G.Adj a x))
    (huw : G.Adj u w) (hwa : w ≠ a)
    (hwb1 : G.Adj w b1) (hb1u : b1 ≠ u) (hub1 : ¬ G.Adj u b1)
    (hwb2 : G.Adj w b2) (hb2u : b2 ≠ u) (hub2 : ¬ G.Adj u b2)
    (hb12 : b1 ≠ b2) :
    -- All four lie in N(w):
    G.Adj w u ∧ G.Adj w a ∧ G.Adj w b1 ∧ G.Adj w b2 ∧
    -- Distinct opposite pairs:
    u ≠ a ∧ b1 ≠ b2 ∧
    -- Four non-edges forming C_4 in complement of G[N(w)]:
    ¬ G.Adj u b1 ∧ ¬ G.Adj b1 a ∧ ¬ G.Adj a b2 ∧ ¬ G.Adj b2 u ∧
    -- Two chords (edges in G, so INDUCED C_4 in complement):
    G.Adj u a ∧ G.Adj b1 b2 := by
  have haw : G.Adj a w := (htwin w huw.ne.symm hwa).mp huw
  have hb1a : b1 ≠ a := fun h => hub1 (h ▸ hua)
  have hb2a : b2 ≠ a := fun h => hub2 (h ▸ hua)
  have hab1 : ¬ G.Adj a b1 := fun h => hub1 ((htwin b1 hb1u hb1a).mpr h)
  have hab2 : ¬ G.Adj a b2 := fun h => hub2 ((htwin b2 hb2u hb2a).mpr h)
  have hclq := claw_free_outside_nbrs_is_clique G hcf huw
  have hb1b2_adj : G.Adj b1 b2 := hclq ⟨hwb1, hb1u, hub1⟩ ⟨hwb2, hb2u, hub2⟩ hb12
  exact ⟨huw.symm, haw.symm, hwb1, hwb2, hua.ne, hb12,
    hub1, fun h => hab1 h.symm, hab2, fun h => hub2 h.symm, hua, hb1b2_adj⟩

end Erdos628BisimplicialAndClawFree
