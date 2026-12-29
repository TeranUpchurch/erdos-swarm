import Mathlib

/-!
# Erdős Problem #628 — General-`k` Outside-Vertex Non-Adjacency & Maximum-Degree Bound

For ANY `k`-chromatic double-critical graph `G` (`k ≥ 4`, all `n ∈ ℕ`) with no
isolated vertices (every vertex has at least one neighbor) and ANY pair of
distinct non-adjacent vertices `u, b`:

1. `dc_outside_misses_two_nbrs`: `b` is non-adjacent to at least `2` neighbors of `u`:
   `2 ≤ (Finset.univ.filter (fun w => G.Adj u w ∧ ¬ G.Adj b w)).card`.
2. `dc_outside_min_deg_ge_2`: Swapping `u` and `b`, `b` has at least `2` neighbors
   in `B(u) = {x | x ≠ u ∧ ¬ G.Adj u x}` (`δ(G[B(u)]) ≥ 2`, one-line corollary!).
3. `dc_outside_miss_two_edge_conflict`: No edge `b₁ b₂` in `B(u)` can miss the
   exact same pair `{w₁, w₂} ⊆ N(u)`.
4. `dc_non_apex_deg_le_n_sub_4`: Every vertex `b` that has at least one non-neighbor
   `u ≠ b` (with `u` non-isolated) satisfies `deg(b) + 4 ≤ n` (i.e. `Δ ≤ n - 4`).

All proofs are 100% pure-math, general-`k`, all-`n`, standard Lean 4 axioms only.
-/

open SimpleGraph Finset
open scoped Classical

namespace Erdos628DCOutsideMiss

/-- Every color in `Fin (k - 2)` appears on `N(u) \ {w}` in any `(k - 2)`-coloring
    of `G - {u, w}` when `G` is not `(k - 1)`-colorable and `G.Adj u w`. -/
lemma tight_edge_all_colors {n k : ℕ} (hk : 3 ≤ k)
    (G : SimpleGraph (Fin n))
    (hchi : ¬ G.Colorable (k - 1))
    {u w : Fin n} (huw : G.Adj u w)
    (c : (G.induce {x : Fin n | x ≠ u ∧ x ≠ w}).Coloring (Fin (k - 2)))
    (col : Fin (k - 2)) :
    ∃ x : Fin n, ∃ hxu : x ≠ u, ∃ hxw : x ≠ w,
      G.Adj u x ∧ c ⟨x, ⟨hxu, hxw⟩⟩ = col := by
  by_contra hnone
  push Not at hnone
  have hcol : G.Colorable (k - 1) := by
    let f : Fin n → Fin (k - 1) := fun v =>
      if hv_u : v = u then ⟨col.val, by have := col.isLt; omega⟩
      else if hv_w : v = w then ⟨k - 2, by omega⟩
      else ⟨(c ⟨v, ⟨hv_u, hv_w⟩⟩).val, by have := (c ⟨v, ⟨hv_u, hv_w⟩⟩).isLt; omega⟩
    have hfu : f u = ⟨col.val, by have := col.isLt; omega⟩ := by simp [f]
    have hfw : f w = ⟨k - 2, by omega⟩ := by simp [f, huw.ne.symm]
    have hfo : ∀ (v : Fin n) (hvu : v ≠ u) (hvw : v ≠ w),
        f v = ⟨(c ⟨v, ⟨hvu, hvw⟩⟩).val, by have := (c ⟨v, ⟨hvu, hvw⟩⟩).isLt; omega⟩ := by
      intro v hvu hvw; simp [f, hvu, hvw]
    refine ⟨SimpleGraph.Coloring.mk f ?_⟩
    intro x y hxy
    by_cases hxu : x = u
    · subst hxu
      rw [hfu]
      by_cases hyw : y = w
      · subst hyw; rw [hfw]; intro heq
        have hv := congrArg Fin.val heq; dsimp at hv; have := col.isLt; omega
      · rw [hfo y hxy.ne.symm hyw]; intro heq
        have hv := congrArg Fin.val heq; dsimp at hv
        exact hnone y hxy.ne.symm hyw hxy (Fin.ext hv.symm)
    · by_cases hyu : y = u
      · subst hyu
        rw [hfu]
        by_cases hxw : x = w
        · subst hxw; rw [hfw]; intro heq
          have hv := congrArg Fin.val heq; dsimp at hv; have := col.isLt; omega
        · rw [hfo x hxu hxw]; intro heq
          have hv := congrArg Fin.val heq; dsimp at hv
          exact hnone x hxu hxw hxy.symm (Fin.ext hv)
      · by_cases hxw : x = w
        · subst hxw
          rw [hfw, hfo y hyu hxy.ne.symm]; intro heq
          have hv := congrArg Fin.val heq; dsimp at hv
          have := (c ⟨y, ⟨hyu, hxy.ne.symm⟩⟩).isLt; omega
        · by_cases hyw : y = w
          · subst hyw
            rw [hfw, hfo x hxu hxw]; intro heq
            have hv := congrArg Fin.val heq; dsimp at hv
            have := (c ⟨x, ⟨hxu, hxw⟩⟩).isLt; omega
          · rw [hfo x hxu hxw, hfo y hyu hyw]; intro heq
            have hv := congrArg Fin.val heq; dsimp at hv
            exact c.valid (show (G.induce {x : Fin n | x ≠ u ∧ x ≠ w}).Adj ⟨x, ⟨hxu, hxw⟩⟩ ⟨y, ⟨hyu, hyw⟩⟩ from hxy)
              (Fin.ext hv)
  exact hchi hcol

/-- In any `k`-chromatic double-critical graph (`k ≥ 4`), if `u` has at least one
    neighbor and `b ≠ u` is non-adjacent to `u`, then `b` misses at least `2`
    neighbors of `u`: `|N(u) \ N(b)| ≥ 2`. -/
theorem dc_outside_misses_two_nbrs {n k : ℕ} (hk : 4 ≤ k)
    (G : SimpleGraph (Fin n))
    (hchi : ¬ G.Colorable (k - 1))
    (hdc : ∀ u v : Fin n, G.Adj u v →
      (G.induce {x : Fin n | x ≠ u ∧ x ≠ v}).Colorable (k - 2))
    {u b : Fin n} (hbu : b ≠ u) (hnb : ¬ G.Adj u b)
    (hu_nbr : ∃ w : Fin n, G.Adj u w) :
    2 ≤ (Finset.univ.filter (fun w => G.Adj u w ∧ ¬ G.Adj b w)).card := by
  let M : Finset (Fin n) := Finset.univ.filter (fun w => G.Adj u w ∧ ¬ G.Adj b w)
  change 2 ≤ M.card
  by_contra hlt
  push Not at hlt
  have hchoose : ∃ w : Fin n, G.Adj u w ∧ ∀ x : Fin n, G.Adj u x → x ≠ w → G.Adj b x := by
    by_cases hM : M.Nonempty
    · rcases hM with ⟨w, hwM⟩
      have hw_mem := hwM
      simp only [M, Finset.mem_filter, Finset.mem_univ, true_and] at hw_mem
      refine ⟨w, hw_mem.1, ?_⟩
      intro x hux hxw
      by_contra hnbx
      have hxM : x ∈ M := by
        simp only [M, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hux, hnbx⟩
      have hpair : ({w, x} : Finset (Fin n)) ⊆ M := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      have h2 : 2 ≤ M.card := by
        calc 2 = ({w, x} : Finset (Fin n)).card := (Finset.card_pair hxw.symm).symm
          _ ≤ M.card := Finset.card_le_card hpair
      omega
    · rcases hu_nbr with ⟨w, huw⟩
      refine ⟨w, huw, ?_⟩
      intro x hux _
      by_contra hnbx
      exact hM ⟨x, by simp [M, hux, hnbx]⟩
  rcases hchoose with ⟨w, huw, hall⟩
  rcases hdc u w huw with ⟨c⟩
  have hbw : b ≠ w := fun h => hnb (h ▸ huw)
  rcases tight_edge_all_colors (by omega) G hchi huw c (c ⟨b, ⟨hbu, hbw⟩⟩) with
    ⟨x, hxu, hxw, hux, hcx⟩
  have hbx : G.Adj b x := hall x hux hxw
  exact c.valid (show (G.induce {x : Fin n | x ≠ u ∧ x ≠ w}).Adj ⟨b, ⟨hbu, hbw⟩⟩ ⟨x, ⟨hxu, hxw⟩⟩ from hbx) hcx.symm

/-- One-line corollary: for any non-adjacent `u, b` (with `b` non-isolated),
    `b` has at least `2` neighbors in `B(u) = {x | x ≠ u ∧ ¬ G.Adj u x}` (`δ(G[B(u)]) ≥ 2`). -/
theorem dc_outside_min_deg_ge_2 {n k : ℕ} (hk : 4 ≤ k)
    (G : SimpleGraph (Fin n))
    (hchi : ¬ G.Colorable (k - 1))
    (hdc : ∀ u v : Fin n, G.Adj u v →
      (G.induce {x : Fin n | x ≠ u ∧ x ≠ v}).Colorable (k - 2))
    {u b : Fin n} (hbu : b ≠ u) (hnb : ¬ G.Adj u b)
    (hb_nbr : ∃ w : Fin n, G.Adj b w) :
    2 ≤ (Finset.univ.filter (fun w => G.Adj b w ∧ w ≠ u ∧ ¬ G.Adj u w)).card := by
  have h := dc_outside_misses_two_nbrs hk G hchi hdc hbu.symm (fun h => hnb h.symm) hb_nbr
  convert h using 2
  ext w
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hbw, _, hnuw⟩; exact ⟨hbw, hnuw⟩
  · rintro ⟨hbw, hnuw⟩; exact ⟨hbw, fun h => hnb (h ▸ hbw.symm), hnuw⟩

/-- No edge `b₁ b₂` in `B(u)` can miss the exact same pair `{w₁, w₂} ⊆ N(u)`. -/
theorem dc_outside_miss_two_edge_conflict {n k : ℕ} (hk : 4 ≤ k)
    (G : SimpleGraph (Fin n))
    (hchi : ¬ G.Colorable (k - 1))
    (hdc : ∀ u v : Fin n, G.Adj u v →
      (G.induce {x : Fin n | x ≠ u ∧ x ≠ v}).Colorable (k - 2))
    {u b₁ b₂ w₁ w₂ : Fin n}
    (hb₁u : b₁ ≠ u) (hnb₁ : ¬ G.Adj u b₁)
    (hb₂u : b₂ ≠ u) (hnb₂ : ¬ G.Adj u b₂)
    (hb₁₂ : G.Adj b₁ b₂)
    (huw₁ : G.Adj u w₁)
    (hall₁ : ∀ x : Fin n, G.Adj u x → x ≠ w₁ → x ≠ w₂ → G.Adj b₁ x)
    (hall₂ : ∀ x : Fin n, G.Adj u x → x ≠ w₁ → x ≠ w₂ → G.Adj b₂ x) :
    False := by
  rcases hdc u w₁ huw₁ with ⟨c⟩
  have hb₁w₁ : b₁ ≠ w₁ := fun h => hnb₁ (h ▸ huw₁)
  have hb₂w₁ : b₂ ≠ w₁ := fun h => hnb₂ (h ▸ huw₁)
  rcases tight_edge_all_colors (by omega) G hchi huw₁ c (c ⟨b₁, ⟨hb₁u, hb₁w₁⟩⟩) with
    ⟨x₁, hx₁u, hx₁w₁, hux₁, hcx₁⟩
  have hx₁_eq : x₁ = w₂ := by
    by_contra hne
    exact c.valid
      (show (G.induce {x : Fin n | x ≠ u ∧ x ≠ w₁}).Adj ⟨b₁, ⟨hb₁u, hb₁w₁⟩⟩ ⟨x₁, ⟨hx₁u, hx₁w₁⟩⟩
        from hall₁ x₁ hux₁ hx₁w₁ hne) hcx₁.symm
  rcases tight_edge_all_colors (by omega) G hchi huw₁ c (c ⟨b₂, ⟨hb₂u, hb₂w₁⟩⟩) with
    ⟨x₂, hx₂u, hx₂w₁, hux₂, hcx₂⟩
  have hx₂_eq : x₂ = w₂ := by
    by_contra hne
    exact c.valid
      (show (G.induce {x : Fin n | x ≠ u ∧ x ≠ w₁}).Adj ⟨b₂, ⟨hb₂u, hb₂w₁⟩⟩ ⟨x₂, ⟨hx₂u, hx₂w₁⟩⟩
        from hall₂ x₂ hux₂ hx₂w₁ hne) hcx₂.symm
  have hx_sub : (⟨x₁, ⟨hx₁u, hx₁w₁⟩⟩ : {x : Fin n // x ≠ u ∧ x ≠ w₁}) = ⟨x₂, ⟨hx₂u, hx₂w₁⟩⟩ :=
    Subtype.ext (hx₁_eq.trans hx₂_eq.symm)
  have hcb_eq : c ⟨b₁, ⟨hb₁u, hb₁w₁⟩⟩ = c ⟨b₂, ⟨hb₂u, hb₂w₁⟩⟩ := by
    rw [← hcx₁, hx_sub, hcx₂]
  exact c.valid
    (show (G.induce {x : Fin n | x ≠ u ∧ x ≠ w₁}).Adj ⟨b₁, ⟨hb₁u, hb₁w₁⟩⟩ ⟨b₂, ⟨hb₂u, hb₂w₁⟩⟩ from hb₁₂)
    hcb_eq

/-- Maximum-degree / order bound: every vertex `b` with at least one non-neighbor
    `u ≠ b` (having at least one neighbor) satisfies `deg(b) + 4 ≤ n` (i.e. `deg(b) ≤ n - 4`). -/
theorem dc_non_apex_deg_le_n_sub_4 {n k : ℕ} (hk : 4 ≤ k)
    (G : SimpleGraph (Fin n))
    (hchi : ¬ G.Colorable (k - 1))
    (hdc : ∀ u v : Fin n, G.Adj u v →
      (G.induce {x : Fin n | x ≠ u ∧ x ≠ v}).Colorable (k - 2))
    {u b : Fin n} (hbu : b ≠ u) (hnb : ¬ G.Adj u b)
    (hu_nbr : ∃ w : Fin n, G.Adj u w) :
    (Finset.univ.filter (fun v => G.Adj b v)).card + 4 ≤ n := by
  let M : Finset (Fin n) := Finset.univ.filter (fun w => G.Adj u w ∧ ¬ G.Adj b w)
  have hM2 : 2 ≤ M.card := dc_outside_misses_two_nbrs hk G hchi hdc hbu hnb hu_nbr
  let N_b : Finset (Fin n) := Finset.univ.filter (fun v => G.Adj b v)
  let nonN : Finset (Fin n) := insert b (insert u M)
  have hu_not_M : u ∉ M := by simp [M]
  have hb_not_M : b ∉ M := by simp [M, hnb]
  have hnonN_card : 4 ≤ nonN.card := by
    rw [Finset.card_insert_of_notMem (by simp [hbu, hb_not_M]),
        Finset.card_insert_of_notMem hu_not_M]
    omega
  have hdisj : Disjoint N_b nonN := by
    rw [Finset.disjoint_left]
    intro x hxN hxnon
    simp only [N_b, Finset.mem_filter, Finset.mem_univ, true_and] at hxN
    simp only [nonN, Finset.mem_insert] at hxnon
    rcases hxnon with rfl | rfl | hxM
    · exact hxN.ne rfl
    · exact hnb hxN.symm
    · simp only [M, Finset.mem_filter, Finset.mem_univ, true_and] at hxM
      exact hxM.2 hxN
  have hsum : N_b.card + nonN.card ≤ n := by
    calc N_b.card + nonN.card = (N_b ∪ nonN).card := (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = n := by simp
  change N_b.card + 4 ≤ n
  omega

end Erdos628DCOutsideMiss
