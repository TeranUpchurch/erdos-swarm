import Mathlib

-- General (a, b) Sub-Tihany Partition & Vertex-Criticality Reduction (Erdős Problem #628):
--   1. (sub_tihany_split): For ALL k, a, b with 1 ≤ a, 1 ≤ b, a + b ≤ k, EVERY k-chromatic
--      graph G (NO clique-free assumption needed!) splits into vertex-disjoint induced subgraphs
--      S and Sᶜ with `¬ (G.induce S).Colorable (a - 1)` and `¬ (G.induce Sᶜ).Colorable (b - 1)`!
--   2. (six_chromatic_splits_3_3): Corollary — every 6-chromatic graph splits (3, 3) (two
--      vertex-disjoint non-bipartite induced subgraphs, hence two vertex-disjoint odd cycles!).
--   3. (split_lift_of_subset): Monotonicity — if an induced subgraph G[U] splits (a, b), then
--      G itself splits (a, b) (justifying the reduction to k-vertex-critical graphs!).

namespace Erdos628TihanySubcriticalSplit

open SimpleGraph
open scoped Classical

/-- **Theorem 1 (`sub_tihany_split`)**:
If `G` is `k`-colorable and NOT `(k - 1)`-colorable, and `1 ≤ a`, `1 ≤ b`, `a + b ≤ k`, then
there exists a subset `S : Set (Fin n)` such that `G[S]` is not `(a - 1)`-colorable and `G[Sᶜ]`
is not `(b - 1)`-colorable! -/
theorem sub_tihany_split {n k a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a + b ≤ k)
    (G : SimpleGraph (Fin n))
    (hcol : G.Colorable k) (hnot : ¬ G.Colorable (k - 1)) :
    ∃ S : Set (Fin n),
      ¬ (G.induce S).Colorable (a - 1) ∧ ¬ (G.induce Sᶜ).Colorable (b - 1) := by
  obtain ⟨c⟩ := hcol
  let S : Set (Fin n) := {v : Fin n | (c v).val < a}
  refine ⟨S, ?_, ?_⟩
  · -- If `G[S]` were `(a - 1)`-colorable, recoloring `S` with `0..(a-2)` and `Sᶜ` with `(a-1)..(k-2)`
    -- would give a proper `(k - 1)`-coloring of `G`!
    rintro ⟨cS⟩
    apply hnot
    let d : Fin n → Fin (k - 1) := fun v =>
      if hv : v ∈ S then ⟨(cS ⟨v, hv⟩).val, by have := (cS ⟨v, hv⟩).isLt; omega⟩
      else ⟨(c v).val - 1, by
        have hge : a ≤ (c v).val := by
          change ¬ (c v).val < a at hv; omega
        have hlt := (c v).isLt; omega⟩
    refine ⟨Coloring.mk d ?_⟩
    intro p q hpq
    by_cases hp : p ∈ S
    · by_cases hq : q ∈ S
      · dsimp only [d]; rw [dif_pos hp, dif_pos hq]
        intro he; have hv := congrArg Fin.val he; dsimp at hv
        exact cS.valid (show (G.induce S).Adj ⟨p, hp⟩ ⟨q, hq⟩ from hpq) (Fin.ext hv)
      · dsimp only [d]; rw [dif_pos hp, dif_neg hq]
        intro he; have hv := congrArg Fin.val he; dsimp at hv
        have hlt := (cS ⟨p, hp⟩).isLt
        have hge : a ≤ (c q).val := by change ¬ (c q).val < a at hq; omega
        omega
    · by_cases hq : q ∈ S
      · dsimp only [d]; rw [dif_neg hp, dif_pos hq]
        intro he; have hv := congrArg Fin.val he; dsimp at hv
        have hlt := (cS ⟨q, hq⟩).isLt
        have hge : a ≤ (c p).val := by change ¬ (c p).val < a at hp; omega
        omega
      · dsimp only [d]; rw [dif_neg hp, dif_neg hq]
        intro he; have hv := congrArg Fin.val he; dsimp at hv
        have hp_ge : a ≤ (c p).val := by change ¬ (c p).val < a at hp; omega
        have hq_ge : a ≤ (c q).val := by change ¬ (c q).val < a at hq; omega
        exact c.valid hpq (Fin.ext (by omega))
  · -- Symmetrically, if `G[Sᶜ]` were `(b - 1)`-colorable, color `S` with `0..(a-1)` and `Sᶜ` with
    -- `a..(a + b - 2) ⊆ Fin (k - 1)`!
    rintro ⟨cSc⟩
    apply hnot
    let d : Fin n → Fin (k - 1) := fun v =>
      if hv : v ∈ S then ⟨(c v).val, by change (c v).val < a at hv; omega⟩
      else ⟨a + (cSc ⟨v, hv⟩).val, by have := (cSc ⟨v, hv⟩).isLt; omega⟩
    refine ⟨Coloring.mk d ?_⟩
    intro p q hpq
    by_cases hp : p ∈ S
    · by_cases hq : q ∈ S
      · dsimp only [d]; rw [dif_pos hp, dif_pos hq]
        intro he; have hv := congrArg Fin.val he; dsimp at hv
        exact c.valid hpq (Fin.ext hv)
      · dsimp only [d]; rw [dif_pos hp, dif_neg hq]
        intro he; have hv := congrArg Fin.val he; dsimp at hv
        have hlt : (c p).val < a := hp
        omega
    · by_cases hq : q ∈ S
      · dsimp only [d]; rw [dif_neg hp, dif_pos hq]
        intro he; have hv := congrArg Fin.val he; dsimp at hv
        have hlt : (c q).val < a := hq
        omega
      · dsimp only [d]; rw [dif_neg hp, dif_neg hq]
        intro he; have hv := congrArg Fin.val he; dsimp at hv
        exact cSc.valid (show (G.induce Sᶜ).Adj ⟨p, hp⟩ ⟨q, hq⟩ from hpq) (Fin.ext (by omega))

/-- **Corollary (`six_chromatic_splits_3_3`)**:
Every `6`-chromatic graph splits into two vertex-disjoint non-bipartite induced subgraphs! -/
theorem six_chromatic_splits_3_3 {n : ℕ} (G : SimpleGraph (Fin n))
    (hcol : G.Colorable 6) (hnot : ¬ G.Colorable 5) :
    ∃ S : Set (Fin n),
      ¬ (G.induce S).Colorable 2 ∧ ¬ (G.induce Sᶜ).Colorable 2 :=
  sub_tihany_split (a := 3) (b := 3) (by omega) (by omega) (by omega) G hcol hnot

/-- **Theorem 2 (`split_lift_of_subset`)**:
Monotonicity of Tihany splits: if `S₁ ⊆ U` and `S₂ ⊆ U` are disjoint with `G[S₁]` not
`(a - 1)`-colorable and `G[S₂]` not `(b - 1)`-colorable, then `S₁` splits the entire graph `G`! -/
theorem split_lift_of_subset {n a b : ℕ} (G : SimpleGraph (Fin n))
    {S₁ S₂ : Set (Fin n)} (hdisj : Disjoint S₁ S₂)
    (h1 : ¬ (G.induce S₁).Colorable (a - 1))
    (h2 : ¬ (G.induce S₂).Colorable (b - 1)) :
    ∃ S : Set (Fin n),
      ¬ (G.induce S).Colorable (a - 1) ∧ ¬ (G.induce Sᶜ).Colorable (b - 1) := by
  refine ⟨S₁, h1, ?_⟩
  rintro ⟨c⟩
  apply h2
  have hsub : S₂ ⊆ S₁ᶜ := hdisj.subset_compl_left
  refine ⟨Coloring.mk (fun v => c ⟨v.1, hsub v.2⟩) ?_⟩
  intro x y hxy
  exact c.valid (show (G.induce S₁ᶜ).Adj ⟨x.1, hsub x.2⟩ ⟨y.1, hsub y.2⟩ from hxy)

end Erdos628TihanySubcriticalSplit
