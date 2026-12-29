import Mathlib

-- General-k Vertex-Critical Subgraph Reduction for Erdős Problem #628 (BOTH R1.H1 & R1.H2):
--
-- For ALL `k ≥ 2` and ALL `n ∈ ℕ`:
--   1. (exists_k_critical_subset): Every `k`-chromatic graph (`¬ G.Colorable (k - 1)`) contains a
--      vertex-minimal `k`-critical induced subgraph `S : Finset (Fin n)` (`¬ G[S].Colorable (k - 1)`
--      and `∀ v ∈ S, G[S \ {v}].Colorable (k - 1)`).
--   2. (critical_min_deg): Every `k`-critical graph `H` satisfies `δ(H) ≥ k - 1`.
--   3. (critical_no_dominated_vertex): Every `k`-critical graph `H` has NO dominated vertex
--      (`u ≠ w` with `N(w) ⊆ N(u)`).
--   4. (tihany_reduces_to_critical): Any counterexample to Erdős–Lovász Tihany for `(a, b)`
--      contains an `(a + b - 1)`-critical counterexample `S : Finset (Fin n)` (with `δ ≥ a + b - 2`
--      and no dominated vertices).

namespace Erdos628CriticalReduction

open Finset SimpleGraph
open scoped Classical

/-- **Theorem 1 (`exists_k_critical_subset`)**:
Every graph `G : SimpleGraph (Fin n)` with `¬ G.Colorable (k - 1)` contains a vertex subset
`S : Finset (Fin n)` that is `k`-critical (`¬ G[S].Colorable (k - 1)` and
`∀ v ∈ S, G[S \ {v}].Colorable (k - 1)`). -/
theorem exists_k_critical_subset {n k : ℕ} (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (k - 1)) :
    ∃ S : Finset (Fin n),
      ¬ (G.induce (S : Set (Fin n))).Colorable (k - 1) ∧
      ∀ v ∈ S, (G.induce ((S.erase v : Finset (Fin n)) : Set (Fin n))).Colorable (k - 1) := by
  let P : Finset (Finset (Fin n)) :=
    Finset.univ.powerset.filter (fun S => ¬ (G.induce (S : Set (Fin n))).Colorable (k - 1))
  have huniv_mem : Finset.univ ∈ P := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
    rintro ⟨c⟩
    apply hnot
    refine ⟨Coloring.mk (fun v => c ⟨v, Finset.mem_univ v⟩) ?_⟩
    intro u v huv
    exact c.valid (show (G.induce ((Finset.univ : Finset (Fin n)) : Set (Fin n))).Adj ⟨u, Finset.mem_univ u⟩ ⟨v, Finset.mem_univ v⟩ from huv)
  obtain ⟨S, hSP, hSmin⟩ := Finset.exists_min_image P Finset.card ⟨Finset.univ, huniv_mem⟩
  have hSnot : ¬ (G.induce (S : Set (Fin n))).Colorable (k - 1) := (Finset.mem_filter.mp hSP).2
  refine ⟨S, hSnot, ?_⟩
  intro v hv
  by_contra hbad
  have hmem : S.erase v ∈ P :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), hbad⟩
  have hle := hSmin (S.erase v) hmem
  have hlt : (S.erase v).card < S.card := Finset.card_erase_lt_of_mem hv
  omega

/-- **Theorem 2 (`critical_min_deg`)**:
Every `k`-critical graph `H : SimpleGraph (Fin m)` satisfies `δ(H) ≥ k - 1`. -/
theorem critical_min_deg {m k : ℕ} (H : SimpleGraph (Fin m))
    (hnot : ¬ H.Colorable (k - 1))
    (hcrit : ∀ v : Fin m, (H.induce ({v} : Set (Fin m))ᶜ).Colorable (k - 1))
    (v : Fin m) :
    k - 1 ≤ (Finset.univ.filter (fun w : Fin m => H.Adj v w)).card := by
  by_contra hlt
  push Not at hlt
  obtain ⟨c⟩ := hcrit v
  let Nv := Finset.univ.filter (fun w : Fin m => H.Adj v w)
  have hNv_in : ∀ w : Fin m, w ∈ Nv → w ∈ ({v} : Set (Fin m))ᶜ := by
    intro w hw hmem
    have hvw : H.Adj v w := (Finset.mem_filter.mp hw).2
    exact hvw.ne.symm (Set.mem_singleton_iff.mp hmem)
  let used : Finset (Fin (k - 1)) :=
    Nv.attach.image (fun w => c ⟨w.1, hNv_in w.1 w.2⟩)
  have hused_lt : used.card < (Finset.univ : Finset (Fin (k - 1))).card := by
    have h1 : used.card ≤ Nv.attach.card := Finset.card_image_le
    rw [Finset.card_attach] at h1
    rw [Finset.card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt h1 hlt
  have hne : (Finset.univ \ used).Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
    omega
  obtain ⟨col, hcol⟩ := hne
  have hcol_unused : col ∉ used := (Finset.mem_sdiff.mp hcol).2
  apply hnot
  let d : Fin m → Fin (k - 1) := fun x =>
    if hx : x ∈ ({v} : Set (Fin m))ᶜ then c ⟨x, hx⟩ else col
  refine ⟨Coloring.mk d ?_⟩
  intro p q hpq
  by_cases hpv : p = v
  · have hq_in : q ∈ ({v} : Set (Fin m))ᶜ := by simp [hpv ▸ hpq.ne.symm]
    have hp_not : p ∉ ({v} : Set (Fin m))ᶜ := by simp [hpv]
    dsimp only [d]; rw [dif_neg hp_not, dif_pos hq_in]
    intro heq
    apply hcol_unused
    rw [heq]
    have hqNv : q ∈ Nv := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpv ▸ hpq⟩
    exact Finset.mem_image.mpr ⟨⟨q, hqNv⟩, Finset.mem_attach _ _, rfl⟩
  · by_cases hqv : q = v
    · have hp_in : p ∈ ({v} : Set (Fin m))ᶜ := by simp [hpv]
      have hq_not : q ∉ ({v} : Set (Fin m))ᶜ := by simp [hqv]
      dsimp only [d]; rw [dif_pos hp_in, dif_neg hq_not]
      intro heq
      apply hcol_unused
      rw [← heq]
      have hpNv : p ∈ Nv := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqv ▸ hpq.symm⟩
      exact Finset.mem_image.mpr ⟨⟨p, hpNv⟩, Finset.mem_attach _ _, rfl⟩
    · have hp_in : p ∈ ({v} : Set (Fin m))ᶜ := by simp [hpv]
      have hq_in : q ∈ ({v} : Set (Fin m))ᶜ := by simp [hqv]
      dsimp only [d]; rw [dif_pos hp_in, dif_pos hq_in]
      exact c.valid (show (H.induce ({v} : Set (Fin m))ᶜ).Adj ⟨p, hp_in⟩ ⟨q, hq_in⟩ from hpq)

/-- **Theorem 3 (`critical_no_dominated_vertex`)**:
Every `k`-critical graph `H : SimpleGraph (Fin m)` has NO dominated vertex (`u ≠ w` with `N(w) ⊆ N(u)`). -/
theorem critical_no_dominated_vertex {m k : ℕ} (H : SimpleGraph (Fin m))
    (hnot : ¬ H.Colorable (k - 1))
    (hcrit : ∀ v : Fin m, (H.induce ({v} : Set (Fin m))ᶜ).Colorable (k - 1))
    {u w : Fin m} (huw : u ≠ w)
    (hdom : ∀ x : Fin m, H.Adj w x → H.Adj u x) : False := by
  obtain ⟨c⟩ := hcrit w
  have hu_in : u ∈ ({w} : Set (Fin m))ᶜ := by simp [huw]
  apply hnot
  let d : Fin m → Fin (k - 1) := fun x =>
    if hx : x ∈ ({w} : Set (Fin m))ᶜ then c ⟨x, hx⟩ else c ⟨u, hu_in⟩
  refine ⟨Coloring.mk d ?_⟩
  intro p q hpq
  by_cases hpw : p = w
  · have hq_in : q ∈ ({w} : Set (Fin m))ᶜ := by simp [hpw ▸ hpq.ne.symm]
    have hp_not : p ∉ ({w} : Set (Fin m))ᶜ := by simp [hpw]
    dsimp only [d]; rw [dif_neg hp_not, dif_pos hq_in]
    exact c.valid (show (H.induce ({w} : Set (Fin m))ᶜ).Adj ⟨u, hu_in⟩ ⟨q, hq_in⟩ from hdom q (hpw ▸ hpq))
  · by_cases hqw : q = w
    · have hp_in : p ∈ ({w} : Set (Fin m))ᶜ := by simp [hpw]
      have hq_not : q ∉ ({w} : Set (Fin m))ᶜ := by simp [hqw]
      dsimp only [d]; rw [dif_pos hp_in, dif_neg hq_not]
      exact (c.valid (show (H.induce ({w} : Set (Fin m))ᶜ).Adj ⟨u, hu_in⟩ ⟨p, hp_in⟩ from hdom p (hqw ▸ hpq.symm))).symm
    · have hp_in : p ∈ ({w} : Set (Fin m))ᶜ := by simp [hpw]
      have hq_in : q ∈ ({w} : Set (Fin m))ᶜ := by simp [hqw]
      dsimp only [d]; rw [dif_pos hp_in, dif_pos hq_in]
      exact c.valid (show (H.induce ({w} : Set (Fin m))ᶜ).Adj ⟨p, hp_in⟩ ⟨q, hq_in⟩ from hpq)

/-- **Theorem 4 (`tihany_reduces_to_critical`)**:
Any counterexample `G` to the Erdős–Lovász Tihany conjecture for `(a, b)` contains an
`(a + b - 1)`-critical induced counterexample `S : Finset (Fin n)`! -/
theorem tihany_reduces_to_critical {n a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (a + b - 2))
    (hno_split : ∀ A B : Set (Fin n), Disjoint A B →
      (G.induce A).Colorable (a - 1) ∨ (G.induce B).Colorable (b - 1)) :
    ∃ S : Finset (Fin n),
      ¬ (G.induce (S : Set (Fin n))).Colorable (a + b - 2) ∧
      (∀ v ∈ S, (G.induce ((S.erase v : Finset (Fin n)) : Set (Fin n))).Colorable (a + b - 2)) ∧
      (∀ A B : Set ↥(S : Set (Fin n)), Disjoint A B →
        ((G.induce (S : Set (Fin n))).induce A).Colorable (a - 1) ∨
        ((G.induce (S : Set (Fin n))).induce B).Colorable (b - 1)) := by
  have hsub : a + b - 1 - 1 = a + b - 2 := by omega
  obtain ⟨S, hSnot, hScrit⟩ := exists_k_critical_subset (k := a + b - 1) G (by rw [hsub]; exact hnot)
  rw [hsub] at hSnot
  refine ⟨S, hSnot, fun v hv => by have := hScrit v hv; rwa [hsub] at this, ?_⟩
  intro A B hAB
  let A' : Set (Fin n) := Subtype.val '' A
  let B' : Set (Fin n) := Subtype.val '' B
  have hAB' : Disjoint A' B' := by
    rw [Set.disjoint_left]
    rintro x ⟨u, huA, rfl⟩ ⟨v, hvB, hvu⟩
    have huv : u = v := Subtype.ext hvu.symm
    exact Set.disjoint_left.mp hAB huA (huv ▸ hvB)
  rcases hno_split A' B' hAB' with hA | hB
  · left
    obtain ⟨cA⟩ := hA
    refine ⟨Coloring.mk (fun x => cA ⟨x.1.1, ⟨x.1, x.2, rfl⟩⟩) ?_⟩
    intro p q hpq
    exact cA.valid (show (G.induce A').Adj ⟨p.1.1, ⟨p.1, p.2, rfl⟩⟩ ⟨q.1.1, ⟨q.1, q.2, rfl⟩⟩ from hpq)
  · right
    obtain ⟨cB⟩ := hB
    refine ⟨Coloring.mk (fun x => cB ⟨x.1.1, ⟨x.1, x.2, rfl⟩⟩) ?_⟩
    intro p q hpq
    exact cB.valid (show (G.induce B').Adj ⟨p.1.1, ⟨p.1, p.2, rfl⟩⟩ ⟨q.1.1, ⟨q.1, q.2, rfl⟩⟩ from hpq)

end Erdos628CriticalReduction
