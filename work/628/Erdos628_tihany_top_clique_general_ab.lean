import Mathlib

-- Erdős–Lovász Tihany Conjecture (Erdős Problem #628, OMA R1.H2) — General (a, b) Top-Clique Structure:
--
-- For ALL `a ≥ 2`, `b ≥ 2`, and ALL `n ∈ ℕ`:
-- Let `Q` be a `K_{a+b-2}` clique in a `K_{a+b-1}`-free graph `G`.
--   1. (disjoint_cliques_of_two_near_complete): If `v₁ ≠ v₂ ∉ Q` are each adjacent to `Q \ {q₁}` and
--      `Q \ {q₂}` respectively with `q₁ ≠ q₂ ∈ Q`, then `G` contains VERTEX-DISJOINT `K_a` and `K_b`
--      cliques (yielding an `(a, b)`-Tihany split)!
--   2. (near_complete_miss_same_vertex): If `G` has NO `(a, b)`-Tihany split, then EVERY two vertices
--      outside `Q` that each have `a + b - 3` neighbors in `Q` must miss the EXACT SAME vertex of `Q`!
--   3. (near_complete_is_independent): Moreover, the set of all vertices outside `Q` with `a + b - 3`
--      neighbors in `Q` is an INDEPENDENT SET!

namespace Erdos628TihanyTopCliqueGeneralAB

open Finset SimpleGraph
open scoped Classical

/-- A clique of size `m` is not `(m - 1)`-colorable. -/
private lemma clique_not_colorable {n m : ℕ} (hm : 1 ≤ m) (G : SimpleGraph (Fin n))
    (K : Finset (Fin n)) (hKcl : G.IsClique (K : Set (Fin n))) (hKcard : K.card = m) :
    ¬ (G.induce (K : Set (Fin n))).Colorable (m - 1) := by
  rintro ⟨c⟩
  have hinj : Function.Injective c := by
    intro x y hxy
    by_contra hne
    have hadj : G.Adj x.1 y.1 := hKcl x.2 y.2 (fun h => hne (Subtype.ext h))
    exact c.valid (show (G.induce (K : Set (Fin n))).Adj x y from hadj) hxy
  have hle := Fintype.card_le_of_injective c hinj
  have hcard : Fintype.card (K : Set (Fin n)) = K.card := by simp
  rw [hcard, hKcard, Fintype.card_fin] at hle
  omega

/-- **Theorem 1 (`disjoint_cliques_of_two_near_complete`)**:
For ALL `a ≥ 2, b ≥ 2` and ALL `n ∈ ℕ`, if `Q` is a `K_{a+b-2}` clique and `v₁ ≠ v₂ ∉ Q`
satisfy `Q \ {q₁} ⊆ N(v₁)` and `Q \ {q₂} ⊆ N(v₂)` with `q₁ ≠ q₂ ∈ Q`, then `G` contains
disjoint cliques `A, B` with `|A| = a` and `|B| = b` (hence an `(a, b)`-Tihany split). -/
theorem disjoint_cliques_of_two_near_complete {n a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (G : SimpleGraph (Fin n))
    (Q : Finset (Fin n)) (hQcl : G.IsClique (Q : Set (Fin n))) (hQcard : Q.card = a + b - 2)
    {v₁ v₂ q₁ q₂ : Fin n} (hv12 : v₁ ≠ v₂) (hv₁Q : v₁ ∉ Q) (hv₂Q : v₂ ∉ Q)
    (hq₁ : q₁ ∈ Q) (hq₂ : q₂ ∈ Q) (hq12 : q₁ ≠ q₂)
    (hv₁adj : ∀ q ∈ Q, q ≠ q₁ → G.Adj v₁ q)
    (hv₂adj : ∀ q ∈ Q, q ≠ q₂ → G.Adj v₂ q) :
    ∃ A B : Finset (Fin n), Disjoint A B ∧
      G.IsClique (A : Set (Fin n)) ∧ A.card = a ∧
      G.IsClique (B : Set (Fin n)) ∧ B.card = b := by
  -- Pick a subset `R ⊆ (Q.erase q₁).erase q₂` of size `a - 2`.
  let Qrest := (Q.erase q₁).erase q₂
  have hQrest_card : Qrest.card = a + b - 4 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hq12.symm, hq₂⟩),
        Finset.card_erase_of_mem hq₁, hQcard]
    omega
  have hle : a - 2 ≤ Qrest.card := by omega
  obtain ⟨R, hRsub, hRcard⟩ := Finset.exists_subset_card_eq hle
  -- Set `Q₁ = insert q₂ R` (size `a - 1`, subset of `Q \ {q₁}`) and `Q₂ = Q \ Q₁` (size `b - 1`, subset of `Q \ {q₂}`).
  have hq₂_notR : q₂ ∉ R := fun h => (Finset.mem_erase.mp (hRsub h)).1 rfl
  have hq₁_notR : q₁ ∉ R := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp (hRsub h)).2).1 rfl
  let Q₁ := insert q₂ R
  let Q₂ := Q \ Q₁
  have hQ₁_sub : Q₁ ⊆ Q := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hxR
    · exact hq₂
    · exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hRsub hxR))
  have hQ₁_card : Q₁.card = a - 1 := by
    rw [Finset.card_insert_of_notMem hq₂_notR, hRcard]; omega
  have hQ₂_card : Q₂.card = b - 1 := by
    rw [Finset.card_sdiff_of_subset hQ₁_sub, hQcard, hQ₁_card]; omega
  let A := insert v₁ Q₁
  let B := insert v₂ Q₂
  have hv₁_notQ₁ : v₁ ∉ Q₁ := fun h => hv₁Q (hQ₁_sub h)
  have hv₂_notQ₂ : v₂ ∉ Q₂ := fun h => hv₂Q (Finset.mem_sdiff.mp h).1
  refine ⟨A, B, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro x hxA hxB
    rcases Finset.mem_insert.mp hxA with rfl | hxQ₁
    · rcases Finset.mem_insert.mp hxB with h | hxQ₂
      · exact hv12 h
      · exact hv₁Q (Finset.mem_sdiff.mp hxQ₂).1
    · rcases Finset.mem_insert.mp hxB with h | hxQ₂
      · exact hv₂Q (h ▸ hQ₁_sub hxQ₁)
      · exact (Finset.mem_sdiff.mp hxQ₂).2 hxQ₁
  · intro x hx y hy hxy
    simp only [A, Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
    rcases hx with rfl | hxQ₁ <;> rcases hy with rfl | hyQ₁
    · exact absurd rfl hxy
    · have hy_ne1 : y ≠ q₁ := by
        rcases Finset.mem_insert.mp hyQ₁ with rfl | hyR
        · exact hq12.symm
        · exact fun h => hq₁_notR (h ▸ hyR)
      exact hv₁adj y (hQ₁_sub hyQ₁) hy_ne1
    · have hx_ne1 : x ≠ q₁ := by
        rcases Finset.mem_insert.mp hxQ₁ with rfl | hxR
        · exact hq12.symm
        · exact fun h => hq₁_notR (h ▸ hxR)
      exact (hv₁adj x (hQ₁_sub hxQ₁) hx_ne1).symm
    · exact hQcl (hQ₁_sub hxQ₁) (hQ₁_sub hyQ₁) hxy
  · rw [Finset.card_insert_of_notMem hv₁_notQ₁, hQ₁_card]; omega
  · intro x hx y hy hxy
    simp only [B, Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
    rcases hx with rfl | hxQ₂ <;> rcases hy with rfl | hyQ₂
    · exact absurd rfl hxy
    · have hyQ : y ∈ Q := (Finset.mem_sdiff.mp hyQ₂).1
      have hy_ne2 : y ≠ q₂ := fun h => (Finset.mem_sdiff.mp hyQ₂).2 (h ▸ Finset.mem_insert_self q₂ R)
      exact hv₂adj y hyQ hy_ne2
    · have hxQ : x ∈ Q := (Finset.mem_sdiff.mp hxQ₂).1
      have hx_ne2 : x ≠ q₂ := fun h => (Finset.mem_sdiff.mp hxQ₂).2 (h ▸ Finset.mem_insert_self q₂ R)
      exact (hv₂adj x hxQ hx_ne2).symm
    · exact hQcl (Finset.mem_sdiff.mp hxQ₂).1 (Finset.mem_sdiff.mp hyQ₂).1 hxy
  · rw [Finset.card_insert_of_notMem hv₂_notQ₂, hQ₂_card]; omega

/-- **Theorem 2 (`near_complete_miss_same_vertex`)**:
In ANY graph `G` with a `K_{a+b-2}` clique `Q` (`a, b ≥ 2`) and NO `(a, b)`-Tihany split,
if `v₁ ≠ v₂ ∉ Q` satisfy `Q \ {q₁} ⊆ N(v₁)` and `Q \ {q₂} ⊆ N(v₂)` with `q₁, q₂ ∈ Q`,
then **`q₁ = q₂`**! -/
theorem near_complete_miss_same_vertex {n a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (G : SimpleGraph (Fin n))
    (hno_split : ∀ A B : Set (Fin n), Disjoint A B →
      (G.induce A).Colorable (a - 1) ∨ (G.induce B).Colorable (b - 1))
    (Q : Finset (Fin n)) (hQcl : G.IsClique (Q : Set (Fin n))) (hQcard : Q.card = a + b - 2)
    {v₁ v₂ q₁ q₂ : Fin n} (hv12 : v₁ ≠ v₂) (hv₁Q : v₁ ∉ Q) (hv₂Q : v₂ ∉ Q)
    (hq₁ : q₁ ∈ Q) (hq₂ : q₂ ∈ Q)
    (hv₁adj : ∀ q ∈ Q, q ≠ q₁ → G.Adj v₁ q)
    (hv₂adj : ∀ q ∈ Q, q ≠ q₂ → G.Adj v₂ q) :
    q₁ = q₂ := by
  by_contra hq12
  obtain ⟨A, B, hAB, hAcl, hAcard, hBcl, hBcard⟩ :=
    disjoint_cliques_of_two_near_complete ha hb G Q hQcl hQcard hv12 hv₁Q hv₂Q hq₁ hq₂ hq12 hv₁adj hv₂adj
  rcases hno_split (A : Set (Fin n)) (B : Set (Fin n)) (Finset.disjoint_coe.mpr hAB) with hA | hB
  · exact clique_not_colorable (by omega) G A hAcl hAcard hA
  · exact clique_not_colorable (by omega) G B hBcl hBcard hB

/-- **Theorem 3 (`near_complete_is_independent`)**:
In ANY `K_{a+b-1}`-free graph `G` with a `K_{a+b-2}` clique `Q` (`a, b ≥ 2`) and NO `(a, b)`-Tihany
split, no two vertices outside `Q` that each miss at most `1` vertex of `Q` can be adjacent! -/
theorem near_complete_is_independent {n a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (G : SimpleGraph (Fin n))
    (hcf : G.CliqueFree (a + b - 1))
    (hno_split : ∀ A B : Set (Fin n), Disjoint A B →
      (G.induce A).Colorable (a - 1) ∨ (G.induce B).Colorable (b - 1))
    (Q : Finset (Fin n)) (hQcl : G.IsClique (Q : Set (Fin n))) (hQcard : Q.card = a + b - 2)
    {v₁ v₂ q₁ q₂ : Fin n} (hv₁Q : v₁ ∉ Q) (hv₂Q : v₂ ∉ Q)
    (hq₁ : q₁ ∈ Q) (hq₂ : q₂ ∈ Q)
    (hv₁adj : ∀ q ∈ Q, q ≠ q₁ → G.Adj v₁ q)
    (hv₂adj : ∀ q ∈ Q, q ≠ q₂ → G.Adj v₂ q) :
    ¬ G.Adj v₁ v₂ := by
  intro hv12
  have hqeq : q₁ = q₂ :=
    near_complete_miss_same_vertex ha hb G hno_split Q hQcl hQcard hv12.ne hv₁Q hv₂Q hq₁ hq₂ hv₁adj hv₂adj
  subst hqeq
  -- Then `insert v₁ (insert v₂ (Q.erase q₁))` is a `K_{a+b-1}` clique!
  let K := insert v₁ (insert v₂ (Q.erase q₁))
  have hv₂_not : v₂ ∉ Q.erase q₁ := fun h => hv₂Q (Finset.mem_of_mem_erase h)
  have hv₁_not : v₁ ∉ insert v₂ (Q.erase q₁) := by
    intro h
    rcases Finset.mem_insert.mp h with rfl | h'
    · exact hv12.ne rfl
    · exact hv₁Q (Finset.mem_of_mem_erase h')
  apply hcf K
  refine ⟨?_, ?_⟩
  · intro x hx y hy hxy
    simp only [K, Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
    rcases hx with rfl | rfl | hxQ <;> rcases hy with rfl | rfl | hyQ
    · exact absurd rfl hxy
    · exact hv12
    · exact hv₁adj y (Finset.mem_of_mem_erase hyQ) (Finset.mem_erase.mp hyQ).1
    · exact hv12.symm
    · exact absurd rfl hxy
    · exact hv₂adj y (Finset.mem_of_mem_erase hyQ) (Finset.mem_erase.mp hyQ).1
    · exact (hv₁adj x (Finset.mem_of_mem_erase hxQ) (Finset.mem_erase.mp hxQ).1).symm
    · exact (hv₂adj x (Finset.mem_of_mem_erase hxQ) (Finset.mem_erase.mp hxQ).1).symm
    · exact hQcl (Finset.mem_of_mem_erase hxQ) (Finset.mem_of_mem_erase hyQ) hxy
  · rw [Finset.card_insert_of_notMem hv₁_not, Finset.card_insert_of_notMem hv₂_not,
        Finset.card_erase_of_mem hq₁, hQcard]
    omega

end Erdos628TihanyTopCliqueGeneralAB
