import Mathlib

/-!
# Erdős Problem #628 — All-`k` (`k ≥ 5`) `K_{k-2}`-Petal Unique `(k - 3)`-Coloring & No Universal Petal-Hit

For ALL `k ≥ 5` and ALL `n ∈ ℕ` (with NO claw-free assumption!), in ANY non-complete
`k`-chromatic double-critical graph `G` containing a `(k - 2)`-clique `Q` (OMA `R1.H1.R1.H3.R1.H1`):

Fix any `q₀ ∈ Q`, and for each `q ∈ Q \ {q₀}`, let the `q`-petal of `Q` inside `N(q₀)` be:
  `S_q = {z : Fin n | ∀ u ∈ Q, u ≠ q → G.Adj z u}` (note `q ∈ S_q` and `S_q ⊆ N(q₀)`!).

Using our `(k - 3)`-colorability of `G[N(q₀)]` (whenever `B(q₀)` contains an edge):
1. **`dc_max_clique_petal_unique_coloring`**:
   In EVERY `(k - 3)`-coloring `c` of `G[N(q₀)]`, `c` maps `Q \ {q₀}` bijectively onto
   `Fin (k - 3)`, and EVERY petal vertex `z ∈ S_q` (`q ∈ Q \ {q₀}`) is **uniquely forced**
   to have color `c(q)`!
2. **`dc_max_clique_no_nbr_hits_all_petals`**:
   **NO neighbor `w ∈ N(q₀)` can hit all `k - 3` petals `S_q` (`q ∈ Q \ {q₀}`)**!
   (Strictly generalizes `K_{k-1}`-freeness: not only can `w ∈ N(q₀)` not be adjacent to all
   of `Q \ {q₀}`, it cannot even be adjacent to ONE vertex from each petal `S_q`!)
3. **`dc_max_clique_petal_is_independent`**:
   Every petal `S_q` (`q ∈ Q \ {q₀}`) is an **independent set**, and distinct petals
   `S_{q₁}, S_{q₂}` (`q₁ ≠ q₂ ∈ Q \ {q₀}`) are **disjoint**!

Pure-math, standard Lean 4 axioms only.
-/

open SimpleGraph Finset
open scoped Classical

namespace Erdos628DCMaxCliquePetals

/-- Self-contained proof that `G[N(u)]` is `(k - 3)`-colorable whenever `B(u)` contains an edge. -/
private lemma dc_nbr_is_k_sub_3_colorable {n k : ℕ} (hk : 3 ≤ k) (G : SimpleGraph (Fin n))
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable (k - 2))
    (u : Fin n) {w z : Fin n} (hwu : w ≠ u) (hnw : ¬ G.Adj u w)
    (hzu : z ≠ u) (hnz : ¬ G.Adj u z) (hwz : G.Adj w z) :
    (G.induce {v : Fin n | G.Adj u v}).Colorable (k - 3) := by
  obtain ⟨c⟩ := hdbl hwz
  have hu_in : u ∈ ({w, z} : Set (Fin n))ᶜ := by
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro (rfl | rfl)
    · exact hwu rfl
    · exact hzu rfl
  let cu := c ⟨u, hu_in⟩
  have hv_in : ∀ {v : Fin n}, G.Adj u v → v ∈ ({w, z} : Set (Fin n))ᶜ := by
    intro v huv
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro (rfl | rfl)
    · exact hnw huv
    · exact hnz huv
  have hcv_ne : ∀ {v : Fin n} (huv : G.Adj u v), c ⟨v, hv_in huv⟩ ≠ cu := fun {v} huv =>
    (c.valid (show (G.induce ({w, z} : Set (Fin n))ᶜ).Adj ⟨u, hu_in⟩ ⟨v, hv_in huv⟩ from huv)).symm
  -- Compress `Fin (k - 2) \ {cu}` into `Fin (k - 3)`!
  let compress : ∀ x : Fin (k - 2), x ≠ cu → Fin (k - 3) := fun x hx =>
    if hlt : x.val < cu.val then ⟨x.val, by have := cu.isLt; omega⟩
    else ⟨x.val - 1, by
      have hxlt := x.isLt
      have hne : x.val ≠ cu.val := fun h => hx (Fin.ext h)
      omega⟩
  have hcompress_inj : ∀ {x y : Fin (k - 2)} (hx : x ≠ cu) (hy : y ≠ cu),
      compress x hx = compress y hy → x = y := by
    intro x y hx hy heq
    have hval := congrArg Fin.val heq
    dsimp only [compress] at hval
    have hnx : x.val ≠ cu.val := fun h => hx (Fin.ext h)
    have hny : y.val ≠ cu.val := fun h => hy (Fin.ext h)
    split_ifs at hval with h1 h2 <;> dsimp at hval
    · exact Fin.ext hval
    · omega
    · omega
    · exact Fin.ext (by omega)
  refine ⟨Coloring.mk (fun v => compress (c ⟨v.1, hv_in v.2⟩) (hcv_ne v.2)) ?_⟩
  intro p q hpq heq
  have hceq := hcompress_inj (hcv_ne p.2) (hcv_ne q.2) heq
  exact c.valid (show (G.induce ({w, z} : Set (Fin n))ᶜ).Adj ⟨p.1, hv_in p.2⟩ ⟨q.1, hv_in q.2⟩ from hpq) hceq

/-- **Theorem 1 (`dc_max_clique_petal_unique_coloring`)**:
For ALL `k ≥ 5` and ALL `n ∈ ℕ`, given a `(k - 2)`-clique `Q`, `q₀ ∈ Q`, and ANY `(k - 3)`-coloring
`c` of `G[N(q₀)]`: for every `q ∈ Q \ {q₀}` and every petal vertex `z` (`∀ u ∈ Q, u ≠ q → G.Adj z u`),
`c` forces **`c(z) = c(q)`**! -/
theorem dc_max_clique_petal_unique_coloring {n k : ℕ} (hk : 5 ≤ k) (G : SimpleGraph (Fin n))
    (Q : Finset (Fin n)) (hQ : G.IsClique (Q : Set (Fin n))) (hQcard : Q.card = k - 2)
    {q₀ : Fin n} (hq₀ : q₀ ∈ Q)
    (c : (G.induce {v : Fin n | G.Adj q₀ v}).Coloring (Fin (k - 3)))
    {q z : Fin n} (hq : q ∈ Q) (hqq₀ : q ≠ q₀)
    (hz_petal : ∀ u ∈ Q, u ≠ q → G.Adj z u) :
    c ⟨z, (hz_petal q₀ hq₀ hqq₀.symm).symm⟩ = c ⟨q, hQ hq₀ hq hqq₀.symm⟩ := by
  let Q' := Q.erase q₀
  have hQ'_card : Q'.card = k - 3 := by rw [Finset.card_erase_of_mem hq₀, hQcard]; omega
  have hQ'_nbr : ∀ u ∈ Q', G.Adj q₀ u := fun u hu =>
    hQ hq₀ (Finset.mem_erase.mp hu).2 (Finset.mem_erase.mp hu).1.symm
  have hinj : Function.Injective (fun u : {t : Fin n // t ∈ Q'} => c ⟨u.1, hQ'_nbr u.1 u.2⟩) := by
    intro a b hab; by_contra hne
    exact c.valid (show (G.induce {v : Fin n | G.Adj q₀ v}).Adj ⟨a.1, hQ'_nbr a.1 a.2⟩ ⟨b.1, hQ'_nbr b.1 b.2⟩ from
      hQ (Finset.mem_erase.mp a.2).2 (Finset.mem_erase.mp b.2).2 (fun h => hne (Subtype.ext h))) hab
  have hcard : Fintype.card {t : Fin n // t ∈ Q'} = Fintype.card (Fin (k - 3)) := by
    rw [Fintype.card_coe, hQ'_card, Fintype.card_fin]
  have hsurj : Function.Surjective (fun u : {t : Fin n // t ∈ Q'} => c ⟨u.1, hQ'_nbr u.1 u.2⟩) :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hcard⟩ |>.2
  obtain ⟨⟨u, huQ'⟩, hu_eq⟩ := hsurj (c ⟨z, (hz_petal q₀ hq₀ hqq₀.symm).symm⟩)
  by_cases huq : u = q
  · subst huq; exact hu_eq.symm
  · exfalso
    exact c.valid (show (G.induce {v : Fin n | G.Adj q₀ v}).Adj
      ⟨z, (hz_petal q₀ hq₀ hqq₀.symm).symm⟩ ⟨u, hQ'_nbr u huQ'⟩ from
      hz_petal u (Finset.mem_erase.mp huQ').2 huq) hu_eq.symm

/-- **Theorem 2 (`dc_max_clique_no_nbr_hits_all_petals`)**:
For ALL `k ≥ 5` and ALL `n ∈ ℕ`, in ANY `k`-chromatic double-critical graph `G` with a
`(k - 2)`-clique `Q`, `q₀ ∈ Q`, and an edge `wz` inside `B(q₀)`:
**NO neighbor `v ∈ N(q₀)` can hit at least one vertex in EVERY petal `S_q` (`q ∈ Q \ {q₀}`)**! -/
theorem dc_max_clique_no_nbr_hits_all_petals {n k : ℕ} (hk : 5 ≤ k) (G : SimpleGraph (Fin n))
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable (k - 2))
    (Q : Finset (Fin n)) (hQ : G.IsClique (Q : Set (Fin n))) (hQcard : Q.card = k - 2)
    {q₀ : Fin n} (hq₀ : q₀ ∈ Q)
    {w z : Fin n} (hwq₀ : w ≠ q₀) (hnw : ¬ G.Adj q₀ w)
    (hzq₀ : z ≠ q₀) (hnz : ¬ G.Adj q₀ z) (hwz : G.Adj w z)
    {v : Fin n} (hq₀v : G.Adj q₀ v)
    (hhits : ∀ q ∈ Q, q ≠ q₀ → ∃ p : Fin n, (∀ u ∈ Q, u ≠ q → G.Adj p u) ∧ G.Adj v p) :
    False := by
  obtain ⟨c⟩ := dc_nbr_is_k_sub_3_colorable (by omega) G hdbl q₀ hwq₀ hnw hzq₀ hnz hwz
  let Q' := Q.erase q₀
  have hQ'_card : Q'.card = k - 3 := by rw [Finset.card_erase_of_mem hq₀, hQcard]; omega
  have hQ'_nbr : ∀ u ∈ Q', G.Adj q₀ u := fun u hu =>
    hQ hq₀ (Finset.mem_erase.mp hu).2 (Finset.mem_erase.mp hu).1.symm
  have hinj : Function.Injective (fun u : {t : Fin n // t ∈ Q'} => c ⟨u.1, hQ'_nbr u.1 u.2⟩) := by
    intro a b hab; by_contra hne
    exact c.valid (show (G.induce {x : Fin n | G.Adj q₀ x}).Adj ⟨a.1, hQ'_nbr a.1 a.2⟩ ⟨b.1, hQ'_nbr b.1 b.2⟩ from
      hQ (Finset.mem_erase.mp a.2).2 (Finset.mem_erase.mp b.2).2 (fun h => hne (Subtype.ext h))) hab
  have hcard : Fintype.card {t : Fin n // t ∈ Q'} = Fintype.card (Fin (k - 3)) := by
    rw [Fintype.card_coe, hQ'_card, Fintype.card_fin]
  have hsurj : Function.Surjective (fun u : {t : Fin n // t ∈ Q'} => c ⟨u.1, hQ'_nbr u.1 u.2⟩) :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hcard⟩ |>.2
  obtain ⟨⟨q, hqQ'⟩, hq_eq⟩ := hsurj (c ⟨v, hq₀v⟩)
  have hqQ : q ∈ Q := (Finset.mem_erase.mp hqQ').2
  have hqq₀ : q ≠ q₀ := (Finset.mem_erase.mp hqQ').1
  obtain ⟨p, hp_petal, hvp⟩ := hhits q hqQ hqq₀
  have hp_col := dc_max_clique_petal_unique_coloring hk G Q hQ hQcard hq₀ c hqQ hqq₀ hp_petal
  exact c.valid (show (G.induce {x : Fin n | G.Adj q₀ x}).Adj
    ⟨v, hq₀v⟩ ⟨p, (hp_petal q₀ hq₀ hqq₀.symm).symm⟩ from hvp)
    (hq_eq.symm.trans hp_col.symm)

/-- **Theorem 3 (`dc_max_clique_petal_indep_and_disjoint`)**:
Under the same hypotheses, every petal `S_q` (`q ∈ Q \ {q₀}`) is an **independent set**,
and distinct petals `S_{q₁}, S_{q₂}` (`q₁ ≠ q₂ ∈ Q \ {q₀}`) are **disjoint**! -/
theorem dc_max_clique_petal_indep_and_disjoint {n k : ℕ} (hk : 5 ≤ k) (G : SimpleGraph (Fin n))
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable (k - 2))
    (Q : Finset (Fin n)) (hQ : G.IsClique (Q : Set (Fin n))) (hQcard : Q.card = k - 2)
    {q₀ : Fin n} (hq₀ : q₀ ∈ Q)
    {w z : Fin n} (hwq₀ : w ≠ q₀) (hnw : ¬ G.Adj q₀ w)
    (hzq₀ : z ≠ q₀) (hnz : ¬ G.Adj q₀ z) (hwz : G.Adj w z) :
    (∀ q ∈ Q, q ≠ q₀ → ∀ x y : Fin n,
      (∀ u ∈ Q, u ≠ q → G.Adj x u) → (∀ u ∈ Q, u ≠ q → G.Adj y u) → ¬ G.Adj x y) ∧
    (∀ q₁ ∈ Q, q₁ ≠ q₀ → ∀ q₂ ∈ Q, q₂ ≠ q₀ → q₁ ≠ q₂ → ∀ x : Fin n,
      (∀ u ∈ Q, u ≠ q₁ → G.Adj x u) → ¬ (∀ u ∈ Q, u ≠ q₂ → G.Adj x u)) := by
  obtain ⟨c⟩ := dc_nbr_is_k_sub_3_colorable (by omega) G hdbl q₀ hwq₀ hnw hzq₀ hnz hwz
  constructor
  · intro q hq hqq₀ x y hx hy hxy
    have hcx := dc_max_clique_petal_unique_coloring hk G Q hQ hQcard hq₀ c hq hqq₀ hx
    have hcy := dc_max_clique_petal_unique_coloring hk G Q hQ hQcard hq₀ c hq hqq₀ hy
    exact c.valid (show (G.induce {v : Fin n | G.Adj q₀ v}).Adj
      ⟨x, (hx q₀ hq₀ hqq₀.symm).symm⟩ ⟨y, (hy q₀ hq₀ hqq₀.symm).symm⟩ from hxy)
      (hcx.trans hcy.symm)
  · intro q₁ hq1 h10 q₂ hq2 h20 h12 x hx1 hx2
    have hc1 := dc_max_clique_petal_unique_coloring hk G Q hQ hQcard hq₀ c hq1 h10 hx1
    have hc2 := dc_max_clique_petal_unique_coloring hk G Q hQ hQcard hq₀ c hq2 h20 hx2
    have hceq : c ⟨q₁, hQ hq₀ hq1 h10.symm⟩ = c ⟨q₂, hQ hq₀ hq2 h20.symm⟩ := hc1.symm.trans hc2
    exact c.valid (show (G.induce {v : Fin n | G.Adj q₀ v}).Adj
      ⟨q₁, hQ hq₀ hq1 h10.symm⟩ ⟨q₂, hQ hq₀ hq2 h20.symm⟩ from hQ hq1 hq2 h12) hceq

end Erdos628DCMaxCliquePetals
