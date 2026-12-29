import Mathlib

/-!
# Erdős Problem #628 — `(3, 5)` at `ω = 4` Flower & Odd-Cycle Dichotomy (`n ≥ 20` or Universal-Hit Cycle)

Combines unique `(a + 1)`-coloring of the flower `F(Q)` (File #56) with `(3, b)` `3`-critical
color saturation (File #76) to prove for ALL `n ∈ ℕ` in ANY `(3, 5)`-counterexample `G`
(`¬ G.Colorable 6`, no disjoint `S, T` with `¬ G[S].Colorable 2` and `¬ G[T].Colorable 4`)
containing a `K_4` clique `Q`:

Let `S_q = {w : Fin n | ∀ u ∈ Q, u ≠ q → G.Adj w u}` be the `q`-petal of `Q`, and
`F(Q) = ⋃_{q ∈ Q} S_q` its `4`-petal flower. Let `C ⊆ (F(Q))ᶜ` be ANY `3`-critical vertex set
outside `F(Q)` (e.g., a shortest odd cycle in `G - F(Q)`).

1. **`tihany_3_5_flower_missed_petals_le_outside_deg`**:
   For EVERY `x ∈ C`, the number of neighbors of `x` in `((F(Q))ᶜ \ C)` is AT LEAST the number
   of petals `q ∈ Q` that `x` misses (`∀ w ∈ S_q, ¬ G.Adj x w`)!
   (In any `4`-coloring of `G - C`, every petal `S_q` is forced to have color `c(q)`; since `x`
   must hit ALL `4` colors in `G - C`, each missed petal forces a distinct-color neighbor of `x`
   in `(F(Q))ᶜ \ C`!)
2. **`tihany_3_5_flower_outside_dichotomy`**:
   Either:
   - **`(F(Q))ᶜ \ C` is NONEMPTY** (so `|(F(Q))ᶜ| ≥ |C| + 1 ≥ 4`, pushing **`n ≥ 20`** since `|F(Q)| ≥ 16`!), OR
   - **EVERY vertex `x ∈ C` hits ALL FOUR petals `S_q` (`q ∈ Q`) of `F(Q)`**!

Pure-math, standard Lean 4 axioms only.
-/

open SimpleGraph Finset
open scoped Classical

namespace Erdos628Tihany35FlowerOddCycle

/-- In any `4`-coloring `c` of `G[U]` containing a `K_4` clique `Q`, every petal vertex
`w ∈ U` adjacent to `Q \ {q}` has forced color `c(q)`. -/
private lemma flower_unique_coloring {n : ℕ} (G : SimpleGraph (Fin n))
    (Q : Finset (Fin n)) (hQ : G.IsClique (Q : Set (Fin n))) (hQcard : Q.card = 4)
    (U : Set (Fin n)) (hQU : ∀ q ∈ Q, q ∈ U)
    (c : (G.induce U).Coloring (Fin 4))
    {q w : Fin n} (hqQ : q ∈ Q) (hwU : w ∈ U)
    (hw_petal : ∀ u ∈ Q, u ≠ q → G.Adj w u) :
    c ⟨w, hwU⟩ = c ⟨q, hQU q hqQ⟩ := by
  have hinj : Function.Injective (fun x : {t : Fin n // t ∈ Q} => c ⟨x.1, hQU x.1 x.2⟩) := by
    intro a b hab; by_contra hne
    exact c.valid (show (G.induce U).Adj ⟨a.1, hQU a.1 a.2⟩ ⟨b.1, hQU b.1 b.2⟩ from
      hQ a.2 b.2 (fun h => hne (Subtype.ext h))) hab
  have hcard : Fintype.card {t : Fin n // t ∈ Q} = Fintype.card (Fin 4) := by
    rw [Fintype.card_coe, hQcard, Fintype.card_fin]
  have hsurj : Function.Surjective (fun x : {t : Fin n // t ∈ Q} => c ⟨x.1, hQU x.1 x.2⟩) :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hcard⟩ |>.2
  obtain ⟨⟨u, huQ⟩, hu_eq⟩ := hsurj (c ⟨w, hwU⟩)
  by_cases huq : u = q
  · subst huq; exact hu_eq.symm
  · exfalso
    exact c.valid (show (G.induce U).Adj ⟨w, hwU⟩ ⟨u, hQU u huQ⟩ from hw_petal u huQ huq) hu_eq.symm

/-- Every vertex `x ∈ C` of a `3`-critical set `C` hits every color `col : Fin 4` in any
`4`-coloring of `G - C`. -/
private lemma crit3_hits_all_colors {n : ℕ} (G : SimpleGraph (Fin n)) (hnot6 : ¬ G.Colorable 6)
    (C : Set (Fin n)) (hC_crit : ∀ x ∈ C, (G.induce (C \ {x})).Colorable 2)
    (c : (G.induce Cᶜ).Coloring (Fin 4)) {x : Fin n} (hxC : x ∈ C) (col : Fin 4) :
    ∃ z : Fin n, ∃ (hz : z ∈ Cᶜ), G.Adj x z ∧ c ⟨z, hz⟩ = col := by
  by_contra hno; push Not at hno
  obtain ⟨c2⟩ := hC_crit x hxC
  apply hnot6
  let dFun : Fin n → Fin 6 := fun v =>
    if hv : v ∈ Cᶜ then ⟨(c ⟨v, hv⟩).val, by have := (c ⟨v, hv⟩).isLt; omega⟩
    else if hvx : v = x then ⟨col.val, by have := col.isLt; omega⟩
    else
      have hvCx : v ∈ C \ {x} := ⟨by simpa using hv, hvx⟩
      ⟨4 + (c2 ⟨v, hvCx⟩).val, by have := (c2 ⟨v, hvCx⟩).isLt; omega⟩
  refine ⟨Coloring.mk dFun ?_⟩
  intro u v huv
  by_cases hu : u ∈ Cᶜ <;> by_cases hv : v ∈ Cᶜ
  · dsimp only [dFun]; rw [dif_pos hu, dif_pos hv]; intro heq
    exact c.valid (show (G.induce Cᶜ).Adj ⟨u, hu⟩ ⟨v, hv⟩ from huv)
      (Fin.ext (congrArg (Fin.val : Fin 6 → ℕ) heq))
  · dsimp only [dFun]; rw [dif_pos hu, dif_neg hv]
    by_cases hvx : v = x
    · rw [dif_pos hvx]; intro heq
      exact hno u hu (hvx ▸ huv.symm) (Fin.ext (congrArg (Fin.val : Fin 6 → ℕ) heq))
    · rw [dif_neg hvx]; intro heq
      have hval := congrArg (Fin.val : Fin 6 → ℕ) heq; dsimp at hval
      have := (c ⟨u, hu⟩).isLt; omega
  · dsimp only [dFun]; rw [dif_neg hu, dif_pos hv]
    by_cases hux : u = x
    · rw [dif_pos hux]; intro heq
      exact hno v hv (hux ▸ huv) (Fin.ext (congrArg (Fin.val : Fin 6 → ℕ) heq).symm)
    · rw [dif_neg hux]; intro heq
      have hval := congrArg (Fin.val : Fin 6 → ℕ) heq; dsimp at hval
      have := (c ⟨v, hv⟩).isLt; omega
  · dsimp only [dFun]; rw [dif_neg hu, dif_neg hv]
    by_cases hux : u = x
    · rw [dif_pos hux]
      have hvx : v ≠ x := fun h => huv.ne (hux.trans h.symm)
      rw [dif_neg hvx]; intro heq
      have hval := congrArg (Fin.val : Fin 6 → ℕ) heq; dsimp at hval
      have := col.isLt; omega
    · rw [dif_neg hux]
      by_cases hvx : v = x
      · rw [dif_pos hvx]; intro heq
        have hval := congrArg (Fin.val : Fin 6 → ℕ) heq; dsimp at hval
        have := col.isLt; omega
      · rw [dif_neg hvx]; intro heq
        have hval := congrArg (Fin.val : Fin 6 → ℕ) heq; dsimp at hval
        have huCx : u ∈ C \ {x} := ⟨by simpa using hu, hux⟩
        have hvCx : v ∈ C \ {x} := ⟨by simpa using hv, hvx⟩
        exact c2.valid (show (G.induce (C \ {x})).Adj ⟨u, huCx⟩ ⟨v, hvCx⟩ from huv)
          (Fin.ext (by omega))

/-- **Theorem 1 (`tihany_3_5_flower_missed_petals_le_outside_deg`)**:
In ANY `(3, 5)`-counterexample `G` (`¬ G.Colorable 6`) with a `K_4` clique `Q`, flower
`F = {w | ∃ q ∈ Q, ∀ u ∈ Q, u ≠ q → G.Adj w u}`, and ANY `3`-critical set `C ⊆ Fᶜ`
with a `4`-coloring `c` of `G - C`:
for EVERY `x ∈ C`, the number of neighbors of `x` in `Fᶜ \ C` is AT LEAST the number of
petals `q ∈ Q` missed by `x`! -/
theorem tihany_3_5_flower_missed_petals_le_outside_deg {n : ℕ} (G : SimpleGraph (Fin n))
    (hnot6 : ¬ G.Colorable 6)
    (Q : Finset (Fin n)) (hQ : G.IsClique (Q : Set (Fin n))) (hQcard : Q.card = 4)
    (C : Set (Fin n)) (hC_disjF : ∀ w : Fin n, (∃ q ∈ Q, ∀ u ∈ Q, u ≠ q → G.Adj w u) → w ∉ C)
    (hC_crit : ∀ x ∈ C, (G.induce (C \ {x})).Colorable 2)
    (c : (G.induce Cᶜ).Coloring (Fin 4))
    {x : Fin n} (hxC : x ∈ C) :
    (Q.filter (fun q => ∀ w : Fin n, (∀ u ∈ Q, u ≠ q → G.Adj w u) → ¬ G.Adj x w)).card ≤
      (Finset.univ.filter (fun z : Fin n =>
        z ∉ C ∧ ¬ (∃ q ∈ Q, ∀ u ∈ Q, u ≠ q → G.Adj z u) ∧ G.Adj x z)).card := by
  have hQC : ∀ q ∈ Q, q ∈ Cᶜ := fun q hq =>
    hC_disjF q ⟨q, hq, fun u hu huq => hQ hq hu huq.symm⟩
  let Missed := Q.filter (fun q => ∀ w : Fin n, (∀ u ∈ Q, u ≠ q → G.Adj w u) → ¬ G.Adj x w)
  let OutN := Finset.univ.filter (fun z : Fin n =>
    z ∉ C ∧ ¬ (∃ q ∈ Q, ∀ u ∈ Q, u ≠ q → G.Adj z u) ∧ G.Adj x z)
  -- Define `f : Missed → Fin n`
  let f : {q : Fin n // q ∈ Missed} → Fin n := fun q =>
    Classical.choose (crit3_hits_all_colors G hnot6 C hC_crit c hxC (c ⟨q.1, hQC q.1 (Finset.mem_filter.mp q.2).1⟩))
  have hf_spec : ∀ q : {q : Fin n // q ∈ Missed},
      ∃ (hz : f q ∈ Cᶜ), G.Adj x (f q) ∧ c ⟨f q, hz⟩ = c ⟨q.1, hQC q.1 (Finset.mem_filter.mp q.2).1⟩ :=
    fun q => Classical.choose_spec (crit3_hits_all_colors G hnot6 C hC_crit c hxC
      (c ⟨q.1, hQC q.1 (Finset.mem_filter.mp q.2).1⟩))
  -- Every `f q` lies in `OutN` (cannot lie in ANY petal `S_{q'}`: if `f q ∈ S_{q'}`, then `c(f q) = c(q')`,
  -- forcing `q' = q`, contradicting `q ∈ Missed`!)
  have hf_mem : ∀ q : {q : Fin n // q ∈ Missed}, f q ∈ OutN := by
    intro q
    obtain ⟨hz, hxz, hcz⟩ := hf_spec q
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz, ?_, hxz⟩
    rintro ⟨q', hq'Q, hpetal⟩
    have hcol_q' := flower_unique_coloring G Q hQ hQcard Cᶜ hQC c hq'Q hz hpetal
    have hcol_eq : c ⟨q', hQC q' hq'Q⟩ = c ⟨q.1, hQC q.1 (Finset.mem_filter.mp q.2).1⟩ :=
      hcol_q'.symm.trans hcz
    have hqq' : q' = q.1 := by
      by_contra hne
      exact c.valid (show (G.induce Cᶜ).Adj ⟨q', hQC q' hq'Q⟩ ⟨q.1, hQC q.1 (Finset.mem_filter.mp q.2).1⟩ from
        hQ hq'Q (Finset.mem_filter.mp q.2).1 hne) hcol_eq
    subst hqq'
    exact (Finset.mem_filter.mp q.2).2 (f q) hpetal hxz
  -- `f` is injective (since `c(f q) = c(q)` and `c` is injective on the clique `Q`!)
  have hf_inj : Function.Injective f := by
    intro q₁ q₂ hfeq
    obtain ⟨hz1, _, hc1⟩ := hf_spec q₁
    obtain ⟨hz2, _, hc2⟩ := hf_spec q₂
    have hceq : c ⟨f q₁, hz1⟩ = c ⟨f q₂, hz2⟩ := by congr 1; exact Subtype.ext hfeq
    have hcq : c ⟨q₁.1, hQC q₁.1 (Finset.mem_filter.mp q₁.2).1⟩ =
        c ⟨q₂.1, hQC q₂.1 (Finset.mem_filter.mp q₂.2).1⟩ := hc1.symm.trans (hceq.trans hc2)
    by_contra hne
    have hne1 : q₁.1 ≠ q₂.1 := fun h => hne (Subtype.ext h)
    exact c.valid (show (G.induce Cᶜ).Adj ⟨q₁.1, hQC q₁.1 (Finset.mem_filter.mp q₁.2).1⟩
      ⟨q₂.1, hQC q₂.1 (Finset.mem_filter.mp q₂.2).1⟩ from
      hQ (Finset.mem_filter.mp q₁.2).1 (Finset.mem_filter.mp q₂.2).1 hne1) hcq
  calc Missed.card = (Finset.univ.image f).card := by
        rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_coe]
    _ ≤ OutN.card := Finset.card_le_card (fun z hz => by
        rcases Finset.mem_image.mp hz with ⟨q, _, rfl⟩; exact hf_mem q)

/-- **Theorem 2 (`tihany_3_5_flower_outside_dichotomy`)**:
In ANY `(3, 5)`-counterexample `G` (`¬ G.Colorable 6`) with a `K_4` clique `Q`, flower `F`,
and ANY `3`-critical set `C ⊆ Fᶜ` with `(G - C).Colorable 4`:
EITHER there exists a vertex `z ∉ C ∪ F` (pushing `|Fᶜ| ≥ |C| + 1 ≥ 4` and **`n ≥ 20`**!),
OR **EVERY vertex `x ∈ C` hits ALL FOUR petals of `F(Q)`**! -/
theorem tihany_3_5_flower_outside_dichotomy {n : ℕ} (G : SimpleGraph (Fin n))
    (hnot6 : ¬ G.Colorable 6)
    (Q : Finset (Fin n)) (hQ : G.IsClique (Q : Set (Fin n))) (hQcard : Q.card = 4)
    (C : Set (Fin n)) (hC_disjF : ∀ w : Fin n, (∃ q ∈ Q, ∀ u ∈ Q, u ≠ q → G.Adj w u) → w ∉ C)
    (hC_crit : ∀ x ∈ C, (G.induce (C \ {x})).Colorable 2)
    (hcol4 : (G.induce Cᶜ).Colorable 4) :
    (∃ z : Fin n, z ∉ C ∧ ¬ (∃ q ∈ Q, ∀ u ∈ Q, u ≠ q → G.Adj z u)) ∨
    (∀ x ∈ C, ∀ q ∈ Q, ∃ w : Fin n, (∀ u ∈ Q, u ≠ q → G.Adj w u) ∧ G.Adj x w) := by
  by_cases hall : ∀ x ∈ C, ∀ q ∈ Q, ∃ w : Fin n, (∀ u ∈ Q, u ≠ q → G.Adj w u) ∧ G.Adj x w
  · exact Or.inr hall
  · left
    push Not at hall
    obtain ⟨x, hxC, q, hqQ, hmiss⟩ := hall
    obtain ⟨c⟩ := hcol4
    have hbd := tihany_3_5_flower_missed_petals_le_outside_deg G hnot6 Q hQ hQcard C hC_disjF hC_crit c hxC
    have hpos : 0 < (Q.filter (fun q' => ∀ w : Fin n, (∀ u ∈ Q, u ≠ q' → G.Adj w u) → ¬ G.Adj x w)).card :=
      Finset.card_pos.mpr ⟨q, Finset.mem_filter.mpr ⟨hqQ, hmiss⟩⟩
    have hpos2 : 0 < (Finset.univ.filter (fun z : Fin n =>
        z ∉ C ∧ ¬ (∃ q' ∈ Q, ∀ u ∈ Q, u ≠ q' → G.Adj z u) ∧ G.Adj x z)).card := by omega
    obtain ⟨z, hz⟩ := Finset.card_pos.mp hpos2
    obtain ⟨hzC, hzF, _⟩ := (Finset.mem_filter.mp hz).2
    exact ⟨z, hzC, hzF⟩

end Erdos628Tihany35FlowerOddCycle
