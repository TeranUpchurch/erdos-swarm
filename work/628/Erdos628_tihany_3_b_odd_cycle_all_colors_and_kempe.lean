import Mathlib

/-!
# Erdős Problem #628 — All-`(3, b)` Odd-Cycle Color Saturation & Kempe-Chain Theorem

For ALL `b ≥ 3` and ALL `n ∈ ℕ`, in ANY `(3, b)`-counterexample `G` (`¬ G.Colorable (b + 1)`
and no disjoint `S, T` with `¬ G[S].Colorable 2` and `¬ G[T].Colorable (b - 1)`), let `C` be
ANY `3`-critical vertex set (`¬ G[C].Colorable 2` and `∀ x ∈ C, (G[C \ {x}]).Colorable 2` —
including EVERY induced odd cycle and EVERY triangle `K_3`!).

We prove:
1. **`tihany_3_b_3crit_hits_all_colors`**:
   In EVERY `(b - 1)`-coloring `c` of `G - C`, EVERY vertex `x ∈ C` is adjacent to at least one
   vertex of **EVERY color `col : Fin (b - 1)`** inside `G - C`!
   (If `x` missed `col`, recoloring `x` with `col` and `2`-coloring `C \ {x}` with two new colors
   produces a `(b + 1)`-coloring of `G`, contradiction!)
2. **`tihany_3_b_3crit_kempe_chain`**:
   In EVERY `(b - 1)`-coloring `c` of `G - C`, for EVERY `x ∈ C` and EVERY distinct pair of
   colors `col₁ ≠ col₂ : Fin (b - 1)`, there exists a **`(col₁, col₂)`-Kempe chain inside `G - C`**
   connecting a `col₁`-neighbor of `x` to a `col₂`-neighbor of `x`!
3. **`tihany_3_b_triangle_hits_all_colors_and_kempe`**:
   Direct specialization to ANY triangle `{x, y, z}` (which is automatically `3`-critical).

Pure-math, standard Lean 4 axioms only.
-/

open SimpleGraph Finset
open scoped Classical

namespace Erdos628Tihany3bOddCycleKempe

/-- **Theorem 1 (`tihany_3_b_3crit_hits_all_colors`)**:
In ANY `(3, b)`-counterexample `G` (`b ≥ 2`, all `n ∈ ℕ`), for ANY `3`-critical set `C`
and ANY `(b - 1)`-coloring `c` of `G - C`, EVERY `x ∈ C` has a neighbor of EVERY color
`col : Fin (b - 1)` inside `G - C`! -/
theorem tihany_3_b_3crit_hits_all_colors {n b : ℕ} (hb : 2 ≤ b)
    (G : SimpleGraph (Fin n)) (hnot : ¬ G.Colorable (b + 1))
    (C : Set (Fin n))
    (hC_crit : ∀ x ∈ C, (G.induce (C \ {x})).Colorable 2)
    (c : (G.induce Cᶜ).Coloring (Fin (b - 1)))
    {x : Fin n} (hxC : x ∈ C) (col : Fin (b - 1)) :
    ∃ z : Fin n, ∃ (hz : z ∈ Cᶜ), G.Adj x z ∧ c ⟨z, hz⟩ = col := by
  by_contra hno
  push Not at hno
  obtain ⟨c2⟩ := hC_crit x hxC
  apply hnot
  let dFun : Fin n → Fin (b + 1) := fun v =>
    if hv : v ∈ Cᶜ then ⟨(c ⟨v, hv⟩).val, by have := (c ⟨v, hv⟩).isLt; omega⟩
    else if hvx : v = x then ⟨col.val, by have := col.isLt; omega⟩
    else
      have hvCx : v ∈ C \ {x} := ⟨by simpa using hv, hvx⟩
      ⟨(b - 1) + (c2 ⟨v, hvCx⟩).val, by have := (c2 ⟨v, hvCx⟩).isLt; omega⟩
  refine ⟨Coloring.mk dFun ?_⟩
  intro u v huv
  by_cases hu : u ∈ Cᶜ <;> by_cases hv : v ∈ Cᶜ
  · dsimp only [dFun]; rw [dif_pos hu, dif_pos hv]
    intro heq
    exact c.valid (show (G.induce Cᶜ).Adj ⟨u, hu⟩ ⟨v, hv⟩ from huv)
      (Fin.ext (congrArg (Fin.val : Fin (b + 1) → ℕ) heq))
  · dsimp only [dFun]; rw [dif_pos hu, dif_neg hv]
    by_cases hvx : v = x
    · rw [dif_pos hvx]; intro heq
      have hval : (c ⟨u, hu⟩).val = col.val := congrArg (Fin.val : Fin (b + 1) → ℕ) heq
      exact hno u hu (hvx ▸ huv.symm) (Fin.ext hval)
    · rw [dif_neg hvx]; intro heq
      have hval := congrArg (Fin.val : Fin (b + 1) → ℕ) heq; dsimp at hval
      have := (c ⟨u, hu⟩).isLt; omega
  · dsimp only [dFun]; rw [dif_neg hu, dif_pos hv]
    by_cases hux : u = x
    · rw [dif_pos hux]; intro heq
      have hval : col.val = (c ⟨v, hv⟩).val := congrArg (Fin.val : Fin (b + 1) → ℕ) heq
      exact hno v hv (hux ▸ huv) (Fin.ext hval.symm)
    · rw [dif_neg hux]; intro heq
      have hval := congrArg Fin.val heq; dsimp at hval
      have := (c ⟨v, hv⟩).isLt; omega
  · dsimp only [dFun]; rw [dif_neg hu, dif_neg hv]
    by_cases hux : u = x
    · rw [dif_pos hux]
      have hvx : v ≠ x := fun h => huv.ne (hux.trans h.symm)
      rw [dif_neg hvx]; intro heq
      have hval := congrArg Fin.val heq; dsimp at hval
      have := col.isLt; omega
    · rw [dif_neg hux]
      by_cases hvx : v = x
      · rw [dif_pos hvx]; intro heq
        have hval := congrArg Fin.val heq; dsimp at hval
        have := col.isLt; omega
      · rw [dif_neg hvx]; intro heq
        have hval := congrArg Fin.val heq; dsimp at hval
        have huCx : u ∈ C \ {x} := ⟨by simpa using hu, hux⟩
        have hvCx : v ∈ C \ {x} := ⟨by simpa using hv, hvx⟩
        exact c2.valid (show (G.induce (C \ {x})).Adj ⟨u, huCx⟩ ⟨v, hvCx⟩ from huv)
          (Fin.ext (by omega))

/-- Reachability along a `(col₁, col₂)`-Kempe chain inside `G - C`. -/
def KempeReach {n b : ℕ} (G : SimpleGraph (Fin n)) (C : Set (Fin n))
    (c : (G.induce Cᶜ).Coloring (Fin (b - 1))) (col₁ col₂ : Fin (b - 1)) :
    {v : Fin n // v ∈ Cᶜ} → {v : Fin n // v ∈ Cᶜ} → Prop :=
  Relation.ReflTransGen (fun u v =>
    G.Adj u.1 v.1 ∧
    (c u = col₁ ∨ c u = col₂) ∧ (c v = col₁ ∨ c v = col₂))

/-- **Theorem 2 (`tihany_3_b_3crit_kempe_chain`)**:
In ANY `(3, b)`-counterexample `G` (`b ≥ 3`, all `n ∈ ℕ`), for ANY `3`-critical set `C`,
ANY `(b - 1)`-coloring `c` of `G - C`, ANY `x ∈ C`, and ANY distinct colors `col₁ ≠ col₂`:
there exist a `col₁`-neighbor `u` of `x` and a `col₂`-neighbor `v` of `x` in `G - C`
connected by a **`(col₁, col₂)`-Kempe chain inside `G - C`**! -/
theorem tihany_3_b_3crit_kempe_chain {n b : ℕ} (hb : 3 ≤ b)
    (G : SimpleGraph (Fin n)) (hnot : ¬ G.Colorable (b + 1))
    (C : Set (Fin n))
    (hC_crit : ∀ x ∈ C, (G.induce (C \ {x})).Colorable 2)
    (c : (G.induce Cᶜ).Coloring (Fin (b - 1)))
    {x : Fin n} (hxC : x ∈ C) {col₁ col₂ : Fin (b - 1)} (h12 : col₁ ≠ col₂) :
    ∃ (u v : {w : Fin n // w ∈ Cᶜ}),
      G.Adj x u.1 ∧ c u = col₁ ∧ G.Adj x v.1 ∧ c v = col₂ ∧
      KempeReach G C c col₁ col₂ u v := by
  by_contra hno
  push Not at hno
  -- Define `Swapped v`: `v` is Kempe-reachable from SOME `col₁`-neighbor of `x` in `G - C`!
  let Swapped (v : {w : Fin n // w ∈ Cᶜ}) : Prop :=
    ∃ u : {w : Fin n // w ∈ Cᶜ}, G.Adj x u.1 ∧ c u = col₁ ∧ KempeReach G C c col₁ col₂ u v
  have hSwapped_col : ∀ v, Swapped v → c v = col₁ ∨ c v = col₂ := by
    rintro v ⟨u, _, hcu, hreach⟩
    induction hreach with
    | refl => exact Or.inl hcu
    | tail _ hstep _ => exact hstep.2.2
  -- Symmetry of Kempe step
  have hsymm : ∀ {a b' : {w : Fin n // w ∈ Cᶜ}},
      KempeReach G C c col₁ col₂ a b' → KempeReach G C c col₁ col₂ b' a := by
    intro a b' h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih =>
      exact Relation.ReflTransGen.trans
        (Relation.ReflTransGen.single ⟨hstep.1.symm, hstep.2.2, hstep.2.1⟩) ih
  -- Define swapped coloring `c'` on `G - C`!
  let c'Fun : {w : Fin n // w ∈ Cᶜ} → Fin (b - 1) := fun v =>
    if Swapped v then (if c v = col₁ then col₂ else col₁) else c v
  have hc'_valid : ∀ {p q : {w : Fin n // w ∈ Cᶜ}}, (G.induce Cᶜ).Adj p q → c'Fun p ≠ c'Fun q := by
    intro p q hpq
    have hneq : c p ≠ c q := c.valid hpq
    by_cases hp : Swapped p <;> by_cases hq : Swapped q
    · dsimp only [c'Fun]; rw [if_pos hp, if_pos hq]
      rcases hSwapped_col p hp with hp1 | hp2 <;> rcases hSwapped_col q hq with hq1 | hq2
      · exact absurd (hp1.trans hq1.symm) hneq
      · simp [hp1, hq2, h12.symm]
      · simp [hp2, hq1, h12, h12.symm]
      · exact absurd (hp2.trans hq2.symm) hneq
    · dsimp only [c'Fun]; rw [if_pos hp, if_neg hq]
      -- `q` cannot have color `col₁` or `col₂` (else `Swapped q` via `p → q`!)
      have hp_col := hSwapped_col p hp
      have hq_not12 : c q ≠ col₁ ∧ c q ≠ col₂ := by
        constructor <;> intro hqc <;> apply hq
        · rcases hp with ⟨u, hxu, hcu, hr⟩
          exact ⟨u, hxu, hcu, Relation.ReflTransGen.tail hr ⟨hpq, hp_col, Or.inl hqc⟩⟩
        · rcases hp with ⟨u, hxu, hcu, hr⟩
          exact ⟨u, hxu, hcu, Relation.ReflTransGen.tail hr ⟨hpq, hp_col, Or.inr hqc⟩⟩
      split_ifs
      · exact hq_not12.2.symm
      · exact hq_not12.1.symm
    · dsimp only [c'Fun]; rw [if_neg hp, if_pos hq]
      have hq_col := hSwapped_col q hq
      have hp_not12 : c p ≠ col₁ ∧ c p ≠ col₂ := by
        constructor <;> intro hpc <;> apply hp
        · rcases hq with ⟨u, hxu, hcu, hr⟩
          exact ⟨u, hxu, hcu, Relation.ReflTransGen.tail hr ⟨hpq.symm, hq_col, Or.inl hpc⟩⟩
        · rcases hq with ⟨u, hxu, hcu, hr⟩
          exact ⟨u, hxu, hcu, Relation.ReflTransGen.tail hr ⟨hpq.symm, hq_col, Or.inr hpc⟩⟩
      split_ifs
      · exact hp_not12.2
      · exact hp_not12.1
    · dsimp only [c'Fun]; rw [if_neg hp, if_neg hq]; exact hneq
  let c' : (G.induce Cᶜ).Coloring (Fin (b - 1)) := Coloring.mk c'Fun (fun hpq => hc'_valid hpq)
  -- By Theorem 1 applied to `c'`, `x` MUST still have a `col₁`-neighbor `w` in `G - C`!
  obtain ⟨w, hw, hxw, hcw'⟩ := tihany_3_b_3crit_hits_all_colors (by omega) G hnot C hC_crit c' hxC col₁
  change c'Fun ⟨w, hw⟩ = col₁ at hcw'
  dsimp only [c'Fun] at hcw'
  by_cases hsw : Swapped ⟨w, hw⟩
  · rw [if_pos hsw] at hcw'
    by_cases hcw1 : c ⟨w, hw⟩ = col₁
    · rw [if_pos hcw1] at hcw'; exact h12 hcw'.symm
    · rcases hSwapped_col ⟨w, hw⟩ hsw with h1 | hcw2
      · exact hcw1 h1
      · rcases hsw with ⟨u, hxu, hcu, hr⟩
        exact hno u ⟨w, hw⟩ hxu hcu hxw hcw2 hr
  · rw [if_neg hsw] at hcw'
    exact hsw ⟨⟨w, hw⟩, hxw, hcw', Relation.ReflTransGen.refl⟩

/-- **Corollary (`tihany_3_b_triangle_hits_all_colors_and_kempe`)**:
For ANY triangle `{x, y, z}` in a `(3, b)`-counterexample (`b ≥ 3`, all `n ∈ ℕ`) and ANY
`(b - 1)`-coloring `c` of `G - {x, y, z}`:
`x` hits EVERY color `col : Fin (b - 1)` in `G - {x, y, z}`, AND for every `col₁ ≠ col₂`,
`x` has a `(col₁, col₂)`-Kempe chain in `G - {x, y, z}` connecting a `col₁`-neighbor to a
`col₂`-neighbor! -/
theorem tihany_3_b_triangle_hits_all_colors_and_kempe {n b : ℕ} (hb : 3 ≤ b)
    (G : SimpleGraph (Fin n)) (hnot : ¬ G.Colorable (b + 1))
    {x y z : Fin n} (hxy : G.Adj x y) (hxz : G.Adj x z) (hyz : G.Adj y z)
    (c : (G.induce ({x, y, z} : Set (Fin n))ᶜ).Coloring (Fin (b - 1))) :
    (∀ col : Fin (b - 1), ∃ w : Fin n, ∃ (hw : w ∈ ({x, y, z} : Set (Fin n))ᶜ),
      G.Adj x w ∧ c ⟨w, hw⟩ = col) ∧
    (∀ {col₁ col₂ : Fin (b - 1)}, col₁ ≠ col₂ →
      ∃ (u v : {w : Fin n // w ∈ ({x, y, z} : Set (Fin n))ᶜ}),
        G.Adj x u.1 ∧ c u = col₁ ∧ G.Adj x v.1 ∧ c v = col₂ ∧
        KempeReach G {x, y, z} c col₁ col₂ u v) := by
  have hcrit : ∀ t ∈ ({x, y, z} : Set (Fin n)),
      (G.induce (({x, y, z} : Set (Fin n)) \ {t})).Colorable 2 := by
    intro t ht
    -- Any 2 vertices of `{x, y, z}` are trivially `2`-colorable (injective map to `Fin 2`)!
    have h2 : ∀ a b' : Fin n, a ≠ b' → (G.induce ({a, b'} : Set (Fin n))).Colorable 2 := by
      intro a b' hab
      refine ⟨Coloring.mk (fun v => if v.1 = a then 0 else 1) ?_⟩
      intro p q hpq
      have hp := p.2; have hq := q.2
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp hq
      rcases hp with hpa | hpb <;> rcases hq with hqa | hqb
      · exact absurd (Subtype.ext (hpa.trans hqa.symm)) hpq.ne
      · simp [hpa, hqb, hab.symm]
      · simp [hpb, hqa, hab.symm]
      · exact absurd (Subtype.ext (hpb.trans hqb.symm)) hpq.ne
    have hsub : ∀ S T : Set (Fin n), S ⊆ T → (G.induce T).Colorable 2 → (G.induce S).Colorable 2 := by
      intro S T hST ⟨c2⟩
      exact ⟨Coloring.mk (fun v => c2 ⟨v.1, hST v.2⟩) fun hpq => c2.valid hpq⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
    rcases ht with rfl | rfl | rfl
    · exact hsub _ {y, z} (fun w ⟨hw1, hw2⟩ => by simp at hw1 hw2 ⊢; tauto) (h2 y z hyz.ne)
    · exact hsub _ {x, z} (fun w ⟨hw1, hw2⟩ => by simp at hw1 hw2 ⊢; tauto) (h2 x z hxz.ne)
    · exact hsub _ {x, y} (fun w ⟨hw1, hw2⟩ => by simp at hw1 hw2 ⊢; tauto) (h2 x y hxy.ne)
  exact ⟨fun col => tihany_3_b_3crit_hits_all_colors (by omega) G hnot {x, y, z} hcrit c (by simp) col,
    fun h12 => tihany_3_b_3crit_kempe_chain hb G hnot {x, y, z} hcrit c (by simp) h12⟩

end Erdos628Tihany3bOddCycleKempe
