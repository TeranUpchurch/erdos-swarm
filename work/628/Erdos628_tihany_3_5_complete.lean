import Mathlib

/-!
# Erdős Problem #628 — Erdős–Lovász Tihany Conjecture for `(s, t) = (3, 5)`: COMPLETE

**Capstone (`erdos_lovasz_tihany_3_5`, Stiebitz 1988, ALL `n`)**: every graph on `Fin n` with
`¬ G.Colorable 6` and no `K_7` has vertex-disjoint induced subgraphs `A, B` with
`χ(G[A]) ≥ 3` and `χ(G[B]) ≥ 5`.

This file is self-contained. It joins two verified files verbatim:
1. `Erdos628_tihany_3_3_and_3_4_complete.lean`, covering the cases `ω ≤ 3`, `ω = 5` and `ω = 6`.
2. `Erdos628_tihany_3_5_omega4_complete.lean` (File #97), covering the case `ω = 4`.

Pure math, standard Lean 4 axioms only.
-/

-- =============================================================================
-- ERDŐS–LOVÁSZ TIHANY CONJECTURE (Erdős Problem #628, OMA R1.H2):
-- COMPLETE, UNCONDITIONAL, SELF-CONTAINED LEAN 4 PROOFS OF:
--   1. (erdos_lovasz_tihany_3_3): Brown–Jung (1969) for ALL n ∈ ℕ
--      (∀ G : SimpleGraph (Fin n), ¬ G.Colorable 4 → G.CliqueFree 5 → (3, 3)-split)
--   2. (erdos_lovasz_tihany_3_4): Mozhan / Stiebitz (1987) for ALL n ∈ ℕ
--      (∀ G : SimpleGraph (Fin n), ¬ G.Colorable 5 → G.CliqueFree 6 → (3, 4)-split)
-- Zero axioms beyond standard Lean 4 (propext, Classical.choice, Quot.sound).
-- =============================================================================


-- Erdős–Lovász Tihany Conjecture (Erdős Problem #628, OMA R1.H2) — Top-Clique Case for ALL (3, b):
--
-- For ALL `b ≥ 3` and ALL `n ∈ ℕ`:
-- If `G` is a `(b + 2)`-chromatic, `K_{b+2}`-free graph (`¬ G.Colorable (b + 1)` and `G.CliqueFree (b + 2)`)
-- that contains a `K_{b+1}` clique `Q`, then `G` admits a `(3, b)`-Tihany split:
-- two disjoint vertex sets `A, B ⊆ V(G)` with `¬ (G.induce A).Colorable 2` and `¬ (G.induce B).Colorable (b - 1)`!
--
-- This closes the entire `ω(G) = b + 1` branch of the Erdős–Lovász Tihany conjecture for `(3, b)`
-- simultaneously for ALL `b ≥ 3` (`(3, 3), (3, 4), (3, 5), ...`) and ALL `n ∈ ℕ`!

namespace Erdos628Tihany3BClique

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

/-- Reachability inside `R = Qᶜ`. -/
private def RReach {n : ℕ} (G : SimpleGraph (Fin n)) (Q : Finset (Fin n))
    (x y : ↥(Q : Set (Fin n))ᶜ) : Prop :=
  Relation.ReflTransGen (fun u v : ↥(Q : Set (Fin n))ᶜ => G.Adj u.1 v.1) x y

private lemma RReach.symm {n : ℕ} {G : SimpleGraph (Fin n)} {Q : Finset (Fin n)}
    {x y : ↥(Q : Set (Fin n))ᶜ} (h : RReach G Q x y) : RReach G Q y x := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head hbc.symm ih

private lemma RReach.trans {n : ℕ} {G : SimpleGraph (Fin n)} {Q : Finset (Fin n)}
    {x y z : ↥(Q : Set (Fin n))ᶜ} (h1 : RReach G Q x y) (h2 : RReach G Q y z) :
    RReach G Q x z :=
  Relation.ReflTransGen.trans h1 h2

/-- Two `2`-colorings of a connected component of `G[R]` have the same parity relation. -/
private lemma two_col_parity {n : ℕ} {G : SimpleGraph (Fin n)} {Q : Finset (Fin n)}
    (c₁ c₂ : (G.induce (Q : Set (Fin n))ᶜ).Coloring (Fin 2))
    {x y : ↥(Q : Set (Fin n))ᶜ} (h : RReach G Q x y) :
    c₁ x = c₁ y ↔ c₂ x = c₂ y := by
  induction h with
  | refl => simp
  | @tail u v _ huv ih =>
    have h1 : c₁ u ≠ c₁ v := c₁.valid huv
    have h2 : c₂ u ≠ c₂ v := c₂.valid huv
    have hfin2 : ∀ a b c : Fin 2, b ≠ c → (a = c ↔ a ≠ b) := by
      intro a b c hbc
      fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all
    rw [hfin2 (c₁ x) (c₁ u) (c₁ v) h1, hfin2 (c₂ x) (c₂ u) (c₂ v) h2, not_iff_not]
    exact ih

/-- **Main Theorem (`tihany_3_b_of_has_clique`)**:
For ALL `b ≥ 3` and ALL `n ∈ ℕ`, if `G` is `(b + 2)`-chromatic (`¬ G.Colorable (b + 1)`),
`K_{b+2}`-free, and contains a `K_{b+1}` clique `Q`, then `G` contains disjoint subsets
`A, B ⊆ Fin n` with `¬ (G.induce A).Colorable 2` and `¬ (G.induce B).Colorable (b - 1)`. -/
theorem tihany_3_b_of_has_clique {n b : ℕ} (hb : 3 ≤ b) (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (b + 1))
    (hcf : G.CliqueFree (b + 2))
    (Q : Finset (Fin n)) (hQcl : G.IsClique (Q : Set (Fin n))) (hQcard : Q.card = b + 1) :
    ∃ A B : Set (Fin n), Disjoint A B ∧
      ¬ (G.induce A).Colorable 2 ∧ ¬ (G.induce B).Colorable (b - 1) := by
  by_contra hno
  push Not at hno
  -- Step 1: For every `q ∈ Q`, `Q \ {q}` is a `K_b`, so `G[Qᶜ ∪ {q}]` must be `2`-colorable.
  have hRq_col : ∀ q ∈ Q, (G.induce ((Q.erase q : Finset (Fin n)) : Set (Fin n))ᶜ).Colorable 2 := by
    intro q hq
    have hKcl : G.IsClique ((Q.erase q : Finset (Fin n)) : Set (Fin n)) :=
      hQcl.subset (by intro x hx; exact Finset.mem_of_mem_erase hx)
    have hKcard : (Q.erase q).card = b := by
      rw [Finset.card_erase_of_mem hq, hQcard]; omega
    have hK_not : ¬ (G.induce ((Q.erase q : Finset (Fin n)) : Set (Fin n))).Colorable (b - 1) :=
      clique_not_colorable (by omega) G (Q.erase q) hKcl hKcard
    by_contra hA_not
    exact hK_not (hno ((Q.erase q : Finset (Fin n)) : Set (Fin n))ᶜ
      ((Q.erase q : Finset (Fin n)) : Set (Fin n)) disjoint_compl_left hA_not)
  -- Pick an arbitrary `q₀ ∈ Q` to get a global `2`-coloring `cR` of `G[Qᶜ]`.
  have hQne : Q.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨q₀, hq₀⟩ := hQne
  obtain ⟨cRq₀⟩ := hRq_col q₀ hq₀
  have hsubR : ∀ {q : Fin n}, ∀ x : ↥(Q : Set (Fin n))ᶜ,
      x.1 ∈ ((Q.erase q : Finset (Fin n)) : Set (Fin n))ᶜ := by
    intro q x hx; exact x.2 (Finset.mem_of_mem_erase hx)
  let cR : (G.induce (Q : Set (Fin n))ᶜ).Coloring (Fin 2) :=
    Coloring.mk (fun x => cRq₀ ⟨x.1, hsubR x⟩) (fun {x y} hxy => cRq₀.valid hxy)
  -- Step 2: Every `q ∈ Q` can only touch ONE color class of `cR` inside any component `Comp x`.
  have hq_one_side : ∀ (q : Fin n), q ∈ Q → ∀ (x y₀ y₁ : ↥(Q : Set (Fin n))ᶜ),
      RReach G Q x y₀ → RReach G Q x y₁ →
      G.Adj q y₀.1 → G.Adj q y₁.1 → cR y₀ = cR y₁ := by
    intro q hq x y₀ y₁ hy₀ hy₁ hqy₀ hqy₁
    obtain ⟨cq⟩ := hRq_col q hq
    let cqR : (G.induce (Q : Set (Fin n))ᶜ).Coloring (Fin 2) :=
      Coloring.mk (fun z => cq ⟨z.1, hsubR z⟩) (fun {u v} huv => cq.valid huv)
    have hq_in : q ∈ ((Q.erase q : Finset (Fin n)) : Set (Fin n))ᶜ := by
      simp [Finset.mem_erase]
    have h0 : cq ⟨q, hq_in⟩ ≠ cq ⟨y₀.1, hsubR y₀⟩ := cq.valid hqy₀
    have h1 : cq ⟨q, hq_in⟩ ≠ cq ⟨y₁.1, hsubR y₁⟩ := cq.valid hqy₁
    have hceq : cqR y₀ = cqR y₁ := by
      change cq ⟨y₀.1, hsubR y₀⟩ = cq ⟨y₁.1, hsubR y₁⟩
      apply Fin.ext
      have ha := (cq ⟨q, hq_in⟩).isLt
      have hb0 := (cq ⟨y₀.1, hsubR y₀⟩).isLt
      have hb1 := (cq ⟨y₁.1, hsubR y₁⟩).isLt
      have h0' : (cq ⟨q, hq_in⟩).val ≠ (cq ⟨y₀.1, hsubR y₀⟩).val := fun h => h0 (Fin.ext h)
      have h1' : (cq ⟨q, hq_in⟩).val ≠ (cq ⟨y₁.1, hsubR y₁⟩).val := fun h => h1 (Fin.ext h)
      omega
    exact (two_col_parity cR cqR (hy₀.symm.trans hy₁)).mpr hceq
  -- Step 3: For each component `C : Set (↥(Q : Set (Fin n))ᶜ)`, show it can be colored into `Q`
  -- compatibly with `Q` itself!
  let Comp : ↥(Q : Set (Fin n))ᶜ → Set ↥(Q : Set (Fin n))ᶜ := fun x => {y | RReach G Q x y}
  have hComp_eq : ∀ {x y : ↥(Q : Set (Fin n))ᶜ}, G.Adj x.1 y.1 → Comp x = Comp y := by
    intro x y hxy
    ext z
    constructor
    · intro hz; exact RReach.trans (Relation.ReflTransGen.single hxy.symm) hz
    · intro hz; exact RReach.trans (Relation.ReflTransGen.single hxy) hz
  have hComp_mem : ∀ x : ↥(Q : Set (Fin n))ᶜ, x ∈ Comp x := fun _ => Relation.ReflTransGen.refl
  -- For any component `C = Comp x`, there exists a map `f : ↥(Q : Set (Fin n))ᶜ → Q` that is valid
  -- on `C` and against `Q`.
  have hComp_colorable : ∀ C : Set ↥(Q : Set (Fin n))ᶜ, (∃ x, C = Comp x) →
      ∃ f : ↥(Q : Set (Fin n))ᶜ → Q,
        (∀ u ∈ C, ∀ v ∈ C, G.Adj u.1 v.1 → f u ≠ f v) ∧
        (∀ u ∈ C, ∀ q : Q, G.Adj u.1 q.1 → f u ≠ q) := by
    rintro C ⟨x, rfl⟩
    let Q0 : Finset (Fin n) := Q.filter (fun q => ∃ y ∈ Comp x, cR y = 0 ∧ G.Adj q y.1)
    let Q1 : Finset (Fin n) := Q.filter (fun q => ∃ y ∈ Comp x, cR y = 1 ∧ G.Adj q y.1)
    have hQ01_disj : Disjoint Q0 Q1 := by
      rw [Finset.disjoint_left]
      intro q h0 h1
      obtain ⟨hq, y₀, hy₀, hc0, hqy₀⟩ := Finset.mem_filter.mp h0
      obtain ⟨_, y₁, hy₁, hc1, hqy₁⟩ := Finset.mem_filter.mp h1
      have heq := hq_one_side q hq x y₀ y₁ hy₀ hy₁ hqy₀ hqy₁
      rw [hc0, hc1] at heq; exact absurd heq (by decide)
    -- Helper: if we have two distinct `q0, q1 ∈ Q` with `q0 ∉ Q0` and `q1 ∉ Q1`, color `cR = 0` with `q0`, `cR = 1` with `q1`.
    have htwo : ∀ (q0 q1 : Q), q0 ≠ q1 → q0.1 ∉ Q0 → q1.1 ∉ Q1 →
        ∃ f : ↥(Q : Set (Fin n))ᶜ → Q,
          (∀ u ∈ Comp x, ∀ v ∈ Comp x, G.Adj u.1 v.1 → f u ≠ f v) ∧
          (∀ u ∈ Comp x, ∀ q : Q, G.Adj u.1 q.1 → f u ≠ q) := by
      intro q0 q1 hne hq0_not hq1_not
      refine ⟨fun u => if cR u = 0 then q0 else q1, ?_, ?_⟩
      · intro u _ v _ huv
        have hcu : cR u ≠ cR v := cR.valid huv
        dsimp only
        by_cases h1 : cR u = 0
        · rw [if_pos h1]
          by_cases h2 : cR v = 0
          · exact absurd (h1.trans h2.symm) hcu
          · rw [if_neg h2]; exact hne
        · rw [if_neg h1]
          by_cases h2 : cR v = 0
          · rw [if_pos h2]; exact hne.symm
          · rw [if_neg h2]
            have hcu1 : cR u = 1 := Fin.ext (by have := (cR u).isLt; have : (cR u).val ≠ 0 := fun h => h1 (Fin.ext h); omega)
            have hcv1 : cR v = 1 := Fin.ext (by have := (cR v).isLt; have : (cR v).val ≠ 0 := fun h => h2 (Fin.ext h); omega)
            exact absurd (hcu1.trans hcv1.symm) hcu
      · intro u hu q huq
        dsimp only
        split_ifs with h1
        · intro heq; subst heq
          exact hq0_not (Finset.mem_filter.mpr ⟨q0.2, u, hu, h1, huq.symm⟩)
        · intro heq; subst heq
          have hc1 : cR u = 1 := Fin.ext (by have := (cR u).isLt; have : (cR u).val ≠ 0 := fun h => h1 (Fin.ext h); omega)
          exact hq1_not (Finset.mem_filter.mpr ⟨q1.2, u, hu, hc1, huq.symm⟩)
    -- Helper: symmetric case when ALL `q ∈ Q` are in `Q_side` (so the other side `Q_other = ∅`).
    have hall_side : ∀ (side : Fin 2),
        (∀ q ∈ Q, ¬ ∃ y ∈ Comp x, cR y ≠ side ∧ G.Adj q y.1) →
        ∃ f : ↥(Q : Set (Fin n))ᶜ → Q,
          (∀ u ∈ Comp x, ∀ v ∈ Comp x, G.Adj u.1 v.1 → f u ≠ f v) ∧
          (∀ u ∈ Comp x, ∀ q : Q, G.Adj u.1 q.1 → f u ≠ q) := by
      intro side hno_other
      -- Claim: there exists `qstar ∈ Q` such that EVERY `u ∈ Comp x` with `cR u = side` misses some `q ∈ Q \ {qstar}`.
      have hex_qstar : ∃ qstar : Q, ∀ u ∈ Comp x, cR u = side →
          ∃ q : Q, q ≠ qstar ∧ ¬ G.Adj u.1 q.1 := by
        by_contra hfail
        push Not at hfail
        -- Pick two distinct `q₁, q₂ ∈ Q` (since `|Q| = b + 1 ≥ 4`).
        have hQ2 : 2 ≤ Q.card := by omega
        obtain ⟨q₁, hq₁, q₂, hq₂, hq12⟩ := Finset.one_lt_card.mp (by omega : 1 < Q.card)
        obtain ⟨v₁, hv₁C, _, hv₁adj⟩ := hfail ⟨q₁, hq₁⟩
        obtain ⟨v₂, hv₂C, _, hv₂adj⟩ := hfail ⟨q₂, hq₂⟩
        -- Since `G` is `K_{b+2}`-free, `v₁` is NOT adjacent to `q₁` (else `Q ∪ {v₁}` is a `K_{b+2}`).
        have hv₁_not_q1 : ¬ G.Adj v₁.1 q₁ := by
          intro hbad
          apply hcf (insert v₁.1 Q)
          refine ⟨?_, ?_⟩
          · intro a ha b hb hab
            simp only [Finset.coe_insert, Set.mem_insert_iff] at ha hb
            rcases ha with rfl | haQ <;> rcases hb with rfl | hbQ
            · exact absurd rfl hab
            · by_cases hbq1 : b = q₁
              · rw [hbq1]; exact hbad
              · exact hv₁adj ⟨b, hbQ⟩ (fun h => hbq1 (congrArg Subtype.val h))
            · by_cases haq1 : a = q₁
              · rw [haq1]; exact hbad.symm
              · exact (hv₁adj ⟨a, haQ⟩ (fun h => haq1 (congrArg Subtype.val h))).symm
            · exact hQcl haQ hbQ hab
          · rw [Finset.card_insert_of_notMem v₁.2, hQcard]
        have hv12_ne : v₁.1 ≠ v₂.1 := by
          intro heq
          have h1 : G.Adj v₂.1 q₁ := hv₂adj ⟨q₁, hq₁⟩ (fun h => hq12 (congrArg Subtype.val h))
          rw [← heq] at h1
          exact hv₁_not_q1 h1
        -- Pick `q₃ ∈ Q \ {q₁, q₂}` (exists since `|Q| = b + 1 ≥ 4`).
        have hQ3_ne : (Q.erase q₁ |>.erase q₂).Nonempty := by
          apply Finset.card_pos.mp
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hq12.symm, hq₂⟩),
              Finset.card_erase_of_mem hq₁, hQcard]
          omega
        obtain ⟨q₃, hq₃_mem⟩ := hQ3_ne
        have hq32 : q₃ ≠ q₂ := (Finset.mem_erase.mp hq₃_mem).1
        have hq31 : q₃ ≠ q₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hq₃_mem).2).1
        have hq₃ : q₃ ∈ Q := (Finset.mem_erase.mp (Finset.mem_erase.mp hq₃_mem).2).2
        -- Build disjoint `T = {v₁, q₂, q₃}` (`K_3`) and `K = {v₂} ∪ (Q \ {q₂, q₃})` (`K_b`)!
        let T : Finset (Fin n) := {v₁.1, q₂, q₃}
        let K : Finset (Fin n) := insert v₂.1 ((Q.erase q₂).erase q₃)
        have hv₁_ne_q2 : v₁.1 ≠ q₂ := fun h => v₁.2 (h ▸ hq₂)
        have hv₁_ne_q3 : v₁.1 ≠ q₃ := fun h => v₁.2 (h ▸ hq₃)
        have hTcard : T.card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [hv₁_ne_q2, hv₁_ne_q3]),
              Finset.card_pair hq32.symm]
        have hTcl : G.IsClique (T : Set (Fin n)) := by
          intro a ha b hb hab
          simp only [T, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
          rcases ha with ha1 | ha2 | ha3 <;> rcases hb with hb1 | hb2 | hb3
          · exact absurd (ha1.trans hb1.symm) hab
          · rw [ha1, hb2]; exact hv₁adj ⟨q₂, hq₂⟩ (fun h => hq12 (congrArg Subtype.val h).symm)
          · rw [ha1, hb3]; exact hv₁adj ⟨q₃, hq₃⟩ (fun h => hq31 (congrArg Subtype.val h))
          · rw [ha2, hb1]; exact (hv₁adj ⟨q₂, hq₂⟩ (fun h => hq12 (congrArg Subtype.val h).symm)).symm
          · exact absurd (ha2.trans hb2.symm) hab
          · rw [ha2, hb3]; exact hQcl hq₂ hq₃ hq32.symm
          · rw [ha3, hb1]; exact (hv₁adj ⟨q₃, hq₃⟩ (fun h => hq31 (congrArg Subtype.val h))).symm
          · rw [ha3, hb2]; exact hQcl hq₃ hq₂ hq32
          · exact absurd (ha3.trans hb3.symm) hab
        have hKcard : K.card = b := by
          have hv2_not : v₂.1 ∉ (Q.erase q₂).erase q₃ := fun h =>
            v₂.2 (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))
          rw [Finset.card_insert_of_notMem hv2_not,
              Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hq32, hq₃⟩),
              Finset.card_erase_of_mem hq₂, hQcard]
          omega
        have hKcl : G.IsClique (K : Set (Fin n)) := by
          intro a ha b hb hab
          simp only [K, Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at ha hb
          rcases ha with rfl | haQ <;> rcases hb with rfl | hbQ
          · exact absurd rfl hab
          · have hb_ne2 : b ≠ q₂ := (Finset.mem_erase.mp (Finset.mem_erase.mp hbQ).2).1
            have hb_inQ : b ∈ Q := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hbQ)
            exact hv₂adj ⟨b, hb_inQ⟩ (fun h => hb_ne2 (congrArg Subtype.val h))
          · have ha_ne2 : a ≠ q₂ := (Finset.mem_erase.mp (Finset.mem_erase.mp haQ).2).1
            have ha_inQ : a ∈ Q := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase haQ)
            exact (hv₂adj ⟨a, ha_inQ⟩ (fun h => ha_ne2 (congrArg Subtype.val h))).symm
          · exact hQcl (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase haQ))
              (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hbQ)) hab
        have hTK_disj : Disjoint (T : Set (Fin n)) (K : Set (Fin n)) := by
          rw [Set.disjoint_left]
          intro z hzT hzK
          simp only [T, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hzT
          simp only [K, Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, Finset.mem_erase] at hzK
          rcases hzT with rfl | rfl | rfl
          · rcases hzK with h | ⟨_, _, hQmem⟩
            · exact hv12_ne h
            · exact v₁.2 hQmem
          · rcases hzK with h | ⟨_, hne2, _⟩
            · exact v₂.2 (h ▸ hq₂)
            · exact hne2 rfl
          · rcases hzK with h | ⟨hne3, _, _⟩
            · exact v₂.2 (h ▸ hq₃)
            · exact hne3 rfl
        have hT_not : ¬ (G.induce (T : Set (Fin n))).Colorable 2 :=
          clique_not_colorable (by omega) G T hTcl hTcard
        have hK_not : ¬ (G.induce (K : Set (Fin n))).Colorable (b - 1) :=
          clique_not_colorable (by omega) G K hKcl hKcard
        exact hK_not (hno (T : Set (Fin n)) (K : Set (Fin n)) hTK_disj hT_not)
      -- Now use `qstar` to color the component!
      obtain ⟨qstar, hqstar⟩ := hex_qstar
      let f : ↥(Q : Set (Fin n))ᶜ → Q := fun u =>
        if hu : u ∈ Comp x ∧ cR u = side then Classical.choose (hqstar u hu.1 hu.2)
        else qstar
      refine ⟨f, ?_, ?_⟩
      · intro u hu v hv huv
        have hcu : cR u ≠ cR v := cR.valid huv
        by_cases hus : cR u = side
        · have hvs : cR v ≠ side := fun h => hcu (hus.trans h.symm)
          have hfu : f u = Classical.choose (hqstar u hu hus) := by
            dsimp only [f]; rw [dif_pos ⟨hu, hus⟩]
          have hfv : f v = qstar := by
            dsimp only [f]; rw [dif_neg (fun h => hvs h.2)]
          rw [hfu, hfv]
          exact (Classical.choose_spec (hqstar u hu hus)).1
        · have hvs : cR v = side := Fin.ext (by
            have := (cR u).isLt; have := (cR v).isLt; have := side.isLt
            have h1 : (cR u).val ≠ (cR v).val := fun h => hcu (Fin.ext h)
            have h2 : (cR u).val ≠ side.val := fun h => hus (Fin.ext h)
            omega)
          have hfu : f u = qstar := by
            dsimp only [f]; rw [dif_neg (fun h => hus h.2)]
          have hfv : f v = Classical.choose (hqstar v hv hvs) := by
            dsimp only [f]; rw [dif_pos ⟨hv, hvs⟩]
          rw [hfu, hfv]
          exact (Classical.choose_spec (hqstar v hv hvs)).1.symm
      · intro u hu q huq
        by_cases hus : cR u = side
        · have hfu : f u = Classical.choose (hqstar u hu hus) := by
            dsimp only [f]; rw [dif_pos ⟨hu, hus⟩]
          rw [hfu]
          intro heq
          exact (Classical.choose_spec (hqstar u hu hus)).2 (heq.symm ▸ huq)
        · exact absurd ⟨u, hu, hus, huq.symm⟩ (hno_other q.1 q.2)
    -- Now split on whether `Q0 = Q`, `Q1 = Q`, or neither!
    by_cases hQ0_all : Q0 = Q
    · apply hall_side 0
      intro q hq ⟨y, hy, hcy, hqy⟩
      have hcy1 : cR y = 1 := Fin.ext (by have := (cR y).isLt; have : (cR y).val ≠ 0 := fun h => hcy (Fin.ext h); omega)
      have hq0 : q ∈ Q0 := hQ0_all ▸ hq
      have hq1 : q ∈ Q1 := Finset.mem_filter.mpr ⟨hq, y, hy, hcy1, hqy⟩
      exact Finset.disjoint_left.mp hQ01_disj hq0 hq1
    · by_cases hQ1_all : Q1 = Q
      · apply hall_side 1
        intro q hq ⟨y, hy, hcy, hqy⟩
        have hcy0 : cR y = 0 := Fin.ext (by have := (cR y).isLt; have : (cR y).val ≠ 1 := fun h => hcy (Fin.ext h); omega)
        have hq1 : q ∈ Q1 := hQ1_all ▸ hq
        have hq0 : q ∈ Q0 := Finset.mem_filter.mpr ⟨hq, y, hy, hcy0, hqy⟩
        exact Finset.disjoint_left.mp hQ01_disj hq0 hq1
      · -- Neither `Q0 = Q` nor `Q1 = Q`: pick `q0 ∈ Q \ Q0` and `q1 ∈ Q \ Q1` with `q0 ≠ q1`!
        have hQ0_sub : Q0 ⊆ Q := Finset.filter_subset _ _
        have hQ1_sub : Q1 ⊆ Q := Finset.filter_subset _ _
        by_cases hQ0_ne : Q0.Nonempty
        · by_cases hQ1_ne : Q1.Nonempty
          · obtain ⟨a, ha⟩ := hQ1_ne
            obtain ⟨c, hc⟩ := hQ0_ne
            have haQ : a ∈ Q := hQ1_sub ha
            have hcQ : c ∈ Q := hQ0_sub hc
            have ha_not0 : a ∉ Q0 := fun h => Finset.disjoint_left.mp hQ01_disj h ha
            have hc_not1 : c ∉ Q1 := fun h => Finset.disjoint_left.mp hQ01_disj hc h
            have hac : a ≠ c := fun h => ha_not0 (h ▸ hc)
            exact htwo ⟨a, haQ⟩ ⟨c, hcQ⟩ (fun h => hac (congrArg Subtype.val h)) ha_not0 hc_not1
          · -- `Q1 = ∅`, `Q0 ≠ Q`: pick `a ∈ Q \ Q0` and any `c ∈ Q \ {a}`!
            rw [Finset.not_nonempty_iff_eq_empty] at hQ1_ne
            have hex_a : (Q \ Q0).Nonempty := Finset.sdiff_nonempty.mpr (fun h => hQ0_all (Finset.Subset.antisymm hQ0_sub h))
            obtain ⟨a, ha⟩ := hex_a
            obtain ⟨haQ, ha_not0⟩ := Finset.mem_sdiff.mp ha
            obtain ⟨c, hc⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem haQ, hQcard]; omega : 0 < (Q.erase a).card)
            obtain ⟨hca, hcQ⟩ := Finset.mem_erase.mp hc
            exact htwo ⟨a, haQ⟩ ⟨c, hcQ⟩ (fun h => hca (congrArg Subtype.val h).symm) ha_not0 (by rw [hQ1_ne]; simp)
        · -- `Q0 = ∅`, `Q1 ≠ Q`: pick `c ∈ Q \ Q1` and any `a ∈ Q \ {c}`!
          rw [Finset.not_nonempty_iff_eq_empty] at hQ0_ne
          have hex_c : (Q \ Q1).Nonempty := Finset.sdiff_nonempty.mpr (fun h => hQ1_all (Finset.Subset.antisymm hQ1_sub h))
          obtain ⟨c, hc⟩ := hex_c
          obtain ⟨hcQ, hc_not1⟩ := Finset.mem_sdiff.mp hc
          obtain ⟨a, ha⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hcQ, hQcard]; omega : 0 < (Q.erase c).card)
          obtain ⟨hac, haQ⟩ := Finset.mem_erase.mp ha
          exact htwo ⟨a, haQ⟩ ⟨c, hcQ⟩ (fun h => hac (congrArg Subtype.val h)) (by rw [hQ0_ne]; simp) hc_not1
  -- Step 4: Assemble a global `(b + 1)`-coloring of `G` via `Q ≃ Fin (b + 1)`!
  let eQ : Q ≃ Fin (b + 1) := Finset.equivFinOfCardEq hQcard
  let compCol : Set ↥(Q : Set (Fin n))ᶜ → (↥(Q : Set (Fin n))ᶜ → Q) := fun C =>
    if h : ∃ x, C = Comp x then Classical.choose (hComp_colorable C h) else fun _ => ⟨q₀, hq₀⟩
  let colorQ : Fin n → Q := fun v =>
    if hv : v ∈ Q then ⟨v, hv⟩
    else compCol (Comp ⟨v, hv⟩) ⟨v, hv⟩
  apply hnot
  refine ⟨Coloring.mk (fun v => eQ (colorQ v)) ?_⟩
  intro u v huv heq
  have hcol_eq : colorQ u = colorQ v := eQ.injective heq
  by_cases hu : u ∈ Q
  · by_cases hv : v ∈ Q
    · dsimp only [colorQ] at hcol_eq; rw [dif_pos hu, dif_pos hv] at hcol_eq
      exact huv.ne (congrArg Subtype.val hcol_eq)
    · dsimp only [colorQ] at hcol_eq; rw [dif_pos hu, dif_neg hv] at hcol_eq
      have hv_ex : ∃ x, Comp ⟨v, hv⟩ = Comp x := ⟨⟨v, hv⟩, rfl⟩
      have hspec := Classical.choose_spec (hComp_colorable (Comp ⟨v, hv⟩) hv_ex)
      have hcc : compCol (Comp ⟨v, hv⟩) = Classical.choose (hComp_colorable (Comp ⟨v, hv⟩) hv_ex) := by
        dsimp only [compCol]; rw [dif_pos hv_ex]
      rw [hcc] at hcol_eq
      exact hspec.2 ⟨v, hv⟩ (hComp_mem ⟨v, hv⟩) ⟨u, hu⟩ huv.symm hcol_eq.symm
  · by_cases hv : v ∈ Q
    · dsimp only [colorQ] at hcol_eq; rw [dif_neg hu, dif_pos hv] at hcol_eq
      have hu_ex : ∃ x, Comp ⟨u, hu⟩ = Comp x := ⟨⟨u, hu⟩, rfl⟩
      have hspec := Classical.choose_spec (hComp_colorable (Comp ⟨u, hu⟩) hu_ex)
      have hcc : compCol (Comp ⟨u, hu⟩) = Classical.choose (hComp_colorable (Comp ⟨u, hu⟩) hu_ex) := by
        dsimp only [compCol]; rw [dif_pos hu_ex]
      rw [hcc] at hcol_eq
      exact hspec.2 ⟨u, hu⟩ (hComp_mem ⟨u, hu⟩) ⟨v, hv⟩ huv hcol_eq
    · dsimp only [colorQ] at hcol_eq; rw [dif_neg hu, dif_neg hv] at hcol_eq
      have hCeq : Comp ⟨u, hu⟩ = Comp ⟨v, hv⟩ := hComp_eq huv
      rw [← hCeq] at hcol_eq
      have hu_ex : ∃ x, Comp ⟨u, hu⟩ = Comp x := ⟨⟨u, hu⟩, rfl⟩
      have hspec := Classical.choose_spec (hComp_colorable (Comp ⟨u, hu⟩) hu_ex)
      have hcc : compCol (Comp ⟨u, hu⟩) = Classical.choose (hComp_colorable (Comp ⟨u, hu⟩) hu_ex) := by
        dsimp only [compCol]; rw [dif_pos hu_ex]
      rw [hcc] at hcol_eq
      have hv_in : ⟨v, hv⟩ ∈ Comp ⟨u, hu⟩ := Relation.ReflTransGen.single huv
      exact hspec.1 ⟨u, hu⟩ (hComp_mem ⟨u, hu⟩) ⟨v, hv⟩ hv_in huv hcol_eq

end Erdos628Tihany3BClique


-- Erdős–Lovász Tihany Conjecture (Erdős Problem #628, OMA R1.H2) — General (a, b) Theorem for ω(G) ∈ {a, b}:
--
-- For ALL `a ≥ 2`, `b ≥ 2`, and ALL `n ∈ ℕ`:
--   1. (tihany_general_ab_of_omega_eq_b): Every `(a + b - 1)`-chromatic, `K_{b+1}`-free graph `G`
--      containing a `K_b` clique (`ω(G) = b`) admits an `(a, b)`-Tihany split!
--   2. (tihany_general_ab_of_omega_eq_a): By symmetry, every `(a + b - 1)`-chromatic, `K_{a+1}`-free
--      graph `G` containing a `K_a` clique (`ω(G) = a`) ALSO admits an `(a, b)`-Tihany split!
--
-- This closes BOTH `ω(G) = a` AND `ω(G) = b` simultaneously for EVERY pair `(a, b)` (`a, b ≥ 2`)
-- and ALL `n ∈ ℕ`!

namespace Erdos628TihanyGeneralABOmegaAB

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

/-- **Theorem 1 (`tihany_general_ab_of_omega_eq_b`)**:
For ALL `a ≥ 2, b ≥ 2` and ALL `n ∈ ℕ`, if `G` is `(a + b - 1)`-chromatic
(`¬ G.Colorable (a + b - 2)`), `K_{b+1}`-free, and contains a `K_b` clique `T`, then `G` admits
an `(a, b)`-Tihany split (`Disjoint A B`, `¬ G[A].Colorable (a - 1)`, `¬ G[B].Colorable (b - 1)`). -/
theorem tihany_general_ab_of_omega_eq_b {n a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (a + b - 2))
    (hcf : G.CliqueFree (b + 1))
    (T : Finset (Fin n)) (hTcl : G.IsClique (T : Set (Fin n))) (hTcard : T.card = b) :
    ∃ A B : Set (Fin n), Disjoint A B ∧
      ¬ (G.induce A).Colorable (a - 1) ∧ ¬ (G.induce B).Colorable (b - 1) := by
  have hT_not : ¬ (G.induce (T : Set (Fin n))).Colorable (b - 1) :=
    clique_not_colorable (by omega) G T hTcl hTcard
  by_contra hno
  push Not at hno
  -- Since `T` is a `K_b` and `G` has no `(a, b)`-split, `G - T` must be `(a - 1)`-colorable!
  have hR_col : (G.induce (T : Set (Fin n))ᶜ).Colorable (a - 1) := by
    by_contra hA_not
    exact hT_not (hno (T : Set (Fin n))ᶜ (T : Set (Fin n)) disjoint_compl_left hA_not)
  obtain ⟨cR⟩ := hR_col
  -- Since `G` is `K_{b+1}`-free, every `z ∉ T` misses at least one vertex `q ∈ T`!
  have hmiss : ∀ z : Fin n, z ∉ T → ∃ q : T, ¬ G.Adj z q.1 := by
    intro z hzT
    by_contra hall
    push Not at hall
    apply hcf (insert z T)
    refine ⟨?_, ?_⟩
    · intro x hx y hy hxy
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
      rcases hx with hx1 | hxT <;> rcases hy with hy1 | hyT
      · exact absurd (hx1.trans hy1.symm) hxy
      · rw [hx1]; exact hall ⟨y, hyT⟩
      · rw [hy1]; exact (hall ⟨x, hxT⟩).symm
      · exact hTcl hxT hyT hxy
    · rw [Finset.card_insert_of_notMem hzT, hTcard]
  -- Construct a proper `(a + b - 2)`-coloring of `G`:
  --   • `q ∈ T`              ↦ `eT q ∈ {0, ..., b - 1}`
  --   • `z ∉ T, cR z = 0`    ↦ `eT (miss z) ∈ {0, ..., b - 1}`
  --   • `z ∉ T, cR z = j ≥ 1` ↦ `b + (j - 1) ∈ {b, ..., a + b - 3}`!
  let eT : T ≃ Fin b := Finset.equivFinOfCardEq hTcard
  let d : Fin n → Fin (a + b - 2) := fun z =>
    if hzT : z ∈ T then
      ⟨(eT ⟨z, hzT⟩).val, by have := (eT ⟨z, hzT⟩).isLt; omega⟩
    else if h0 : (cR ⟨z, hzT⟩).val = 0 then
      ⟨(eT (Classical.choose (hmiss z hzT))).val, by have := (eT (Classical.choose (hmiss z hzT))).isLt; omega⟩
    else
      ⟨b + ((cR ⟨z, hzT⟩).val - 1), by have := (cR ⟨z, hzT⟩).isLt; have : 1 ≤ (cR ⟨z, hzT⟩).val := Nat.pos_of_ne_zero h0; omega⟩
  have hd_T : ∀ (z : Fin n) (hzT : z ∈ T),
      d z = ⟨(eT ⟨z, hzT⟩).val, by have := (eT ⟨z, hzT⟩).isLt; omega⟩ := by
    intro z hzT; dsimp only [d]; rw [dif_pos hzT]
  have hd_R0 : ∀ (z : Fin n) (hzT : z ∉ T), (cR ⟨z, hzT⟩).val = 0 →
      d z = ⟨(eT (Classical.choose (hmiss z hzT))).val, by have := (eT (Classical.choose (hmiss z hzT))).isLt; omega⟩ := by
    intro z hzT h0; dsimp only [d]; rw [dif_neg hzT, dif_pos h0]
  have hd_Rpos : ∀ (z : Fin n) (hzT : z ∉ T) (hpos : (cR ⟨z, hzT⟩).val ≠ 0),
      d z = ⟨b + ((cR ⟨z, hzT⟩).val - 1), by have := (cR ⟨z, hzT⟩).isLt; have : 1 ≤ (cR ⟨z, hzT⟩).val := Nat.pos_of_ne_zero hpos; omega⟩ := by
    intro z hzT hpos; dsimp only [d]; rw [dif_neg hzT, dif_neg hpos]
  apply hnot
  refine ⟨Coloring.mk d ?_⟩
  intro p q hpq
  by_cases hpT : p ∈ T
  · by_cases hqT : q ∈ T
    · rw [hd_T p hpT, hd_T q hqT]
      intro he; have hv := congrArg Fin.val he; dsimp at hv
      exact hpq.ne (congrArg Subtype.val (eT.injective (Fin.ext hv)))
    · by_cases hq0 : (cR ⟨q, hqT⟩).val = 0
      · rw [hd_T p hpT, hd_R0 q hqT hq0]
        intro he; have hv := congrArg Fin.val he; dsimp at hv
        have heq := eT.injective (Fin.ext hv)
        have hspec := Classical.choose_spec (hmiss q hqT)
        rw [← heq] at hspec
        exact hspec hpq.symm
      · rw [hd_T p hpT, hd_Rpos q hqT hq0]
        intro he; have hv := congrArg Fin.val he; dsimp at hv; have := (eT ⟨p, hpT⟩).isLt; omega
  · by_cases hqT : q ∈ T
    · by_cases hp0 : (cR ⟨p, hpT⟩).val = 0
      · rw [hd_R0 p hpT hp0, hd_T q hqT]
        intro he; have hv := congrArg Fin.val he; dsimp at hv
        have heq := eT.injective (Fin.ext hv)
        have hspec := Classical.choose_spec (hmiss p hpT)
        rw [heq] at hspec
        exact hspec hpq
      · rw [hd_Rpos p hpT hp0, hd_T q hqT]
        intro he; have hv := congrArg Fin.val he; dsimp at hv; have := (eT ⟨q, hqT⟩).isLt; omega
    · have hcneq : cR ⟨p, hpT⟩ ≠ cR ⟨q, hqT⟩ :=
        cR.valid (show (G.induce (T : Set (Fin n))ᶜ).Adj ⟨p, hpT⟩ ⟨q, hqT⟩ from hpq)
      by_cases hp0 : (cR ⟨p, hpT⟩).val = 0
      · have hq0 : (cR ⟨q, hqT⟩).val ≠ 0 := fun h => hcneq (Fin.ext (hp0.trans h.symm))
        rw [hd_R0 p hpT hp0, hd_Rpos q hqT hq0]
        intro he; have hv := congrArg Fin.val he; dsimp at hv
        have := (eT (Classical.choose (hmiss p hpT))).isLt; omega
      · by_cases hq0 : (cR ⟨q, hqT⟩).val = 0
        · rw [hd_Rpos p hpT hp0, hd_R0 q hqT hq0]
          intro he; have hv := congrArg Fin.val he; dsimp at hv
          have := (eT (Classical.choose (hmiss q hqT))).isLt; omega
        · rw [hd_Rpos p hpT hp0, hd_Rpos q hqT hq0]
          intro he; have hv := congrArg Fin.val he; dsimp at hv
          exact hcneq (Fin.ext (by omega))

/-- **Theorem 2 (`tihany_general_ab_of_omega_eq_a`)**:
By symmetry, for ALL `a ≥ 2, b ≥ 2` and ALL `n ∈ ℕ`, every `(a + b - 1)`-chromatic,
`K_{a+1}`-free graph `G` containing a `K_a` clique (`ω(G) = a`) admits an `(a, b)`-Tihany split! -/
theorem tihany_general_ab_of_omega_eq_a {n a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (a + b - 2))
    (hcf : G.CliqueFree (a + 1))
    (T : Finset (Fin n)) (hTcl : G.IsClique (T : Set (Fin n))) (hTcard : T.card = a) :
    ∃ A B : Set (Fin n), Disjoint A B ∧
      ¬ (G.induce A).Colorable (a - 1) ∧ ¬ (G.induce B).Colorable (b - 1) := by
  have hnot' : ¬ G.Colorable (b + a - 2) := by rwa [Nat.add_comm]
  obtain ⟨B, A, hBA, hBnot, hAnot⟩ :=
    tihany_general_ab_of_omega_eq_b hb ha G hnot' hcf T hTcl hTcard
  exact ⟨A, B, hBA.symm, hAnot, hBnot⟩

end Erdos628TihanyGeneralABOmegaAB


-- Erdős–Lovász Tihany Conjecture (Erdős Problem #628, OMA R1.H2) — COMPLETE `K_3`-Free Proof for ALL (3, b):
--
-- Proves unconditionally for ALL `b ≥ 3` and ALL `n ∈ ℕ`:
--   (tihany_3_b_of_triangle_free): Every `(b + 2)`-chromatic, `K_3`-free graph (`¬ G.Colorable (b + 1)`,
--   `G.CliqueFree 3`) admits a `(3, b)`-Tihany split:
--   two disjoint vertex sets `A, B ⊆ V(G)` with `¬ (G.induce A).Colorable 2` and
--   `¬ (G.induce B).Colorable (b - 1)`!
--
-- Combined with `Erdos628_tihany_3_b_clique.lean` (`ω = b + 1`) and
-- `Erdos628_tihany_general_ab_omega_a_b.lean` (`ω = 3` and `ω = b`):
--   • COMPLETELY CLOSES `(3, 3)` (Brown–Jung 1969) for ALL `n ∈ ℕ`!
--   • COMPLETELY CLOSES `(3, 4)` (Mozhan / Stiebitz 1987) for ALL `n ∈ ℕ`!
--   • CLOSES `ω(G) ∈ {2, 3, b, b + 1}` simultaneously for EVERY `(3, b)` (`b ≥ 3`, ALL `n ∈ ℕ`)!

namespace Erdos628Tihany3BTriangleFree

open Finset SimpleGraph
open scoped Classical

/-- Parity reachability: `ParityReach G x y p` means there is a walk from `x` to `y` of parity `p`. -/
private inductive ParityReach {n : ℕ} (G : SimpleGraph (Fin n)) : Fin n → Fin n → Bool → Prop
  | refl (x : Fin n) : ParityReach G x x false
  | step {x y z : Fin n} {p : Bool} : ParityReach G x y p → G.Adj y z → ParityReach G x z (!p)

private lemma ParityReach.trans {n : ℕ} {G : SimpleGraph (Fin n)} {x y z : Fin n} {p q : Bool}
    (h1 : ParityReach G x y p) (h2 : ParityReach G y z q) :
    ParityReach G x z (xor p q) := by
  induction h2 with
  | refl => simpa using h1
  | @step u v q' _ huv ih =>
    have hstep := ParityReach.step ih huv
    cases p <;> cases q' <;> simpa using hstep

private lemma ParityReach.symm {n : ℕ} {G : SimpleGraph (Fin n)} {x y : Fin n} {p : Bool}
    (h : ParityReach G x y p) : ParityReach G y x p := by
  induction h with
  | refl => exact ParityReach.refl _
  | @step u v q _ huv ih =>
    have h1 : ParityReach G v u true := ParityReach.step (ParityReach.refl v) huv.symm
    have h2 := ParityReach.trans h1 ih
    cases q <;> simpa using h2

/-- A closed walk of length `L` in `G`. -/
private def IsClosedWalk {n : ℕ} (G : SimpleGraph (Fin n)) (L : ℕ) (w : ℕ → Fin n) : Prop :=
  w L = w 0 ∧ ∀ i : ℕ, i < L → G.Adj (w i) (w (i + 1))

private lemma exists_walk_of_parityReach {n : ℕ} {G : SimpleGraph (Fin n)} {x y : Fin n} {p : Bool}
    (h : ParityReach G x y p) :
    ∃ L : ℕ, ∃ w : ℕ → Fin n,
      (L % 2 = 1 ↔ p = true) ∧ w 0 = x ∧ w L = y ∧ ∀ i < L, G.Adj (w i) (w (i + 1)) := by
  induction h with
  | refl =>
    exact ⟨0, fun _ => x, by simp, rfl, rfl, fun i hi => by omega⟩
  | @step u v q _ huv ih =>
    obtain ⟨L, w, hpar, hw0, hwL, hadj⟩ := ih
    refine ⟨L + 1, fun i => if i ≤ L then w i else v, ?_, by simp [hw0], by simp, ?_⟩
    · cases q <;> simp at hpar ⊢ <;> omega
    · intro i hi
      dsimp only
      by_cases hlt : i < L
      · rw [if_pos (by omega), if_pos (by omega)]
        exact hadj i hlt
      · have hiL : i = L := by omega
        subst hiL
        rw [if_pos (le_refl _), if_neg (by omega), hwL]
        exact huv

/-- Every non-`2`-colorable graph has a closed odd walk! -/
private lemma exists_closed_odd_walk {n : ℕ} (G : SimpleGraph (Fin n)) (hnot2 : ¬ G.Colorable 2) :
    ∃ r : ℕ, ∃ w : ℕ → Fin n, IsClosedWalk G (2 * r + 1) w := by
  by_contra hno
  have hno_odd : ∀ x : Fin n, ¬ ParityReach G x x true := by
    intro x hx
    obtain ⟨L, w, hpar, hw0, hwL, hadj⟩ := exists_walk_of_parityReach hx
    have hLodd : L % 2 = 1 := hpar.mpr rfl
    refine hno ⟨L / 2, w, ?_, ?_⟩
    · have hEq : 2 * (L / 2) + 1 = L := by omega
      rw [hEq, hwL, hw0]
    · intro i hi
      exact hadj i (by omega)
  let Comp : Fin n → Set (Fin n) := fun x => {y | ∃ p, ParityReach G x y p}
  have hComp_ne : ∀ x : Fin n, (Comp x).Nonempty := fun x => ⟨x, false, ParityReach.refl x⟩
  have hComp_eq : ∀ {x y : Fin n}, G.Adj x y → Comp x = Comp y := by
    intro x y hxy
    ext z
    constructor
    · rintro ⟨p, hp⟩
      exact ⟨xor true p, ParityReach.trans (ParityReach.step (ParityReach.refl y) hxy.symm) hp⟩
    · rintro ⟨p, hp⟩
      exact ⟨xor true p, ParityReach.trans (ParityReach.step (ParityReach.refl x) hxy) hp⟩
  have hne_fin : Nonempty (Fin n) := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact hnot2 ⟨Coloring.mk (fun x => (IsEmpty.false x).elim) (fun {p} _ => (IsEmpty.false p).elim)⟩
  let setRoot : Set (Fin n) → Fin n := fun S =>
    if h : S.Nonempty then Classical.choose h else Classical.arbitrary (Fin n)
  have hsetRoot_mem : ∀ x : Fin n, setRoot (Comp x) ∈ Comp x := by
    intro x
    dsimp only [setRoot]
    rw [dif_pos (hComp_ne x)]
    exact Classical.choose_spec (hComp_ne x)
  let col : Fin n → Fin 2 := fun x =>
    if ParityReach G (setRoot (Comp x)) x false then 0 else 1
  apply hnot2
  refine ⟨Coloring.mk col ?_⟩
  intro u v huv
  have hCeq : Comp u = Comp v := hComp_eq huv
  let r := setRoot (Comp u)
  have hrv : setRoot (Comp v) = r := by rw [← hCeq]
  have hru : r ∈ Comp u := hsetRoot_mem u
  dsimp only [col]; rw [hrv]
  by_cases hu0 : ParityReach G r u false
  · rw [if_pos hu0]
    have hv0 : ¬ ParityReach G r v false := by
      intro hv0
      have h1 : ParityReach G r v true := ParityReach.step hu0 huv
      have h2 := ParityReach.trans h1 hv0.symm
      exact hno_odd r (by simpa using h2)
    rw [if_neg hv0]; decide
  · rw [if_neg hu0]
    obtain ⟨pu, hpu⟩ := hru
    have hpu' : ParityReach G r u pu := hpu.symm
    have hpu_true : ParityReach G r u true := by
      cases pu
      · exact absurd hpu' hu0
      · exact hpu'
    have hv0 : ParityReach G r v false := by
      simpa using ParityReach.step hpu_true huv
    rw [if_pos hv0]; decide

/-- An induced closed odd walk is not `2`-colorable. -/
private lemma closed_odd_walk_not_2col {n r : ℕ} (G : SimpleGraph (Fin n)) (w : ℕ → Fin n)
    (hw : IsClosedWalk G (2 * r + 1) w) :
    ¬ (G.induce (Set.range (fun i : Fin (2 * r + 1) => w i.val))).Colorable 2 := by
  rintro ⟨c⟩
  have hmem : ∀ i : ℕ, i ≤ 2 * r + 1 → w i ∈ Set.range (fun j : Fin (2 * r + 1) => w j.val) := by
    intro i hi
    by_cases hlt : i < 2 * r + 1
    · exact ⟨⟨i, hlt⟩, rfl⟩
    · have hi' : i = 2 * r + 1 := by omega
      rw [hi', hw.1]
      exact ⟨⟨0, by omega⟩, rfl⟩
  have hpar : ∀ k : ℕ, (hk : k ≤ 2 * r + 1) →
      (c ⟨w k, hmem k hk⟩ = c ⟨w 0, hmem 0 (by omega)⟩ ↔ k % 2 = 0) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ m ih =>
      intro hms
      have hm : m ≤ 2 * r + 1 := by omega
      have hadj : G.Adj (w m) (w (m + 1)) := hw.2 m (by omega)
      have hne : c ⟨w m, hmem m hm⟩ ≠ c ⟨w (m + 1), hmem (m + 1) hms⟩ :=
        c.valid (show (G.induce _).Adj ⟨w m, hmem m hm⟩ ⟨w (m + 1), hmem (m + 1) hms⟩ from hadj)
      have hfin2 : ∀ a b d : Fin 2, b ≠ d → (d = a ↔ b ≠ a) := by
        intro a b d hbd
        fin_cases a <;> fin_cases b <;> fin_cases d <;> simp_all
      rw [hfin2 (c ⟨w 0, hmem 0 (by omega)⟩) (c ⟨w m, hmem m hm⟩) (c ⟨w (m + 1), hmem (m + 1) hms⟩) hne]
      rw [ne_eq, ih hm]
      omega
  have hfinal := hpar (2 * r + 1) (le_refl _)
  have heq : (⟨w (2 * r + 1), hmem (2 * r + 1) (le_refl _)⟩ : ↥(Set.range (fun j : Fin (2 * r + 1) => w j.val))) =
      ⟨w 0, hmem 0 (by omega)⟩ := Subtype.ext hw.1
  rw [heq] at hfinal
  have h0 : (2 * r + 1) % 2 = 0 := hfinal.mp rfl
  omega

/-- Closing an odd-length arc `w[i .. j]` with a vertex `z` adjacent to `w i` and `w j`
produces a closed odd walk of length `(j - i) + 2`. -/
private lemma closed_odd_walk_via_z {n : ℕ} (G : SimpleGraph (Fin n)) (w : ℕ → Fin n)
    {L i j : ℕ} (hw : ∀ t < L, G.Adj (w t) (w (t + 1))) (hij : i < j) (hjL : j ≤ L)
    (hodd : (j - i) % 2 = 1) {z : Fin n} (hzi : G.Adj z (w i)) (hzj : G.Adj z (w j)) :
    ∃ r' : ℕ, 2 * r' + 1 = (j - i) + 2 ∧ ∃ w' : ℕ → Fin n, IsClosedWalk G (2 * r' + 1) w' := by
  let d := j - i
  refine ⟨(d + 1) / 2, by omega,
    fun t => if t = 0 then z else if t ≤ d + 1 then w (i + (t - 1)) else z, ?_, ?_⟩
  · dsimp only
    have hEq : 2 * ((d + 1) / 2) + 1 = d + 2 := by omega
    rw [hEq, if_neg (by omega), if_neg (by omega), if_pos rfl]
  · intro t ht
    dsimp only
    have hEq : 2 * ((d + 1) / 2) + 1 = d + 2 := by omega
    rw [hEq] at ht
    by_cases ht0 : t = 0
    · subst ht0
      rw [if_pos rfl, if_neg (by omega), if_pos (by omega)]
      simpa using hzi
    · by_cases ht_last : t = d + 1
      · subst ht_last
        rw [if_neg (by omega), if_pos (le_refl _), if_neg (by omega), if_neg (by omega)]
        have hi : i + (d + 1 - 1) = j := by omega
        rw [hi]
        exact hzj.symm
      · rw [if_neg ht0, if_pos (by omega), if_neg (by omega), if_pos (by omega)]
        have hstep : i + (t + 1 - 1) = (i + (t - 1)) + 1 := by omega
        rw [hstep]
        exact hw (i + (t - 1)) (by omega)

/-- **Main Theorem (`tihany_3_b_of_triangle_free`)**:
For ALL `b ≥ 3` and ALL `n ∈ ℕ`, every `(b + 2)`-chromatic `K_3`-free graph
(`¬ G.Colorable (b + 1)`, `G.CliqueFree 3`) admits a `(3, b)`-Tihany split:
disjoint `A, B ⊆ Fin n` with `¬ (G.induce A).Colorable 2` and `¬ (G.induce B).Colorable (b - 1)`! -/
theorem tihany_3_b_of_triangle_free {n b : ℕ} (hb : 3 ≤ b) (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (b + 1)) (hcf3 : G.CliqueFree 3) :
    ∃ A B : Set (Fin n), Disjoint A B ∧
      ¬ (G.induce A).Colorable 2 ∧ ¬ (G.induce B).Colorable (b - 1) := by
  have hnot2 : ¬ G.Colorable 2 := fun h => hnot (h.mono (by omega))
  have hex := exists_closed_odd_walk G hnot2
  let r := Nat.find hex
  have hr_spec : ∃ w : ℕ → Fin n, IsClosedWalk G (2 * r + 1) w := Nat.find_spec hex
  have hr_min : ∀ r' < r, ¬ ∃ w' : ℕ → Fin n, IsClosedWalk G (2 * r' + 1) w' :=
    fun r' hr' => Nat.find_min hex hr'
  obtain ⟨w, hw⟩ := hr_spec
  have hr_ge2 : 2 ≤ r := by
    by_contra hlt
    interval_cases r
    · have h0 := hw.2 0 (by omega)
      rw [hw.1] at h0
      exact h0.ne rfl
    · have h01 : G.Adj (w 0) (w 1) := hw.2 0 (by omega)
      have h12 : G.Adj (w 1) (w 2) := hw.2 1 (by omega)
      have h20 : G.Adj (w 2) (w 0) := by have := hw.2 2 (by omega); rwa [hw.1] at this
      apply hcf3 {w 0, w 1, w 2}
      refine ⟨?_, ?_⟩
      · intro x hx y hy hxy
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
        rcases hx with hx0 | hx1 | hx2 <;> rcases hy with hy0 | hy1 | hy2
        · exact absurd (hx0.trans hy0.symm) hxy
        · rw [hx0, hy1]; exact h01
        · rw [hx0, hy2]; exact h20.symm
        · rw [hx1, hy0]; exact h01.symm
        · exact absurd (hx1.trans hy1.symm) hxy
        · rw [hx1, hy2]; exact h12
        · rw [hx2, hy0]; exact h20
        · rw [hx2, hy1]; exact h12.symm
        · exact absurd (hx2.trans hy2.symm) hxy
      · rw [Finset.card_insert_of_notMem (by simp [h01.ne, h20.ne.symm]), Finset.card_pair h12.ne]
  have hw_no_chord : ∀ i j : Fin (2 * r + 1), i.val < j.val → G.Adj (w i.val) (w j.val) →
      j.val - i.val = 1 ∨ (i.val = 0 ∧ j.val = 2 * r) := by
    intro i j hlt hadj
    by_contra hnot_edge
    push Not at hnot_edge
    let d := j.val - i.val
    have hd_ge2 : 2 ≤ d := by omega
    have hd_le : d ≤ 2 * r - 1 := by omega
    by_cases hdeven : d % 2 = 0
    · refine hr_min (d / 2) (by omega)
        ⟨fun t => if t ≤ d then w (i.val + t) else w i.val, ?_, ?_⟩
      · dsimp only
        have hEq : 2 * (d / 2) + 1 = d + 1 := by omega
        rw [hEq, if_neg (by omega), if_pos (Nat.zero_le _)]; simp
      · intro t ht
        dsimp only
        have hEq : 2 * (d / 2) + 1 = d + 1 := by omega
        rw [hEq] at ht
        by_cases htd : t < d
        · rw [if_pos (by omega), if_pos (by omega), show i.val + (t + 1) = (i.val + t) + 1 by omega]
          exact hw.2 (i.val + t) (by omega)
        · have hteq : t = d := by omega
          subst hteq
          rw [if_pos (le_refl _), if_neg (by omega), show i.val + d = j.val by omega]
          exact hadj.symm
    · let L' := (2 * r + 1 - d) + 1
      have hL'odd : L' % 2 = 1 := by omega
      have hL'lt : L' < 2 * r + 1 := by omega
      refine hr_min (L' / 2) (by omega)
        ⟨fun t => if t ≤ i.val then w t else w (j.val + (t - (i.val + 1))), ?_, ?_⟩
      · dsimp only
        have hEq : 2 * (L' / 2) + 1 = L' := by omega
        rw [hEq, if_neg (by omega), if_pos (Nat.zero_le _)]
        have hidx : j.val + (L' - (i.val + 1)) = 2 * r + 1 := by omega
        rw [hidx, hw.1]
      · intro t ht
        dsimp only
        have hEq : 2 * (L' / 2) + 1 = L' := by omega
        rw [hEq] at ht
        by_cases htlt : t < i.val
        · rw [if_pos (by omega), if_pos (by omega)]
          exact hw.2 t (by omega)
        · by_cases hteq : t = i.val
          · subst hteq
            rw [if_pos (le_refl _), if_neg (by omega)]
            have hidx : j.val + (i.val + 1 - (i.val + 1)) = j.val := by omega
            rw [hidx]; exact hadj
          · rw [if_neg (by omega), if_neg (by omega)]
            have hstep : j.val + (t + 1 - (i.val + 1)) = (j.val + (t - (i.val + 1))) + 1 := by omega
            rw [hstep]
            exact hw.2 (j.val + (t - (i.val + 1))) (by omega)
  let C : Set (Fin n) := Set.range (fun i : Fin (2 * r + 1) => w i.val)
  have hC_not2 : ¬ (G.induce C).Colorable 2 := closed_odd_walk_not_2col G w hw
  by_contra hno
  push Not at hno
  -- Since `C` is not `2`-colorable and `G` has no `(3, b)`-split, `G - C` is `(b - 1)`-colorable!
  have hR_col : (G.induce Cᶜ).Colorable (b - 1) := by
    by_contra hR_not
    exact hR_not (hno C Cᶜ disjoint_compl_right hC_not2)
  obtain ⟨cR⟩ := hR_col
  -- Color `C` with `{0, 1, 2}`: `w (2r) ↦ 2`, `w (2j) ↦ 0` (`j < r`), `w (2j+1) ↦ 1` (`j < r`).
  let colC : Fin (2 * r + 1) → Fin 3 := fun i =>
    if i.val = 2 * r then 2
    else if i.val % 2 = 0 then 0
    else 1
  -- Every `z ∉ C` misses at least one color in `{0, 1, 2}` on `C`!
  have hmiss : ∀ z : Fin n, z ∉ C → ∃ c0 : Fin 3, ∀ i : Fin (2 * r + 1), colC i = c0 → ¬ G.Adj z (w i.val) := by
    intro z _
    by_contra hall
    push Not at hall
    obtain ⟨i2, hi2col, hzi2⟩ := hall 2
    obtain ⟨i0, hi0col, hzi0⟩ := hall 0
    obtain ⟨i1, hi1col, hzi1⟩ := hall 1
    have hi2_eq : i2.val = 2 * r := by
      dsimp only [colC] at hi2col
      split_ifs at hi2col with h1 h2
      · exact h1
      · exact absurd hi2col (by decide)
      · exact absurd hi2col (by decide)
    have hi0_lt : i0.val < 2 * r := by
      dsimp only [colC] at hi0col
      split_ifs at hi0col with h1 h2
      · exact absurd hi0col (by decide)
      · omega
      · exact absurd hi0col (by decide)
    have hi0_even : i0.val % 2 = 0 := by
      dsimp only [colC] at hi0col
      split_ifs at hi0col with h1 h2
      · exact absurd hi0col (by decide)
      · exact h2
      · exact absurd hi0col (by decide)
    have hi1_lt : i1.val < 2 * r := by
      dsimp only [colC] at hi1col
      split_ifs at hi1col with h1 h2
      · exact absurd hi1col (by decide)
      · exact absurd hi1col (by decide)
      · omega
    have hi1_odd : i1.val % 2 = 1 := by
      dsimp only [colC] at hi1col
      split_ifs at hi1col with h1 h2
      · exact absurd hi1col (by decide)
      · exact absurd hi1col (by decide)
      · omega
    have hzw2r : G.Adj z (w (2 * r)) := hi2_eq ▸ hzi2
    by_cases h01 : i0.val < i1.val
    · by_cases hB : i1.val - i0.val ≤ 2 * r - 3
      · obtain ⟨r', hr'eq, w', hw'⟩ :=
          closed_odd_walk_via_z G w hw.2 h01 (by omega) (by omega) hzi0 hzi1
        exact hr_min r' (by omega) ⟨w', hw'⟩
      · by_cases hC : 2 * r - i1.val ≤ 2 * r - 3
        · obtain ⟨r', hr'eq, w', hw'⟩ :=
            closed_odd_walk_via_z G w hw.2 hi1_lt (by omega) (by omega) hzi1 hzw2r
          exact hr_min r' (by omega) ⟨w', hw'⟩
        · have hA_le : i0.val + 1 ≤ 2 * r - 3 := by omega
          let wS : ℕ → Fin n := fun t => if t = 0 then w (2 * r) else w (t - 1)
          have hwS : ∀ t < i0.val + 1, G.Adj (wS t) (wS (t + 1)) := by
            intro t ht
            by_cases ht0 : t = 0
            · subst ht0
              dsimp only [wS]; rw [if_pos rfl, if_neg (by omega)]
              have := hw.2 (2 * r) (by omega)
              rwa [hw.1] at this
            · dsimp only [wS]; rw [if_neg ht0, if_neg (by omega)]
              have hst : t + 1 - 1 = (t - 1) + 1 := by omega
              rw [hst]
              exact hw.2 (t - 1) (by omega)
          have hzwS0 : G.Adj z (wS 0) := by dsimp only [wS]; rw [if_pos rfl]; exact hzw2r
          have hzwSi0 : G.Adj z (wS (i0.val + 1)) := by dsimp only [wS]; rw [if_neg (by omega)]; exact hzi0
          obtain ⟨r', hr'eq, w', hw'⟩ :=
            closed_odd_walk_via_z G wS hwS (by omega : 0 < i0.val + 1) (le_refl _) (by omega) hzwS0 hzwSi0
          exact hr_min r' (by omega) ⟨w', hw'⟩
    · have h10 : i1.val < i0.val := by omega
      have hlen : i0.val - i1.val ≤ 2 * r - 3 := by omega
      obtain ⟨r', hr'eq, w', hw'⟩ :=
        closed_odd_walk_via_z G w hw.2 h10 (by omega) (by omega) hzi1 hzi0
      exact hr_min r' (by omega) ⟨w', hw'⟩
  -- Assemble the proper `(b + 1)`-coloring of `G`:
  --   • `x ∈ C`               ↦ `colC (idx x) ∈ {0, 1, 2}`
  --   • `x ∉ C, cR x = 0`     ↦ `miss x ∈ {0, 1, 2}`
  --   • `x ∉ C, cR x = j ≥ 1` ↦ `3 + (j - 1) ∈ {3, ..., b}`!
  let d : Fin n → Fin (b + 1) := fun x =>
    if hx : x ∈ C then ⟨(colC (Classical.choose hx)).val, by have := (colC (Classical.choose hx)).isLt; omega⟩
    else if h0 : (cR ⟨x, hx⟩).val = 0 then
      ⟨(Classical.choose (hmiss x hx)).val, by have := (Classical.choose (hmiss x hx)).isLt; omega⟩
    else
      ⟨3 + ((cR ⟨x, hx⟩).val - 1), by have := (cR ⟨x, hx⟩).isLt; have : 1 ≤ (cR ⟨x, hx⟩).val := Nat.pos_of_ne_zero h0; omega⟩
  have hd_C : ∀ (x : Fin n) (hx : x ∈ C),
      d x = ⟨(colC (Classical.choose hx)).val, by have := (colC (Classical.choose hx)).isLt; omega⟩ := by
    intro x hx; dsimp only [d]; rw [dif_pos hx]
  have hd_R0 : ∀ (x : Fin n) (hx : x ∉ C), (cR ⟨x, hx⟩).val = 0 →
      d x = ⟨(Classical.choose (hmiss x hx)).val, by have := (Classical.choose (hmiss x hx)).isLt; omega⟩ := by
    intro x hx h0; dsimp only [d]; rw [dif_neg hx, dif_pos h0]
  have hd_Rpos : ∀ (x : Fin n) (hx : x ∉ C) (hpos : (cR ⟨x, hx⟩).val ≠ 0),
      d x = ⟨3 + ((cR ⟨x, hx⟩).val - 1), by have := (cR ⟨x, hx⟩).isLt; have : 1 ≤ (cR ⟨x, hx⟩).val := Nat.pos_of_ne_zero hpos; omega⟩ := by
    intro x hx hpos; dsimp only [d]; rw [dif_neg hx, dif_neg hpos]
  apply hnot
  refine ⟨Coloring.mk d ?_⟩
  intro p q hpq
  by_cases hpC : p ∈ C
  · by_cases hqC : q ∈ C
    · rw [hd_C p hpC, hd_C q hqC]
      intro he; have hv := congrArg Fin.val he; dsimp at hv
      have hcoleq : colC (Classical.choose hpC) = colC (Classical.choose hqC) := Fin.ext hv
      let ip := Classical.choose hpC
      let iq := Classical.choose hqC
      have hwp : w ip.val = p := Classical.choose_spec hpC
      have hwq : w iq.val = q := Classical.choose_spec hqC
      have hadj_w : G.Adj (w ip.val) (w iq.val) := by rw [hwp, hwq]; exact hpq
      have hne_i : ip ≠ iq := fun h => hpq.ne (by rw [← hwp, ← hwq, h])
      have hcheck : ∀ a b : Fin (2 * r + 1), a.val < b.val → G.Adj (w a.val) (w b.val) → colC a ≠ colC b := by
        intro a b hab hadj_ab
        rcases hw_no_chord a b hab hadj_ab with h1 | ⟨ha0, hb2r⟩
        · dsimp only [colC]
          by_cases hb2r : b.val = 2 * r
          · rw [if_neg (by omega : a.val ≠ 2 * r), if_pos hb2r]
            split_ifs <;> decide
          · rw [if_neg (by omega : a.val ≠ 2 * r), if_neg hb2r]
            by_cases hae : a.val % 2 = 0
            · rw [if_pos hae, if_neg (by omega)]; decide
            · rw [if_neg hae, if_pos (by omega)]; decide
        · dsimp only [colC]; rw [if_neg (by omega : a.val ≠ 2 * r), if_pos (by omega : a.val % 2 = 0), if_pos hb2r]
          decide
      rcases lt_or_gt_of_ne (fun h => hne_i (Fin.ext h)) with hlt | hgt
      · exact hcheck ip iq hlt hadj_w hcoleq
      · exact hcheck iq ip hgt hadj_w.symm hcoleq.symm
    · by_cases hq0 : (cR ⟨q, hqC⟩).val = 0
      · rw [hd_C p hpC, hd_R0 q hqC hq0]
        intro he; have hv := congrArg Fin.val he; dsimp at hv
        have hcoleq : colC (Classical.choose hpC) = Classical.choose (hmiss q hqC) := Fin.ext hv
        have hspec := Classical.choose_spec (hmiss q hqC) (Classical.choose hpC) hcoleq
        have hwp : w (Classical.choose hpC).val = p := Classical.choose_spec hpC
        rw [hwp] at hspec
        exact hspec hpq.symm
      · rw [hd_C p hpC, hd_Rpos q hqC hq0]
        intro he; have hv := congrArg Fin.val he; dsimp at hv; have := (colC (Classical.choose hpC)).isLt; omega
  · by_cases hqC : q ∈ C
    · by_cases hp0 : (cR ⟨p, hpC⟩).val = 0
      · rw [hd_R0 p hpC hp0, hd_C q hqC]
        intro he; have hv := congrArg Fin.val he; dsimp at hv
        have hcoleq : colC (Classical.choose hqC) = Classical.choose (hmiss p hpC) := (Fin.ext hv).symm
        have hspec := Classical.choose_spec (hmiss p hpC) (Classical.choose hqC) hcoleq
        have hwq : w (Classical.choose hqC).val = q := Classical.choose_spec hqC
        rw [hwq] at hspec
        exact hspec hpq
      · rw [hd_Rpos p hpC hp0, hd_C q hqC]
        intro he; have hv := congrArg Fin.val he; dsimp at hv; have := (colC (Classical.choose hqC)).isLt; omega
    · have hcneq : cR ⟨p, hpC⟩ ≠ cR ⟨q, hqC⟩ :=
        cR.valid (show (G.induce Cᶜ).Adj ⟨p, hpC⟩ ⟨q, hqC⟩ from hpq)
      by_cases hp0 : (cR ⟨p, hpC⟩).val = 0
      · have hq0 : (cR ⟨q, hqC⟩).val ≠ 0 := fun h => hcneq (Fin.ext (hp0.trans h.symm))
        rw [hd_R0 p hpC hp0, hd_Rpos q hqC hq0]
        intro he; have hv := congrArg Fin.val he; dsimp at hv
        have := (Classical.choose (hmiss p hpC)).isLt; omega
      · by_cases hq0 : (cR ⟨q, hqC⟩).val = 0
        · rw [hd_Rpos p hpC hp0, hd_R0 q hqC hq0]
          intro he; have hv := congrArg Fin.val he; dsimp at hv
          have := (Classical.choose (hmiss q hqC)).isLt; omega
        · rw [hd_Rpos p hpC hp0, hd_Rpos q hqC hq0]
          intro he; have hv := congrArg Fin.val he; dsimp at hv
          exact hcneq (Fin.ext (by omega))

end Erdos628Tihany3BTriangleFree

namespace Erdos628Tihany33And34Complete

open SimpleGraph
open scoped Classical

/-- **COMPLETE UNCONDITIONAL THEOREM 1 (erdos_lovasz_tihany_3_3 — Brown–Jung 1969)**:
For ALL 
 ∈ ℕ, every 5-chromatic K_5-free graph (¬ G.Colorable 4, G.CliqueFree 5)
contains TWO VERTEX-DISJOINT 3-chromatic subgraphs! -/
theorem erdos_lovasz_tihany_3_3 {n : ℕ} (G : SimpleGraph (Fin n))
    (hnot4 : ¬ G.Colorable 4) (hcf5 : G.CliqueFree 5) :
    ∃ A B : Set (Fin n), Disjoint A B ∧
      ¬ (G.induce A).Colorable 2 ∧ ¬ (G.induce B).Colorable 2 := by
  by_cases hcf4 : G.CliqueFree 4
  · by_cases hcf3 : G.CliqueFree 3
    · exact Erdos628Tihany3BTriangleFree.tihany_3_b_of_triangle_free (b := 3) (by omega) G hnot4 hcf3
    · unfold SimpleGraph.CliqueFree at hcf3
      push Not at hcf3
      obtain ⟨T, hTcl, hTcard⟩ := hcf3
      exact Erdos628TihanyGeneralABOmegaAB.tihany_general_ab_of_omega_eq_b (a := 3) (b := 3) (by omega) (by omega) G hnot4 hcf4 T hTcl hTcard
  · unfold SimpleGraph.CliqueFree at hcf4
    push Not at hcf4
    obtain ⟨Q, hQcl, hQcard⟩ := hcf4
    exact Erdos628Tihany3BClique.tihany_3_b_of_has_clique (b := 3) (by omega) G hnot4 hcf5 Q hQcl hQcard

/-- **COMPLETE UNCONDITIONAL THEOREM 2 (erdos_lovasz_tihany_3_4 — Mozhan / Stiebitz 1987)**:
For ALL 
 ∈ ℕ, every 6-chromatic K_6-free graph (¬ G.Colorable 5, G.CliqueFree 6)
contains vertex-disjoint 3-chromatic and 4-chromatic subgraphs! -/
theorem erdos_lovasz_tihany_3_4 {n : ℕ} (G : SimpleGraph (Fin n))
    (hnot5 : ¬ G.Colorable 5) (hcf6 : G.CliqueFree 6) :
    ∃ A B : Set (Fin n), Disjoint A B ∧
      ¬ (G.induce A).Colorable 2 ∧ ¬ (G.induce B).Colorable 3 := by
  by_cases hcf5 : G.CliqueFree 5
  · by_cases hcf4 : G.CliqueFree 4
    · by_cases hcf3 : G.CliqueFree 3
      · exact Erdos628Tihany3BTriangleFree.tihany_3_b_of_triangle_free (b := 4) (by omega) G hnot5 hcf3
      · unfold SimpleGraph.CliqueFree at hcf3
        push Not at hcf3
        obtain ⟨T, hTcl, hTcard⟩ := hcf3
        exact Erdos628TihanyGeneralABOmegaAB.tihany_general_ab_of_omega_eq_a (a := 3) (b := 4) (by omega) (by omega) G hnot5 hcf4 T hTcl hTcard
    · unfold SimpleGraph.CliqueFree at hcf4
      push Not at hcf4
      obtain ⟨T, hTcl, hTcard⟩ := hcf4
      exact Erdos628TihanyGeneralABOmegaAB.tihany_general_ab_of_omega_eq_b (a := 3) (b := 4) (by omega) (by omega) G hnot5 hcf5 T hTcl hTcard
  · unfold SimpleGraph.CliqueFree at hcf5
    push Not at hcf5
    obtain ⟨Q, hQcl, hQcard⟩ := hcf5
    exact Erdos628Tihany3BClique.tihany_3_b_of_has_clique (b := 4) (by omega) G hnot5 hcf6 Q hQcl hQcard

end Erdos628Tihany33And34Complete


/-!
# Erdős Problem #628 — Erdős–Lovász Tihany `(3, 5)` at `ω = 4`: COMPLETE for ALL graphs

**Main theorem (`tihany_3_5_omega4`, Stiebitz 1988, ALL `n`)**: every graph `G` on `Fin n` with
`¬ G.Colorable 6` that contains a `K_4` but no `K_5` has vertex-disjoint induced subgraphs of
chromatic number `≥ 3` and `≥ 5`.

This is a self-contained formalization of Stiebitz's argument, following Z.-X. Song's survey §3.
* `complete_witness` (Theorem 2.2(i)): for a triangle `K` and a `4`-colouring of `G - K`, every
  colour class contains a vertex complete to `K`.
* Stiebitz sequences (`Good`): every prefix is uniquely `4`-colourable, and every vertex from the
  third on closes a triangle with two earlier vertices. Take one of maximal length, and among
  those one whose outside has the shortest odd closed walk.
* The last vertex `x_r` lies in a triangle `K = {x_ℓ, x_j, x_r}` with `(j, ℓ)` lexicographically
  maximal. So every vertex of `X` complete to `K` precedes `x_ℓ`, and these vertices are
  monochromatic in any `4`-colouring of `G - K`. This gives three vertices `u₁, u₂, u₃ ∉ X`
  complete to `K`. By maximality and `uniq_extend`, each `G - X - uᵢ` is bipartite.
* `descent`: a shortest odd closed walk outside `X` meets every `uᵢ`. Rerouting it through
  `x_r` gives a strictly shorter one outside `X - x_r + u_c`, which is again a maximal Stiebitz
  sequence. This contradicts the minimal choice.

Pure math, standard Lean 4 axioms only.
-/

open SimpleGraph Finset
open scoped Classical

namespace Erdos628Tihany35Omega4

variable {n : ℕ}

/-! ## Part 1 — colourings on vertex sets -/

/-- `c` is a proper colouring of `G[S]`. -/
def PropOn (G : SimpleGraph (Fin n)) {k : ℕ} (S : Finset (Fin n)) (c : Fin n → Fin k) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, G.Adj a b → c a ≠ c b

/-- `G[S]` is `k`-colourable. -/
def ColOn (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (k : ℕ) : Prop :=
  ∃ c : Fin n → Fin k, PropOn G S c

/-- `G[S]` is uniquely `4`-colourable (all proper `4`-colourings induce the same partition). -/
def UniqOn (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : Prop :=
  ColOn G S 4 ∧ ∀ c1 c2 : Fin n → Fin 4, PropOn G S c1 → PropOn G S c2 →
    ∀ a ∈ S, ∀ b ∈ S, (c1 a = c1 b ↔ c2 a = c2 b)

/-- The prefix `{f 0, …, f (i - 1)}`. -/
def Pre (f : ℕ → Fin n) (i : ℕ) : Finset (Fin n) := (Finset.range i).image f

/-- Stiebitz's sequences: injective, every prefix uniquely `4`-colourable, and every vertex
from the third on lies in a triangle with two earlier vertices. -/
def Good (G : SimpleGraph (Fin n)) (r : ℕ) (f : ℕ → Fin n) : Prop :=
  (∀ i < r, ∀ j < r, f i = f j → i = j) ∧
  (∀ i ≤ r, UniqOn G (Pre f i)) ∧
  (∀ i < r, 2 ≤ i → ∃ j1 < i, ∃ j2 < i,
    G.Adj (f i) (f j1) ∧ G.Adj (f i) (f j2) ∧ G.Adj (f j1) (f j2))

/-- `G[S]` has an odd closed walk of length `L`. -/
def OddIn (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (L : ℕ) : Prop :=
  ∃ v : Fin n, ∃ w : G.Walk v v, w.length = L ∧ Odd L ∧ ∀ x ∈ w.support, x ∈ S

lemma PropOn.mono {G : SimpleGraph (Fin n)} {k : ℕ} {S T : Finset (Fin n)} {c : Fin n → Fin k}
    (h : PropOn G T c) (hST : S ⊆ T) : PropOn G S c :=
  fun a ha b hb hab => h a (hST ha) b (hST hb) hab

lemma fin4_cover (x y z w a : Fin 4) (hxy : x ≠ y) (hxz : x ≠ z) (hxw : x ≠ w) (hyz : y ≠ z)
    (hyw : y ≠ w) (hzw : z ≠ w) : a = x ∨ a = y ∨ a = z ∨ a = w := by
  have := x.isLt; have := y.isLt; have := z.isLt; have := w.isLt; have := a.isLt
  simp only [Fin.ext_iff, ne_eq] at *
  omega

lemma fin4_eq (x y z p q : Fin 4) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hpx : p ≠ x) (hpy : p ≠ y) (hpz : p ≠ z) (hqx : q ≠ x) (hqy : q ≠ y) (hqz : q ≠ z) :
    p = q := by
  have := x.isLt; have := y.isLt; have := z.isLt; have := p.isLt; have := q.isLt
  simp only [Fin.ext_iff, ne_eq] at *
  omega

lemma fin4_avoid (x y z : Fin 4) : ∃ col : Fin 4, col ≠ x ∧ col ≠ y ∧ col ≠ z := by
  revert x y z; decide

lemma fin4_shift (x : Fin 4) : x + 1 ≠ x ∧ x + 2 ≠ x ∧ x + 3 ≠ x ∧ x + 1 ≠ x + 2 ∧
    x + 1 ≠ x + 3 ∧ x + 2 ≠ x + 3 := by
  revert x; decide

lemma colOn_of_induce (G : SimpleGraph (Fin n)) {T : Set (Fin n)} {S : Finset (Fin n)}
    (hST : ∀ x ∈ S, x ∈ T) {k : ℕ} (hk : 0 < k) (h : (G.induce T).Colorable k) :
    ColOn G S k := by
  obtain ⟨C⟩ := h
  refine ⟨fun v => if hv : v ∈ T then C ⟨v, hv⟩ else ⟨0, hk⟩, ?_⟩
  intro a ha b hb hab
  have ha' := hST a ha
  have hb' := hST b hb
  simp only [dif_pos ha', dif_pos hb']
  exact C.valid hab

lemma col6_of_split (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (h4 : ColOn G S 4)
    (h2 : ColOn G Sᶜ 2) : G.Colorable 6 := by
  obtain ⟨c4, hc4⟩ := h4
  obtain ⟨c2, hc2⟩ := h2
  refine ⟨Coloring.mk (fun v => if v ∈ S then ⟨(c4 v).val, by have := (c4 v).isLt; omega⟩
    else ⟨4 + (c2 v).val, by have := (c2 v).isLt; omega⟩) ?_⟩
  intro a b hab heq
  have := (c4 a).isLt; have := (c4 b).isLt
  by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;>
    simp only [ha, hb, if_true, if_false, Fin.mk.injEq] at heq
  · exact hc4 a ha b hb hab (Fin.ext heq)
  · omega
  · omega
  · exact hc2 a (Finset.mem_compl.mpr ha) b (Finset.mem_compl.mpr hb) hab (Fin.ext (by omega))

lemma colorable6_of_nat (G : SimpleGraph (Fin n)) (g : Fin n → ℕ) (m : ℕ) (hm : m ≤ 6)
    (hlt : ∀ v, g v < 7) (hne : ∀ v, g v ≠ m) (hp : ∀ x y, G.Adj x y → g x ≠ g y) :
    G.Colorable 6 := by
  refine ⟨Coloring.mk (fun v => ⟨if g v < m then g v else g v - 1,
    by have := hlt v; have := hne v; split_ifs <;> omega⟩) ?_⟩
  intro x y hxy heq
  simp only [Fin.mk.injEq] at heq
  have h1 := hp x y hxy; have := hne x; have := hne y
  split_ifs at heq <;> omega

lemma no_K5 (G : SimpleGraph (Fin n)) (hcf : G.CliqueFree 5) (v0 v1 v2 v3 v4 : Fin n)
    (h01 : G.Adj v0 v1) (h02 : G.Adj v0 v2) (h03 : G.Adj v0 v3) (h04 : G.Adj v0 v4)
    (h12 : G.Adj v1 v2) (h13 : G.Adj v1 v3) (h14 : G.Adj v1 v4) (h23 : G.Adj v2 v3)
    (h24 : G.Adj v2 v4) (h34 : G.Adj v3 v4) : False := by
  let v : Fin 5 → Fin n := ![v0, v1, v2, v3, v4]
  have hv : ∀ i j : Fin 5, i ≠ j → G.Adj (v i) (v j) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | exact h01 | exact h02 | exact h03 | exact h04 | exact h12 | exact h13 | exact h14 | exact h23 | exact h24 | exact h34 | exact h01.symm | exact h02.symm | exact h03.symm | exact h04.symm | exact h12.symm | exact h13.symm | exact h14.symm | exact h23.symm | exact h24.symm | exact h34.symm
  have hinj : Function.Injective v := fun i j hij => by
    by_contra hne
    have h := hv i j hne
    rw [hij] at h
    exact G.loopless.irrefl _ h
  apply hcf (Finset.univ.image v)
  refine ⟨?_, ?_⟩
  · intro x hx y hy hxy
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hx hy
    obtain ⟨i, rfl⟩ := hx
    obtain ⟨j, rfl⟩ := hy
    exact hv i j (fun e => hxy (e ▸ rfl))
  · rw [Finset.card_image_of_injective _ hinj]; simp

lemma uniq_of_clique (G : SimpleGraph (Fin n)) {S : Finset (Fin n)}
    (hS : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → G.Adj a b) (hcol : ColOn G S 4) : UniqOn G S := by
  refine ⟨hcol, fun c1 c2 h1 h2 a ha b hb => ?_⟩
  by_cases hab : a = b
  · subst hab; simp
  · exact ⟨fun e => absurd e (h1 a ha b hb (hS a ha b hb hab)),
      fun e => absurd e (h2 a ha b hb (hS a ha b hb hab))⟩

/-- Adding a vertex `u` adjacent to three differently coloured vertices keeps unique
colourability. -/
lemma uniq_extend (G : SimpleGraph (Fin n)) {S : Finset (Fin n)} (hS : UniqOn G S)
    {a b d u : Fin n} (ha : a ∈ S) (hb : b ∈ S) (hd : d ∈ S) (c0 : Fin n → Fin 4)
    (hc0 : PropOn G S c0) (hab : c0 a ≠ c0 b) (had : c0 a ≠ c0 d) (hbd : c0 b ≠ c0 d)
    (_hu : u ∉ S) (hua : G.Adj u a) (hub : G.Adj u b) (hud : G.Adj u d)
    (hcol : ColOn G (insert u S) 4) : UniqOn G (insert u S) := by
  refine ⟨hcol, ?_⟩
  have key : ∀ c : Fin n → Fin 4, PropOn G (insert u S) c → ∀ x ∈ S,
      (c u = c x ↔ (c x ≠ c a ∧ c x ≠ c b ∧ c x ≠ c d)) := by
    intro c hc x hx
    have hcS : PropOn G S c := hc.mono (Finset.subset_insert u S)
    have e1 : c a ≠ c b := fun e => hab ((hS.2 c c0 hcS hc0 a ha b hb).mp e)
    have e2 : c a ≠ c d := fun e => had ((hS.2 c c0 hcS hc0 a ha d hd).mp e)
    have e3 : c b ≠ c d := fun e => hbd ((hS.2 c c0 hcS hc0 b hb d hd).mp e)
    have hmu := Finset.mem_insert_self u S
    have f1 : c u ≠ c a := hc u hmu a (Finset.mem_insert_of_mem ha) hua
    have f2 : c u ≠ c b := hc u hmu b (Finset.mem_insert_of_mem hb) hub
    have f3 : c u ≠ c d := hc u hmu d (Finset.mem_insert_of_mem hd) hud
    constructor
    · intro e; rw [← e]; exact ⟨f1, f2, f3⟩
    · rintro ⟨g1, g2, g3⟩
      rcases fin4_cover (c a) (c b) (c d) (c u) (c x) e1 e2 (Ne.symm f1) e3 (Ne.symm f2)
        (Ne.symm f3) with h | h | h | h
      · exact absurd h g1
      · exact absurd h g2
      · exact absurd h g3
      · exact h.symm
  intro c1 c2 h1 h2 x hx y hy
  have h1S := h1.mono (Finset.subset_insert u S)
  have h2S := h2.mono (Finset.subset_insert u S)
  have tr : ∀ z ∈ S, ∀ w ∈ S, (c1 z = c1 w ↔ c2 z = c2 w) :=
    fun z hz w hw => hS.2 c1 c2 h1S h2S z hz w hw
  have case2 : ∀ y ∈ S, (c1 u = c1 y ↔ c2 u = c2 y) := by
    intro y hyS
    simp only [key c1 h1 y hyS, key c2 h2 y hyS, ne_eq, tr y hyS a ha, tr y hyS b hb,
      tr y hyS d hd]
  rcases Finset.mem_insert.mp hx with hxu | hxS <;> rcases Finset.mem_insert.mp hy with hyu | hyS
  · simp [hxu, hyu]
  · rw [hxu]; exact case2 y hyS
  · rw [hyu, @eq_comm _ (c1 x), @eq_comm _ (c2 x)]; exact case2 x hxS
  · exact tr x hxS y hyS

/-- If `u` cannot be added to a `4`-coloured `S`, its neighbours in `S` see all `4` colours. -/
lemma nbr_all_colors (G : SimpleGraph (Fin n)) {S : Finset (Fin n)} {u : Fin n} (hu : u ∉ S)
    (φ : Fin n → Fin 4) (hφ : PropOn G S φ) (hnc : ¬ ColOn G (insert u S) 4) (col : Fin 4) :
    ∃ w ∈ S, G.Adj u w ∧ φ w = col := by
  by_contra hno
  push Not at hno
  apply hnc
  refine ⟨Function.update φ u col, ?_⟩
  intro a ha b hb hab
  rcases Finset.mem_insert.mp ha with hau | haS <;> rcases Finset.mem_insert.mp hb with hbu | hbS
  · exact absurd (hau.trans hbu.symm) hab.ne
  · have hbu : b ≠ u := fun e => hu (e ▸ hbS)
    rw [hau, Function.update_self, Function.update_of_ne hbu]
    exact (hno b hbS (hau ▸ hab)).symm
  · have hau : a ≠ u := fun e => hu (e ▸ haS)
    rw [hbu, Function.update_self, Function.update_of_ne hau]
    exact hno a haS (hbu ▸ hab).symm
  · have hau : a ≠ u := fun e => hu (e ▸ haS)
    have hbu : b ≠ u := fun e => hu (e ▸ hbS)
    rw [Function.update_of_ne hau, Function.update_of_ne hbu]
    exact hφ a haS b hbS hab

/-- **Stiebitz, Theorem 2.2(i)** for `(s, t) = (3, 5)`: for a triangle `K` and a proper
`4`-colouring of `G - K`, every colour class has a vertex complete to `K`. -/
lemma complete_witness (G : SimpleGraph (Fin n)) (hnot6 : ¬ G.Colorable 6) {a b d : Fin n}
    (hab : G.Adj a b) (had : G.Adj a d) (hbd : G.Adj b d) (c : Fin n → Fin 4)
    (hc : PropOn G ({a, b, d} : Finset (Fin n))ᶜ c) (col : Fin 4) :
    ∃ v, v ≠ a ∧ v ≠ b ∧ v ≠ d ∧ c v = col ∧ G.Adj v a ∧ G.Adj v b ∧ G.Adj v d := by
  by_contra hno
  push Not at hno
  apply hnot6
  have hK : ∀ v, v ≠ a → v ≠ b → v ≠ d → v ∈ ({a, b, d} : Finset (Fin n))ᶜ := by
    intro v h1 h2 h3
    simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨h1, h2, h3⟩
  have hab' := hab.ne
  have had' := had.ne
  have hbd' := hbd.ne
  let inK : Fin n → Prop := fun v => v = a ∨ v = b ∨ v = d
  let mv : Fin n → Prop := fun v => inK v ∨ c v = col
  let tgt : Fin n → Fin n := fun v =>
    if inK v then v else if ¬ G.Adj v a then a else if ¬ G.Adj v b then b else d
  let idx : Fin n → ℕ := fun v => if v = a then 4 else if v = b then 5 else 6
  let g : Fin n → ℕ := fun v => if mv v then idx (tgt v) else (c v).val
  have hg : ∀ v, g v = if mv v then idx (tgt v) else (c v).val := fun v => rfl
  have htgt : ∀ v, tgt v = if inK v then v else if ¬ G.Adj v a then a else
      if ¬ G.Adj v b then b else d := fun v => rfl
  have hidx : ∀ v, idx v = if v = a then 4 else if v = b then 5 else 6 := fun v => rfl
  have htgtK : ∀ v, inK (tgt v) := by
    intro v
    rw [htgt v]
    split_ifs with h1 <;>
      first | exact h1 | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl)
  have htgt_self : ∀ v, inK v → tgt v = v := fun v hv => by rw [htgt v, if_pos hv]
  have htgt_nadj : ∀ v, ¬ inK v → c v = col → ¬ G.Adj v (tgt v) := by
    intro v hv hcv
    have hva : v ≠ a := fun e => hv (Or.inl e)
    have hvb : v ≠ b := fun e => hv (Or.inr (Or.inl e))
    have hvd : v ≠ d := fun e => hv (Or.inr (Or.inr e))
    rw [htgt v, if_neg hv]
    by_cases h1 : G.Adj v a
    · by_cases h2 : G.Adj v b
      · rw [if_neg (not_not.mpr h1), if_neg (not_not.mpr h2)]
        exact hno v hva hvb hvd hcv h1 h2
      · rw [if_neg (not_not.mpr h1), if_pos h2]
        exact h2
    · rw [if_pos h1]
      exact h1
  have hidx_ge : ∀ v, 4 ≤ idx v ∧ idx v ≤ 6 := by
    intro v; rw [hidx v]; split_ifs <;> omega
  have hidx_inj : ∀ x y, inK x → inK y → idx x = idx y → x = y := by
    intro x y hx hy he
    rw [hidx x, hidx y] at he
    have hba' := Ne.symm hab'
    have hda' := Ne.symm had'
    have hdb' := Ne.symm hbd'
    rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;> rw [hx, hy] at he ⊢ <;>
      simp [hba', hda', hdb'] at he ⊢
  have hcc : ∀ x y, ¬ inK x → ¬ inK y → G.Adj x y → c x ≠ c y := by
    intro x y hx hy hxy
    exact hc x (hK x (fun e => hx (Or.inl e)) (fun e => hx (Or.inr (Or.inl e)))
      (fun e => hx (Or.inr (Or.inr e)))) y (hK y (fun e => hy (Or.inl e))
      (fun e => hy (Or.inr (Or.inl e))) (fun e => hy (Or.inr (Or.inr e)))) hxy
  apply colorable6_of_nat G g col.val (by have := col.isLt; omega)
  · intro v
    rw [hg v]
    have := (c v).isLt
    have := hidx_ge (tgt v)
    split_ifs <;> omega
  · intro v
    rw [hg v]
    have := (c v).isLt
    have := col.isLt
    have := hidx_ge (tgt v)
    split_ifs with hv
    · omega
    · intro e
      exact hv (Or.inr (Fin.ext e))
  · intro x y hxy heq
    rw [hg x, hg y] at heq
    by_cases hx : mv x <;> by_cases hy : mv y
    · rw [if_pos hx, if_pos hy] at heq
      have ht := hidx_inj _ _ (htgtK x) (htgtK y) heq
      by_cases hxK : inK x <;> by_cases hyK : inK y
      · rw [htgt_self x hxK, htgt_self y hyK] at ht
        exact hxy.ne ht
      · have hcy : c y = col := hy.resolve_left hyK
        rw [htgt_self x hxK] at ht
        exact htgt_nadj y hyK hcy (by rw [← ht]; exact hxy.symm)
      · have hcx : c x = col := hx.resolve_left hxK
        rw [htgt_self y hyK] at ht
        exact htgt_nadj x hxK hcx (by rw [ht]; exact hxy)
      · exact hcc x y hxK hyK hxy ((hx.resolve_left hxK).trans (hy.resolve_left hyK).symm)
    · rw [if_pos hx, if_neg hy] at heq
      have := hidx_ge (tgt x); have := (c y).isLt; omega
    · rw [if_neg hx, if_pos hy] at heq
      have := hidx_ge (tgt y); have := (c x).isLt; omega
    · rw [if_neg hx, if_neg hy] at heq
      exact hcc x y (fun h => hx (Or.inl h)) (fun h => hy (Or.inl h)) hxy (Fin.ext heq)

/-! ## Part 2 — walks and parity -/

lemma even_iff_col2 (G : SimpleGraph (Fin n)) {S : Finset (Fin n)} (c : Fin n → Fin 2)
    (hc : PropOn G S c) : ∀ {a b : Fin n} (w : G.Walk a b), (∀ x ∈ w.support, x ∈ S) →
      (Even w.length ↔ c a = c b) := by
  intro a b w
  induction w with
  | nil => intro _; simp
  | @cons u v w h p ih =>
    intro hs
    have hu : u ∈ S := hs u (by simp)
    have hv : v ∈ S := hs v (by simp)
    have hp : ∀ x ∈ p.support, x ∈ S := fun x hx => hs x (by simp [hx])
    rw [Walk.length_cons, Nat.even_add_one, ih hp]
    have huv : c u ≠ c v := hc u hu v hv h
    revert huv
    generalize c u = x
    generalize c v = y
    generalize c w = z
    revert x y z
    decide

lemma visits_of_col2 (G : SimpleGraph (Fin n)) {S T : Finset (Fin n)} {u : Fin n}
    (hT : ∀ x ∈ S, x ≠ u → x ∈ T) (h2 : ColOn G T 2) {v : Fin n} (w : G.Walk v v)
    (hw : ∀ x ∈ w.support, x ∈ S) (hodd : Odd w.length) : u ∈ w.support := by
  by_contra hu
  obtain ⟨c, hc⟩ := h2
  have hs : ∀ x ∈ w.support, x ∈ T := fun x hx => hT x (hw x hx) (fun e => hu (e ▸ hx))
  have := (even_iff_col2 G c hc w hs).mpr rfl
  exact (Nat.not_even_iff_odd.mpr hodd) this

lemma not_col2_of_odd (G : SimpleGraph (Fin n)) {S : Finset (Fin n)} {v : Fin n}
    (w : G.Walk v v) (hw : ∀ x ∈ w.support, x ∈ S) (hodd : Odd w.length) : ¬ ColOn G S 2 := by
  rintro ⟨c, hc⟩
  exact (Nat.not_even_iff_odd.mpr hodd) ((even_iff_col2 G c hc w hw).mpr rfl)

lemma exists_oddIn (G : SimpleGraph (Fin n)) {S : Finset (Fin n)} (h : ¬ ColOn G S 2) :
    ∃ L, OddIn G S L := by
  have h' : ¬ (G.induce (S : Set (Fin n))).Colorable 2 :=
    fun hc => h (colOn_of_induce G (fun x hx => hx) (by norm_num) hc)
  rw [two_colorable_iff_forall_loop_even] at h'
  push Not at h'
  obtain ⟨u, w, hw⟩ := h'
  refine ⟨w.length, _, w.map (Embedding.induce (S : Set (Fin n))).toHom, Walk.length_map _ _,
    Nat.not_even_iff_odd.mp hw, ?_⟩
  intro x hx
  rw [Walk.support_map, List.mem_map] at hx
  obtain ⟨y, _, rfl⟩ := hx
  exact y.2

lemma two_le_length (G : SimpleGraph (Fin n)) {a b : Fin n} (w : G.Walk a b) (hab : a ≠ b)
    (hadj : ¬ G.Adj a b) : 2 ≤ w.length := by
  cases w with
  | nil => exact absurd rfl hab
  | cons h p =>
    cases p with
    | nil => exact absurd h hadj
    | cons h' p' => simp only [Walk.length_cons]; omega

/-- One of three named vertices. -/
def IsU (u1 u2 u3 x : Fin n) : Prop := x = u1 ∨ x = u2 ∨ x = u3

lemma third (u1 u2 u3 : Fin n) (h12 : u1 ≠ u2) (h13 : u1 ≠ u3) (h23 : u2 ≠ u3) {s t : Fin n}
    (_hst : s ≠ t) : ∃ c, IsU u1 u2 u3 c ∧ c ≠ s ∧ c ≠ t := by
  by_cases h1 : s ≠ u1 ∧ t ≠ u1
  · exact ⟨u1, Or.inl rfl, fun e => h1.1 e.symm, fun e => h1.2 e.symm⟩
  by_cases h2 : s ≠ u2 ∧ t ≠ u2
  · exact ⟨u2, Or.inr (Or.inl rfl), fun e => h2.1 e.symm, fun e => h2.2 e.symm⟩
  push Not at h1 h2
  refine ⟨u3, Or.inr (Or.inr rfl), ?_, ?_⟩
  · intro e
    have ht1 : t = u1 := h1 (fun hs1 => h13 (e.trans hs1).symm)
    have ht2 : t = u2 := h2 (fun hs2 => h23 (e.trans hs2).symm)
    exact h12 (ht1.symm.trans ht2)
  · intro e
    have hs1 : s = u1 := by
      by_contra hne
      exact h13 (e.trans (h1 hne)).symm
    have hs2 : s = u2 := by
      by_contra hne
      exact h23 (e.trans (h2 hne)).symm
    exact h12 (hs1.symm.trans hs2)

/-- Shorten an odd walk between two of the three vertices until it misses the third. -/
lemma refine_walk (G : SimpleGraph (Fin n)) (u1 u2 u3 : Fin n) (h12 : u1 ≠ u2) (h13 : u1 ≠ u3)
    (h23 : u2 ≠ u3) : ∀ (m : ℕ) {s t : Fin n} (P : G.Walk s t), P.length ≤ m →
    IsU u1 u2 u3 s → IsU u1 u2 u3 t → s ≠ t → Odd P.length →
    ∃ s' t' : Fin n, ∃ P' : G.Walk s' t', ∃ c : Fin n, IsU u1 u2 u3 s' ∧ IsU u1 u2 u3 t' ∧
      Odd P'.length ∧ P'.length ≤ P.length ∧ (∀ x ∈ P'.support, x ∈ P.support) ∧
      c ≠ s' ∧ c ≠ t' ∧ IsU u1 u2 u3 c ∧ c ∉ P'.support := by
  intro m
  induction m with
  | zero =>
    intro s t P hP _ _ _ hodd
    rw [Nat.odd_iff] at hodd
    omega
  | succ m ih =>
    intro s t P hP hs ht hst hodd
    obtain ⟨c, hc, hcs, hct⟩ := third u1 u2 u3 h12 h13 h23 hst
    by_cases hcP : c ∈ P.support
    · have hsplit := congrArg Walk.length (P.take_spec hcP)
      rw [Walk.length_append] at hsplit
      have hl1 : 1 ≤ (P.takeUntil c hcP).length := by
        rcases Nat.eq_zero_or_pos (P.takeUntil c hcP).length with h0 | h0
        · exact absurd (Walk.eq_of_length_eq_zero h0) (Ne.symm hcs)
        · exact h0
      have hl2 : 1 ≤ (P.dropUntil c hcP).length := by
        rcases Nat.eq_zero_or_pos (P.dropUntil c hcP).length with h0 | h0
        · exact absurd (Walk.eq_of_length_eq_zero h0) hct
        · exact h0
      rw [Nat.odd_iff] at hodd
      rcases Nat.even_or_odd (P.takeUntil c hcP).length with he | ho
      · have ho2 : Odd (P.dropUntil c hcP).length := by
          rw [Nat.even_iff] at he; rw [Nat.odd_iff]; omega
        obtain ⟨s', t', P', c', h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
          ih (P.dropUntil c hcP) (by omega) hc ht hct ho2
        exact ⟨s', t', P', c', h1, h2, h3, by omega,
          fun x hx => P.support_dropUntil_subset_support hcP (h5 x hx), h6, h7, h8, h9⟩
      · obtain ⟨s', t', P', c', h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
          ih (P.takeUntil c hcP) (by omega) hs hc (Ne.symm hcs) ho
        exact ⟨s', t', P', c', h1, h2, h3, by omega,
          fun x hx => P.support_takeUntil_subset_support hcP (h5 x hx), h6, h7, h8, h9⟩
    · exact ⟨s, t, P, c, hs, ht, hodd, le_rfl, fun x hx => hx, hcs, hct, hc, hcP⟩

/-- An odd closed walk through three pairwise non-adjacent vertices has an odd segment between
two of them of length at most `L - 4`. -/
lemma three_seg (G : SimpleGraph (Fin n)) (u1 u2 u3 : Fin n) (h12 : u1 ≠ u2) (h13 : u1 ≠ u3)
    (h23 : u2 ≠ u3) (n12 : ¬ G.Adj u1 u2) (n13 : ¬ G.Adj u1 u3) (n23 : ¬ G.Adj u2 u3)
    (W : G.Walk u1 u1) (hodd : Odd W.length) (h2 : u2 ∈ W.support) (h3 : u3 ∈ W.support) :
    ∃ s t : Fin n, ∃ P : G.Walk s t, IsU u1 u2 u3 s ∧ IsU u1 u2 u3 t ∧ s ≠ t ∧
      Odd P.length ∧ P.length + 4 ≤ W.length ∧ ∀ x ∈ P.support, x ∈ W.support := by
  have hsp := congrArg Walk.length (W.take_spec h2)
  rw [Walk.length_append] at hsp
  have hPsub := W.support_takeUntil_subset_support h2
  have hQsub := W.support_dropUntil_subset_support h2
  have hlP := two_le_length G (W.takeUntil u2 h2) h12 n12
  have hlQ := two_le_length G (W.dropUntil u2 h2) h12.symm (fun h => n12 h.symm)
  have h3' : u3 ∈ (W.takeUntil u2 h2).support ∨ u3 ∈ (W.dropUntil u2 h2).support := by
    rw [← Walk.mem_support_append_iff, W.take_spec h2]; exact h3
  rw [Nat.odd_iff] at hodd
  rcases h3' with h3P | h3Q
  · have hsp2 := congrArg Walk.length ((W.takeUntil u2 h2).take_spec h3P)
    rw [Walk.length_append] at hsp2
    have hl1 := two_le_length G ((W.takeUntil u2 h2).takeUntil u3 h3P) h13 n13
    have hl2 := two_le_length G ((W.takeUntil u2 h2).dropUntil u3 h3P) h23.symm
      (fun h => n23 h.symm)
    have s1 := (W.takeUntil u2 h2).support_takeUntil_subset_support h3P
    have s2 := (W.takeUntil u2 h2).support_dropUntil_subset_support h3P
    rcases Nat.even_or_odd ((W.takeUntil u2 h2).takeUntil u3 h3P).length with e1 | o1
    · rcases Nat.even_or_odd ((W.takeUntil u2 h2).dropUntil u3 h3P).length with e2 | o2
      · refine ⟨u2, u1, W.dropUntil u2 h2, Or.inr (Or.inl rfl), Or.inl rfl, h12.symm, ?_,
          by omega, fun x hx => hQsub hx⟩
        rw [Nat.even_iff] at e1 e2; rw [Nat.odd_iff]; omega
      · exact ⟨u3, u2, (W.takeUntil u2 h2).dropUntil u3 h3P, Or.inr (Or.inr rfl),
          Or.inr (Or.inl rfl), h23.symm, o2, by omega, fun x hx => hPsub (s2 hx)⟩
    · exact ⟨u1, u3, (W.takeUntil u2 h2).takeUntil u3 h3P, Or.inl rfl, Or.inr (Or.inr rfl),
        h13, o1, by omega, fun x hx => hPsub (s1 hx)⟩
  · have hsp2 := congrArg Walk.length ((W.dropUntil u2 h2).take_spec h3Q)
    rw [Walk.length_append] at hsp2
    have hl1 := two_le_length G ((W.dropUntil u2 h2).takeUntil u3 h3Q) h23 n23
    have hl2 := two_le_length G ((W.dropUntil u2 h2).dropUntil u3 h3Q) h13.symm
      (fun h => n13 h.symm)
    have s1 := (W.dropUntil u2 h2).support_takeUntil_subset_support h3Q
    have s2 := (W.dropUntil u2 h2).support_dropUntil_subset_support h3Q
    rcases Nat.even_or_odd ((W.dropUntil u2 h2).takeUntil u3 h3Q).length with e1 | o1
    · rcases Nat.even_or_odd ((W.dropUntil u2 h2).dropUntil u3 h3Q).length with e2 | o2
      · refine ⟨u1, u2, W.takeUntil u2 h2, Or.inl rfl, Or.inr (Or.inl rfl), h12, ?_,
          by omega, fun x hx => hPsub hx⟩
        rw [Nat.even_iff] at e1 e2; rw [Nat.odd_iff]; omega
      · exact ⟨u3, u1, (W.dropUntil u2 h2).dropUntil u3 h3Q, Or.inr (Or.inr rfl),
          Or.inl rfl, h13.symm, o2, by omega, fun x hx => hQsub (s2 hx)⟩
    · exact ⟨u2, u3, (W.dropUntil u2 h2).takeUntil u3 h3Q, Or.inr (Or.inl rfl),
        Or.inr (Or.inr rfl), h23, o1, by omega, fun x hx => hQsub (s1 hx)⟩


/-! ## Part 3 — Stiebitz sequences -/

lemma mem_pre {f : ℕ → Fin n} {i : ℕ} {x : Fin n} : x ∈ Pre f i ↔ ∃ m < i, f m = x := by
  simp [Pre, Finset.mem_image, Finset.mem_range]

lemma mem_pre_of_lt (f : ℕ → Fin n) {m i : ℕ} (h : m < i) : f m ∈ Pre f i :=
  mem_pre.mpr ⟨m, h, rfl⟩

lemma pre_mono (f : ℕ → Fin n) {i j : ℕ} (h : i ≤ j) : Pre f i ⊆ Pre f j := by
  intro x hx
  obtain ⟨m, hm, rfl⟩ := mem_pre.mp hx
  exact mem_pre_of_lt f (by omega)

lemma pre_succ (f : ℕ → Fin n) (k : ℕ) : Pre f (k + 1) = insert (f k) (Pre f k) := by
  ext x
  simp only [Finset.mem_insert, mem_pre]
  constructor
  · rintro ⟨m, hm, rfl⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hm with h | h
    · exact Or.inr ⟨m, h, rfl⟩
    · exact Or.inl (by rw [h])
  · rintro (rfl | ⟨m, hm, rfl⟩)
    · exact ⟨k, by omega, rfl⟩
    · exact ⟨m, by omega, rfl⟩

lemma pre_update_of_le (f : ℕ → Fin n) (k : ℕ) (v : Fin n) {i : ℕ} (hi : i ≤ k) :
    Pre (Function.update f k v) i = Pre f i := by
  ext x
  simp only [mem_pre]
  constructor
  · rintro ⟨m, hm, rfl⟩
    exact ⟨m, hm, (Function.update_of_ne (show m ≠ k by omega) v f).symm⟩
  · rintro ⟨m, hm, rfl⟩
    exact ⟨m, hm, Function.update_of_ne (show m ≠ k by omega) v f⟩

lemma pre_update_succ (f : ℕ → Fin n) (k : ℕ) (v : Fin n) :
    Pre (Function.update f k v) (k + 1) = insert v (Pre f k) := by
  rw [pre_succ, Function.update_self, pre_update_of_le f k v le_rfl]

lemma good_prefix (G : SimpleGraph (Fin n)) {k : ℕ} {f : ℕ → Fin n} (hf : Good G (k + 1) f) :
    Good G k f :=
  ⟨fun i _ j _ h => hf.1 i (by omega) j (by omega) h, fun i _ => hf.2.1 i (by omega),
    fun i _ h2 => hf.2.2 i (by omega) h2⟩

lemma good_step (G : SimpleGraph (Fin n)) {k : ℕ} {f : ℕ → Fin n} (hf : Good G k f) {v : Fin n}
    (hv : v ∉ Pre f k) (hU : UniqOn G (insert v (Pre f k)))
    (htri : 2 ≤ k → ∃ j1 < k, ∃ j2 < k,
      G.Adj v (f j1) ∧ G.Adj v (f j2) ∧ G.Adj (f j1) (f j2)) :
    Good G (k + 1) (Function.update f k v) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i hi j hj h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | hi' <;>
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | hj'
    · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)] at h
      exact hf.1 i hi' j hj' h
    · rw [Function.update_of_ne (by omega), hj', Function.update_self] at h
      exact absurd (h ▸ mem_pre_of_lt f hi') hv
    · rw [hi', Function.update_self, Function.update_of_ne (by omega)] at h
      exact absurd (h.symm ▸ mem_pre_of_lt f hj') hv
    · omega
  · intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le hi) with hi' | hi'
    · rw [pre_update_of_le f k v (by omega)]; exact hf.2.1 i (by omega)
    · rw [hi', pre_update_succ]; exact hU
  · intro i hi h2
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | hi'
    · obtain ⟨j1, hj1, j2, hj2, a1, a2, a12⟩ := hf.2.2 i hi' h2
      refine ⟨j1, hj1, j2, hj2, ?_⟩
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega)]
      exact ⟨a1, a2, a12⟩
    · rw [hi'] at h2 ⊢
      obtain ⟨j1, hj1, j2, hj2, a1, a2, a12⟩ := htri h2
      refine ⟨j1, hj1, j2, hj2, ?_⟩
      rw [Function.update_self, Function.update_of_ne (by omega),
        Function.update_of_ne (by omega)]
      exact ⟨a1, a2, a12⟩

lemma good_le (G : SimpleGraph (Fin n)) {r : ℕ} {f : ℕ → Fin n} (hf : Good G r f) : r ≤ n := by
  have hinj : Set.InjOn f ↑(Finset.range r) := by
    intro i hi j hj h
    exact hf.1 i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj) h
  have h1 : (Pre f r).card = r := by
    rw [Pre, Finset.card_image_of_injOn hinj, Finset.card_range]
  have h2 := Finset.card_le_univ (Pre f r)
  rw [Fintype.card_fin] at h2
  omega

lemma good_four (G : SimpleGraph (Fin n)) (q : Fin 4 → Fin n)
    (hq : ∀ i j, i ≠ j → G.Adj (q i) (q j)) : ∃ f, Good G 4 f := by
  let f : ℕ → Fin n := fun i => if h : i < 4 then q ⟨i, h⟩ else q 0
  have hf : ∀ i (h : i < 4), f i = q ⟨i, h⟩ := fun i h => by simp [f, h]
  have hqinj : ∀ i j, q i = q j → i = j := fun i j h => by
    by_contra hne
    have := hq i j hne
    rw [h] at this
    exact G.loopless.irrefl _ this
  have hsub : ∀ i, Pre f i ⊆ Finset.univ.image q := by
    intro i x hx
    obtain ⟨m, _, rfl⟩ := mem_pre.mp hx
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    by_cases hm : m < 4
    · exact ⟨⟨m, hm⟩, (hf m hm).symm⟩
    · exact ⟨0, by simp [f, hm]⟩
  have hcl : ∀ a ∈ Finset.univ.image q, ∀ b ∈ Finset.univ.image q, a ≠ b → G.Adj a b := by
    intro a ha b hb hab
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at ha hb
    obtain ⟨i, rfl⟩ := ha
    obtain ⟨j, rfl⟩ := hb
    exact hq i j (fun e => hab (e ▸ rfl))
  have hcol : ColOn G (Finset.univ.image q) 4 := by
    refine ⟨fun v => if h : ∃ i, q i = v then h.choose else 0, ?_⟩
    intro a ha b hb hab
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at ha hb
    dsimp only
    rw [dif_pos ha, dif_pos hb]
    intro e
    apply hab.ne
    calc a = q ha.choose := ha.choose_spec.symm
      _ = q hb.choose := by rw [e]
      _ = b := hb.choose_spec
  refine ⟨f, ?_, ?_, ?_⟩
  · intro i hi j hj h
    rw [hf i hi, hf j hj] at h
    have := hqinj _ _ h
    simpa using this
  · intro i _
    obtain ⟨c, hc⟩ := hcol
    exact uniq_of_clique G (fun a ha b hb hab => hcl a (hsub i ha) b (hsub i hb) hab)
      ⟨c, hc.mono (hsub i)⟩
  · intro i hi h2
    refine ⟨0, by omega, 1, by omega, ?_⟩
    rw [hf i hi, hf 0 (by omega), hf 1 (by omega)]
    refine ⟨hq _ _ ?_, hq _ _ ?_, hq _ _ ?_⟩ <;> simp [Fin.ext_iff] <;> omega

/-! ## Part 4 — the odd-walk descent -/

lemma descent (G : SimpleGraph (Fin n)) (X : Finset (Fin n)) (xr u1 u2 u3 : Fin n)
    (h12 : u1 ≠ u2) (h13 : u1 ≠ u3) (h23 : u2 ≠ u3)
    (n12 : ¬ G.Adj u1 u2) (n13 : ¬ G.Adj u1 u3) (n23 : ¬ G.Adj u2 u3)
    (a1 : G.Adj xr u1) (a2 : G.Adj xr u2) (a3 : G.Adj xr u3)
    (c1 : ColOn G (insert u1 X)ᶜ 2) (c2 : ColOn G (insert u2 X)ᶜ 2)
    (c3 : ColOn G (insert u3 X)ᶜ 2)
    {v : Fin n} (W : G.Walk v v) (hodd : Odd W.length) (hW : ∀ x ∈ W.support, x ∈ Xᶜ) :
    ∃ cc, IsU u1 u2 u3 cc ∧ ∃ w : Fin n, ∃ Z : G.Walk w w, Z.length < W.length ∧
      Odd Z.length ∧ ∀ x ∈ Z.support, x = xr ∨ (x ∉ X ∧ x ≠ cc) := by
  have hT : ∀ u, ∀ x ∈ Xᶜ, x ≠ u → x ∈ (insert u X)ᶜ := by
    intro u x hx hxu
    simp only [Finset.mem_compl, Finset.mem_insert, not_or] at hx ⊢
    exact ⟨hxu, hx⟩
  have hu1 : u1 ∈ W.support := visits_of_col2 G (hT u1) c1 W hW hodd
  let W' : G.Walk u1 u1 := (W.dropUntil u1 hu1).append (W.takeUntil u1 hu1)
  have hW'len : W'.length = W.length := by
    have := congrArg Walk.length (W.take_spec hu1)
    rw [Walk.length_append] at this
    simp only [W', Walk.length_append]
    omega
  have hW'sub : ∀ x ∈ W'.support, x ∈ W.support := by
    intro x hx
    rcases (Walk.mem_support_append_iff _ _).mp hx with h | h
    · exact W.support_dropUntil_subset_support hu1 h
    · exact W.support_takeUntil_subset_support hu1 h
  have hW'out : ∀ x ∈ W'.support, x ∈ Xᶜ := fun x hx => hW x (hW'sub x hx)
  have hodd' : Odd W'.length := by rw [hW'len]; exact hodd
  have hu2 := visits_of_col2 G (hT u2) c2 W' hW'out hodd'
  have hu3 := visits_of_col2 G (hT u3) c3 W' hW'out hodd'
  obtain ⟨s, t, P, hs, ht, hst, hPodd, hPlen, hPsub⟩ :=
    three_seg G u1 u2 u3 h12 h13 h23 n12 n13 n23 W' hodd' hu2 hu3
  obtain ⟨s', t', P', cc, hs', ht', hP'odd, hP'len, hP'sub, -, -, hcc, hccP⟩ :=
    refine_walk G u1 u2 u3 h12 h13 h23 P.length P le_rfl hs ht hst hPodd
  have adj_of_U : ∀ x, IsU u1 u2 u3 x → G.Adj xr x := by
    intro x hx
    rcases hx with hx | hx | hx <;> rw [hx] <;> assumption
  refine ⟨cc, hcc, xr, Walk.cons (adj_of_U s' hs') (P'.concat (adj_of_U t' ht').symm), ?_, ?_, ?_⟩
  · simp only [Walk.length_cons, Walk.length_concat]
    omega
  · simp only [Walk.length_cons, Walk.length_concat]
    rw [Nat.odd_iff] at hP'odd ⊢
    omega
  · intro x hx
    rw [Walk.support_cons, List.mem_cons, Walk.support_concat, List.mem_append,
      List.mem_singleton] at hx
    rcases hx with h | h | h
    · exact Or.inl h
    · right
      have hxW : x ∈ W.support := hW'sub x (hPsub x (hP'sub x h))
      exact ⟨Finset.mem_compl.mp (hW x hxW), fun e => hccP (e ▸ h)⟩
    · exact Or.inl h

/-! ## Part 5 — Stiebitz's theorem at `ω = 4` -/

theorem no_35_omega4 (G : SimpleGraph (Fin n)) (hnot6 : ¬ G.Colorable 6)
    (hcf5 : G.CliqueFree 5) (q : Fin 4 → Fin n) (hq : ∀ i j, i ≠ j → G.Adj (q i) (q j))
    (hns : ∀ S : Finset (Fin n), ColOn G S 2 ∨ ColOn G Sᶜ 4) : False := by
  obtain ⟨f4, hf4⟩ := good_four G q hq
  obtain ⟨R, hRspec, hRmax, hR4⟩ : ∃ R, (∃ f, Good G R f) ∧ (∀ f, ¬ Good G (R + 1) f) ∧
      4 ≤ R := by
    refine ⟨Nat.findGreatest (fun r => ∃ f, Good G r f) n,
      Nat.findGreatest_spec (P := fun r => ∃ f, Good G r f) (good_le G hf4) ⟨f4, hf4⟩,
      fun f hf => ?_,
      Nat.le_findGreatest (P := fun r => ∃ f, Good G r f) (good_le G hf4) ⟨f4, hf4⟩⟩
    have := Nat.le_findGreatest (P := fun r => ∃ f, Good G r f) (good_le G hf) ⟨f, hf⟩
    omega
  have hex : ∃ L, ∃ f, Good G R f ∧ OddIn G (Pre f R)ᶜ L := by
    obtain ⟨f, hf⟩ := hRspec
    obtain ⟨L, hL⟩ := exists_oddIn G
      (fun h2 => hnot6 (col6_of_split G _ (hf.2.1 R le_rfl).1 h2))
    exact ⟨L, f, hf, hL⟩
  obtain ⟨f, hf, v0, W, hWlen, hWodd, hWsup⟩ := Nat.find_spec hex
  have hmin : ∀ L < Nat.find hex, ¬ ∃ f, Good G R f ∧ OddIn G (Pre f R)ᶜ L :=
    fun L hL => Nat.find_min hex hL
  obtain ⟨k, rfl⟩ : ∃ k, R = k + 1 := ⟨R - 1, by omega⟩
  have hk2 : 2 ≤ k := by omega
  have hinj := hf.1
  have memX : ∀ m < k + 1, f m ∈ Pre f (k + 1) := fun m hm => mem_pre_of_lt f hm
  -- the triangle at `f k` with lexicographically maximal earlier indices `Lam < J`
  obtain ⟨j1, hj1, j2, hj2, a1, a2, a12⟩ := hf.2.2 k (by omega) hk2
  let T : ℕ → ℕ → Prop := fun l j =>
    l < j ∧ G.Adj (f l) (f j) ∧ G.Adj (f l) (f k) ∧ G.Adj (f j) (f k)
  have hTex : ∃ j ≤ k - 1, ∃ l, T l j := by
    have hne : j1 ≠ j2 := fun e => by rw [e] at a12; exact G.loopless.irrefl _ a12
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨j2, by omega, j1, h, a12, a1.symm, a2.symm⟩
    · exact ⟨j1, by omega, j2, h, a12.symm, a2.symm, a1.symm⟩
  obtain ⟨J, hJk, hJex, hJmax⟩ : ∃ J, J ≤ k - 1 ∧ (∃ l, T l J) ∧
      ∀ j, j ≤ k - 1 → (∃ l, T l j) → j ≤ J := by
    obtain ⟨j, hj, hjT⟩ := hTex
    exact ⟨Nat.findGreatest (fun j => ∃ l, T l j) (k - 1), Nat.findGreatest_le _,
      Nat.findGreatest_spec (P := fun j => ∃ l, T l j) hj hjT,
      fun j' hj' hT' => Nat.le_findGreatest (P := fun j => ∃ l, T l j) hj' hT'⟩
  obtain ⟨Lam, hLT, hLmax⟩ : ∃ Lam, T Lam J ∧ ∀ l, T l J → l ≤ Lam := by
    obtain ⟨l, hl⟩ := hJex
    exact ⟨Nat.findGreatest (fun l => T l J) J,
      Nat.findGreatest_spec (P := fun l => T l J) hl.1.le hl,
      fun l' hl' => Nat.le_findGreatest (P := fun l => T l J) hl'.1.le hl'⟩
  obtain ⟨hLJ, hab, haxr, hbxr⟩ := hLT
  have hL0 : Lam < k := by omega
  have hJ0 : J < k := by omega
  have hL1 : Lam < k + 1 := by omega
  have hJ1 : J < k + 1 := by omega
  have hk1 : k < k + 1 := Nat.lt_succ_self k
  have hkle : k ≤ k + 1 := Nat.le_succ k
  -- vertices of `X` complete to `K = {f Lam, f J, f k}` come before `Lam`
  have hUX : ∀ m < k + 1, G.Adj (f m) (f Lam) → G.Adj (f m) (f J) → G.Adj (f m) (f k) →
      m < Lam := by
    intro m hm h1 h2 h3
    have hmJ : m ≠ J := fun e => by rw [e] at h2; exact G.loopless.irrefl _ h2
    have hmk : m ≠ k := fun e => by rw [e] at h3; exact G.loopless.irrefl _ h3
    have hmL : m ≠ Lam := fun e => by rw [e] at h1; exact G.loopless.irrefl _ h1
    by_contra hcon
    rcases lt_or_gt_of_ne hmJ with h | h
    · have := hLmax m ⟨h, h2, h3, hbxr⟩
      omega
    · have := hJmax m (by omega) ⟨Lam, by omega, h1.symm, haxr, h3⟩
      omega
  obtain ⟨φ, hφ⟩ := (hf.2.1 (k + 1) le_rfl).1
  have hφab := hφ _ (memX Lam hL1) _ (memX J hJ1) hab
  have hφak := hφ _ (memX Lam hL1) _ (memX k hk1) haxr
  have hφbk := hφ _ (memX J hJ1) _ (memX k hk1) hbxr
  have hφK : ∀ x ∈ Pre f (k + 1), G.Adj x (f Lam) → G.Adj x (f J) → G.Adj x (f k) →
      (φ x ≠ φ (f Lam) ∧ φ x ≠ φ (f J) ∧ φ x ≠ φ (f k)) := fun x hx h1 h2 h3 =>
    ⟨hφ x hx _ (memX Lam hL1) h1, hφ x hx _ (memX J hJ1) h2,
      hφ x hx _ (memX k hk1) h3⟩
  have hK2 : ¬ ColOn G ({f Lam, f J, f k} : Finset (Fin n)) 2 := by
    rintro ⟨c, hc⟩
    have e1 := hc (f Lam) (by simp) (f J) (by simp) hab
    have e2 := hc (f Lam) (by simp) (f k) (by simp) haxr
    have e3 := hc (f J) (by simp) (f k) (by simp) hbxr
    revert e1 e2 e3
    generalize c (f Lam) = x
    generalize c (f J) = y
    generalize c (f k) = z
    revert x y z
    decide
  obtain ⟨c, hc⟩ := (hns _).resolve_left hK2
  -- `c` is constant on the vertices of `X` complete to `K`
  have hmono : ∀ x ∈ Pre f (k + 1), ∀ y ∈ Pre f (k + 1),
      (G.Adj x (f Lam) ∧ G.Adj x (f J) ∧ G.Adj x (f k)) →
      (G.Adj y (f Lam) ∧ G.Adj y (f J) ∧ G.Adj y (f k)) → c x = c y := by
    intro x hx y hy hxU hyU
    obtain ⟨p1, p2, p3⟩ := hφK _ hx hxU.1 hxU.2.1 hxU.2.2
    obtain ⟨q1, q2, q3⟩ := hφK _ hy hyU.1 hyU.2.1 hyU.2.2
    obtain ⟨mx, hmx, rfl⟩ := mem_pre.mp hx
    obtain ⟨my, hmy, rfl⟩ := mem_pre.mp hy
    have hmxL := hUX mx hmx hxU.1 hxU.2.1 hxU.2.2
    have hmyL := hUX my hmy hyU.1 hyU.2.1 hyU.2.2
    have hsubK : Pre f Lam ⊆ ({f Lam, f J, f k} : Finset (Fin n))ᶜ := by
      intro z hz
      obtain ⟨mz, hmz, rfl⟩ := mem_pre.mp hz
      simp only [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩
      · have := hinj mz (by omega) Lam (by omega) e; omega
      · have := hinj mz (by omega) J (by omega) e; omega
      · have := hinj mz (by omega) k (by omega) e; omega
    have hU := hf.2.1 Lam (by omega)
    rw [hU.2 c φ (hc.mono hsubK) (hφ.mono (pre_mono f (by omega))) (f mx)
      (mem_pre_of_lt f hmxL) (f my) (mem_pre_of_lt f hmyL)]
    exact fin4_eq _ _ _ _ _ hφab hφak hφbk p1 p2 p3 q1 q2 q3
  obtain ⟨cs, hcs⟩ : ∃ cs : Fin 4, ∀ x ∈ Pre f (k + 1),
      (G.Adj x (f Lam) ∧ G.Adj x (f J) ∧ G.Adj x (f k)) → c x = cs := by
    by_cases hE : ∃ x ∈ Pre f (k + 1), (G.Adj x (f Lam) ∧ G.Adj x (f J) ∧ G.Adj x (f k))
    · obtain ⟨x0, hx0, hx0U⟩ := hE
      exact ⟨c x0, fun x hx hxU => hmono x hx x0 hx0 hxU hx0U⟩
    · exact ⟨0, fun x hx hxU => (hE ⟨x, hx, hxU⟩).elim⟩
  obtain ⟨s1, s2, s3, s12, s13, s23⟩ := fin4_shift cs
  -- three vertices outside `X`, complete to `K`, of three new colours (Theorem 2.2(i))
  obtain ⟨v1, -, -, -, cv1, v1a, v1b, v1k⟩ := complete_witness G hnot6 hab haxr hbxr c hc (cs + 1)
  obtain ⟨v2, -, -, -, cv2, v2a, v2b, v2k⟩ := complete_witness G hnot6 hab haxr hbxr c hc (cs + 2)
  obtain ⟨v3, -, -, -, cv3, v3a, v3b, v3k⟩ := complete_witness G hnot6 hab haxr hbxr c hc (cs + 3)
  have hvX : ∀ v, c v ≠ cs → G.Adj v (f Lam) → G.Adj v (f J) → G.Adj v (f k) →
      v ∉ Pre f (k + 1) := fun v hcv h1 h2 h3 hv => hcv (hcs v hv ⟨h1, h2, h3⟩)
  have v1X := hvX v1 (by rw [cv1]; exact s1) v1a v1b v1k
  have v2X := hvX v2 (by rw [cv2]; exact s2) v2a v2b v2k
  have v3X := hvX v3 (by rw [cv3]; exact s3) v3a v3b v3k
  have d12 : v1 ≠ v2 := fun e => s12 (by rw [← cv1, ← cv2, e])
  have d13 : v1 ≠ v3 := fun e => s13 (by rw [← cv1, ← cv3, e])
  have d23 : v2 ≠ v3 := fun e => s23 (by rw [← cv2, ← cv3, e])
  have nadj : ∀ u w, G.Adj u (f Lam) → G.Adj u (f J) → G.Adj u (f k) → G.Adj w (f Lam) →
      G.Adj w (f J) → G.Adj w (f k) → ¬ G.Adj u w := by
    intro u w u1 u2 u3 w1 w2 w3 huw
    exact no_K5 G hcf5 (f Lam) (f J) (f k) u w hab haxr u1.symm w1.symm hbxr u2.symm w2.symm
      u3.symm w3.symm huw
  have n12 := nadj v1 v2 v1a v1b v1k v2a v2b v2k
  have n13 := nadj v1 v3 v1a v1b v1k v3a v3b v3k
  have n23 := nadj v2 v3 v2a v2b v2k v3a v3b v3k
  -- maximality of `R`: none of them extends the sequence, so `G - (X + uᵢ)` is bipartite
  have hext : ∀ u, u ∉ Pre f (k + 1) → G.Adj u (f Lam) → G.Adj u (f J) → G.Adj u (f k) →
      ¬ ColOn G (insert u (Pre f (k + 1))) 4 ∧ ColOn G (insert u (Pre f (k + 1)))ᶜ 2 := by
    intro u huX huA huB huK
    have hnu : ¬ UniqOn G (insert u (Pre f (k + 1))) := by
      intro hU
      exact hRmax _ (good_step G hf huX hU (fun _ => ⟨Lam, hL1, J, hJ1, huA, huB, hab⟩))
    have hnc : ¬ ColOn G (insert u (Pre f (k + 1))) 4 := fun hcol =>
      hnu (uniq_extend G (hf.2.1 (k + 1) le_rfl) (memX Lam hL1) (memX J hJ1)
        (memX k hk1) φ hφ hφab hφak hφbk huX huA huB huK hcol)
    refine ⟨hnc, ?_⟩
    rcases hns (insert u (Pre f (k + 1)))ᶜ with h | h
    · exact h
    · rw [compl_compl] at h; exact absurd h hnc
  obtain ⟨nc1, c1⟩ := hext v1 v1X v1a v1b v1k
  obtain ⟨nc2, c2⟩ := hext v2 v2X v2a v2b v2k
  obtain ⟨nc3, c3⟩ := hext v3 v3X v3a v3b v3k
  -- the odd-walk descent through `f k`
  have hWodd' : Odd W.length := by rw [hWlen]; exact hWodd
  obtain ⟨cc, hcc, w, Z, hZlen, hZodd, hZsup⟩ := descent G (Pre f (k + 1)) (f k) v1 v2 v3
    d12 d13 d23 n12 n13 n23 v1k.symm v2k.symm v3k.symm c1 c2 c3 W hWodd' hWsup
  obtain ⟨ccX, ccA, ccB, ccnc⟩ : cc ∉ Pre f (k + 1) ∧ G.Adj cc (f Lam) ∧ G.Adj cc (f J) ∧
      ¬ ColOn G (insert cc (Pre f (k + 1))) 4 := by
    rcases hcc with h | h | h <;> rw [h]
    · exact ⟨v1X, v1a, v1b, nc1⟩
    · exact ⟨v2X, v2a, v2b, nc2⟩
    · exact ⟨v3X, v3a, v3b, nc3⟩
  -- replace `f k` by `cc`: the new prefix is again uniquely `4`-colourable
  obtain ⟨col4, hc4a, hc4b, hc4k⟩ := fin4_avoid (φ (f Lam)) (φ (f J)) (φ (f k))
  obtain ⟨w4, hw4X, hccw4, hφw4⟩ := nbr_all_colors G ccX φ hφ ccnc col4
  have hw4k : w4 ∈ Pre f k := by
    obtain ⟨m, hm, rfl⟩ := mem_pre.mp hw4X
    have : m ≠ k := fun e => by rw [e] at hφw4; exact hc4k hφw4.symm
    exact mem_pre_of_lt f (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hm) this)
  have hccK : cc ∉ Pre f k := fun h => ccX (pre_mono f hkle h)
  have hZout : ∀ x ∈ Z.support, x ∈ (insert cc (Pre f k))ᶜ := by
    intro x hx
    simp only [Finset.mem_compl, Finset.mem_insert, not_or]
    rcases hZsup x hx with h | ⟨h1, h2⟩
    · rw [h]
      refine ⟨fun e => ccX (e ▸ memX k hk1), fun hk => ?_⟩
      obtain ⟨m, hm, hfm⟩ := mem_pre.mp hk
      have := hinj m (Nat.lt_succ_of_lt hm) k hk1 hfm
      exact Nat.lt_irrefl k (this ▸ hm)
    · exact ⟨h2, fun h => h1 (pre_mono f hkle h)⟩
  have hcolcc : ColOn G (insert cc (Pre f k)) 4 := by
    rcases hns (insert cc (Pre f k))ᶜ with h | h
    · exact absurd h (not_col2_of_odd G Z hZout hZodd)
    · rwa [compl_compl] at h
  have hUcc : UniqOn G (insert cc (Pre f k)) :=
    uniq_extend G (hf.2.1 k hkle) (mem_pre_of_lt f hL0)
      (mem_pre_of_lt f hJ0) hw4k φ (hφ.mono (pre_mono f hkle))
      hφab (by rw [hφw4]; exact Ne.symm hc4a) (by rw [hφw4]; exact Ne.symm hc4b) hccK ccA ccB
      hccw4 hcolcc
  have hgood : Good G (k + 1) (Function.update f k cc) :=
    good_step G (good_prefix G hf) hccK hUcc
      (fun _ => ⟨Lam, hL0, J, hJ0, ccA, ccB, hab⟩)
  apply hmin Z.length (lt_of_lt_of_eq hZlen hWlen) ⟨Function.update f k cc, hgood, w, Z, rfl, hZodd, ?_⟩
  rw [pre_update_succ]
  exact hZout

/-- **Stiebitz (1988), the `(3, 5)` case at `ω = 4`, ALL `n`**: every `6`-chromatic graph
(`¬ G.Colorable 6`) that contains a `K_4` but no `K_5` has vertex-disjoint `3`-chromatic and
`5`-chromatic induced subgraphs. -/
theorem tihany_3_5_omega4 (G : SimpleGraph (Fin n)) (hnot6 : ¬ G.Colorable 6)
    (hcf5 : G.CliqueFree 5) (Q : Finset (Fin n)) (hQcl : G.IsClique (Q : Set (Fin n)))
    (hQcard : Q.card = 4) :
    ∃ A B : Set (Fin n), Disjoint A B ∧
      ¬ (G.induce A).Colorable 2 ∧ ¬ (G.induce B).Colorable 4 := by
  by_contra hno
  push Not at hno
  have hns : ∀ S : Finset (Fin n), ColOn G S 2 ∨ ColOn G Sᶜ 4 := by
    intro S
    by_cases hS : ColOn G S 2
    · exact Or.inl hS
    · right
      have h1 : ¬ (G.induce (S : Set (Fin n))).Colorable 2 :=
        fun hc => hS (colOn_of_induce G (fun x hx => hx) (by norm_num) hc)
      have h2 := hno (S : Set (Fin n)) (S : Set (Fin n))ᶜ disjoint_compl_right h1
      exact colOn_of_induce G (fun x hx => by simpa using hx) (by norm_num) h2
  let e := Q.equivFin
  let q : Fin 4 → Fin n := fun i => (e.symm (Fin.cast hQcard.symm i)).1
  have hq : ∀ i j, i ≠ j → G.Adj (q i) (q j) := by
    intro i j hij
    apply hQcl (e.symm _).2 (e.symm _).2
    intro heq
    apply hij
    have h1 := e.symm.injective (Subtype.ext heq)
    have h2 := congrArg (Fin.cast hQcard) h1
    simpa using h2
  exact no_35_omega4 G hnot6 hcf5 q hq hns

end Erdos628Tihany35Omega4

namespace Erdos628Tihany35Complete

open SimpleGraph

/-- **Capstone (`erdos_lovasz_tihany_3_5`, Stiebitz 1988, ALL `n ∈ ℕ`)**: every `7`-chromatic-or-more
graph without `K_7` splits into vertex-disjoint `3`-chromatic and `5`-chromatic induced parts. -/
theorem erdos_lovasz_tihany_3_5 {n : ℕ} (G : SimpleGraph (Fin n))
    (hnot6 : ¬ G.Colorable 6) (hcf7 : G.CliqueFree 7) :
    ∃ A B : Set (Fin n), Disjoint A B ∧
      ¬ (G.induce A).Colorable 2 ∧ ¬ (G.induce B).Colorable 4 := by
  by_cases hcf6 : G.CliqueFree 6
  · by_cases hcf5 : G.CliqueFree 5
    · by_cases hcf4 : G.CliqueFree 4
      · by_cases hcf3 : G.CliqueFree 3
        · exact Erdos628Tihany3BTriangleFree.tihany_3_b_of_triangle_free (b := 5) (by omega) G
            hnot6 hcf3
        · unfold SimpleGraph.CliqueFree at hcf3
          push Not at hcf3
          obtain ⟨T, hTcl, hTcard⟩ := hcf3
          exact Erdos628TihanyGeneralABOmegaAB.tihany_general_ab_of_omega_eq_a (a := 3) (b := 5)
            (by omega) (by omega) G hnot6 hcf4 T hTcl hTcard
      · unfold SimpleGraph.CliqueFree at hcf4
        push Not at hcf4
        obtain ⟨Q, hQcl, hQcard⟩ := hcf4
        exact Erdos628Tihany35Omega4.tihany_3_5_omega4 G hnot6 hcf5 Q hQcl hQcard
    · unfold SimpleGraph.CliqueFree at hcf5
      push Not at hcf5
      obtain ⟨T, hTcl, hTcard⟩ := hcf5
      exact Erdos628TihanyGeneralABOmegaAB.tihany_general_ab_of_omega_eq_b (a := 3) (b := 5)
        (by omega) (by omega) G hnot6 hcf6 T hTcl hTcard
  · unfold SimpleGraph.CliqueFree at hcf6
    push Not at hcf6
    obtain ⟨Q, hQcl, hQcard⟩ := hcf6
    exact Erdos628Tihany3BClique.tihany_3_b_of_has_clique (b := 5) (by omega) G hnot6 hcf7 Q hQcl
      hQcard

end Erdos628Tihany35Complete
