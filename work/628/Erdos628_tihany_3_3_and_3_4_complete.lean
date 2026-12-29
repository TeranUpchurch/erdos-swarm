import Mathlib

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
