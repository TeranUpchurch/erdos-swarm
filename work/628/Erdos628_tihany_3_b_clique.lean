import Mathlib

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
