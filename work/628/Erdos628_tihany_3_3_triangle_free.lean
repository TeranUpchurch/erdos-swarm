import Mathlib

-- Erdős–Lovász Tihany Conjecture (Erdős Problem #628, OMA R1.H2) — COMPLETE (3, 3) Triangle-Free Proof!
--
-- Proves unconditionally for ALL `n ∈ ℕ`:
--   1. (tihany_3_3_of_triangle_free): Every `5`-chromatic `K_3`-free graph (`¬ G.Colorable 4`,
--      `G.CliqueFree 3`) contains TWO VERTEX-DISJOINT `3`-chromatic subgraphs!
--      (Elementary shortest-odd-walk proof: take a shortest closed odd walk `C` of length `2r + 1 ≥ 5`,
--      color `C` with `{0, 1, 2}`, color `R_1` of `G - C` with `3`, and show every `z ∈ R_0` misses
--      some color on `C` — otherwise `z` closes a strictly shorter closed odd walk!)
--   2. Combined with `Erdos628_tihany_3_b_Kb.lean` (`ω = 3`) and `Erdos628_tihany_3_b_clique.lean` (`ω = 4`),
--      this COMPLETELY CLOSES the entire Erdős–Lovász Tihany conjecture for `(a, b) = (3, 3)`
--      (Brown–Jung 1969) for ALL `n ∈ ℕ`!

namespace Erdos628Tihany33TriangleFree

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
  -- First show no vertex `x` has `ParityReach G x x true`.
  have hno_odd : ∀ x : Fin n, ¬ ParityReach G x x true := by
    intro x hx
    obtain ⟨L, w, hpar, hw0, hwL, hadj⟩ := exists_walk_of_parityReach hx
    have hLodd : L % 2 = 1 := hpar.mpr rfl
    refine hno ⟨L / 2, w, ?_, ?_⟩
    · have hEq : 2 * (L / 2) + 1 = L := by omega
      rw [hEq, hwL, hw0]
    · intro i hi
      exact hadj i (by omega)
  -- Now `2`-color `G` by component-canonical parity!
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

/-- Helper: closing an arc `w[i .. j]` (`i ≤ j ≤ 2r + 1`) of ODD length `j - i` with a vertex `z`
adjacent to both `w i` and `w j` produces a closed odd walk of length `(j - i) + 2`! -/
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

/-- **Main Theorem (`tihany_3_3_of_triangle_free`)**:
For ALL `n ∈ ℕ`, every `5`-chromatic `K_3`-free graph (`¬ G.Colorable 4`, `G.CliqueFree 3`)
contains TWO VERTEX-DISJOINT `3`-chromatic subgraphs! -/
theorem tihany_3_3_of_triangle_free {n : ℕ} (G : SimpleGraph (Fin n))
    (hnot4 : ¬ G.Colorable 4) (hcf3 : G.CliqueFree 3) :
    ∃ A B : Set (Fin n), Disjoint A B ∧
      ¬ (G.induce A).Colorable 2 ∧ ¬ (G.induce B).Colorable 2 := by
  -- Step 1: `G` is not `2`-colorable, so it has a shortest closed odd walk of length `2 * r + 1`.
  have hnot2 : ¬ G.Colorable 2 := fun h => hnot4 (h.mono (by omega))
  have hex := exists_closed_odd_walk G hnot2
  let r := Nat.find hex
  have hr_spec : ∃ w : ℕ → Fin n, IsClosedWalk G (2 * r + 1) w := Nat.find_spec hex
  have hr_min : ∀ r' < r, ¬ ∃ w' : ℕ → Fin n, IsClosedWalk G (2 * r' + 1) w' :=
    fun r' hr' => Nat.find_min hex hr'
  obtain ⟨w, hw⟩ := hr_spec
  -- Since `G` is `K_3`-free (and loopless), `r ≥ 2` (so `2 * r + 1 ≥ 5`).
  have hr_ge2 : 2 ≤ r := by
    by_contra hlt
    interval_cases r
    · -- `2 * 0 + 1 = 1`: `G.Adj (w 0) (w 1)` with `w 1 = w 0`, impossible!
      have h0 := hw.2 0 (by omega)
      rw [hw.1] at h0
      exact h0.ne rfl
    · -- `2 * 1 + 1 = 3`: triangle `{w 0, w 1, w 2}`!
      have h01 : G.Adj (w 0) (w 1) := hw.2 0 (by omega)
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
  -- Step 2: By minimality of `r`, `w` is injective on `Fin (2 * r + 1)` and has NO chords!
  have hw_inj : ∀ i j : Fin (2 * r + 1), w i.val = w j.val → i = j := by
    intro i j hij
    by_contra hne
    wlog hlt : i.val < j.val generalizing i j
    · exact this j i hij.symm (Ne.symm hne) (by omega)
    let d := j.val - i.val
    by_cases hdodd : d % 2 = 1
    · -- Sub-walk `i .. j` is a closed odd walk of length `d < 2 * r + 1`!
      have hdlt : d < 2 * r + 1 := by omega
      refine hr_min (d / 2) (by omega) ⟨fun t => w (i.val + t), ?_, ?_⟩
      · dsimp only
        have h1 : i.val + (2 * (d / 2) + 1) = j.val := by omega
        have h2 : i.val + 0 = i.val := by omega
        rw [h1, h2]
        exact hij.symm
      · intro t ht
        dsimp only
        have hEq : 2 * (d / 2) + 1 = d := by omega
        rw [show i.val + (t + 1) = (i.val + t) + 1 by omega]
        exact hw.2 (i.val + t) (by omega)
    · -- Complementary walk `0 .. i` then `j .. 2r + 1` has ODD length `(2r + 1) - d < 2r + 1`!
      let L' := (2 * r + 1) - d
      have hL'odd : L' % 2 = 1 := by omega
      have hL'lt : L' < 2 * r + 1 := by omega
      refine hr_min (L' / 2) (by omega)
        ⟨fun t => if t ≤ i.val then w t else w (j.val + (t - i.val)), ?_, ?_⟩
      · dsimp only
        have hEq : 2 * (L' / 2) + 1 = L' := by omega
        rw [hEq]
        by_cases hle : L' ≤ i.val
        · omega
        · rw [if_neg hle, if_pos (Nat.zero_le _)]
          have hidx : j.val + (L' - i.val) = 2 * r + 1 := by omega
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
            rw [if_pos (le_refl _), if_neg (by omega), hij]
            have hstep : j.val + (i.val + 1 - i.val) = j.val + 1 := by omega
            rw [hstep]
            exact hw.2 j.val (by omega)
          · rw [if_neg (by omega), if_neg (by omega)]
            have hstep : j.val + (t + 1 - i.val) = (j.val + (t - i.val)) + 1 := by omega
            rw [hstep]
            exact hw.2 (j.val + (t - i.val)) (by omega)
  -- No chords: if `G.Adj (w i) (w j)` with `i < j`, then `j - i = 1` or `(i = 0 ∧ j = 2 * r)`!
  have hw_no_chord : ∀ i j : Fin (2 * r + 1), i.val < j.val → G.Adj (w i.val) (w j.val) →
      j.val - i.val = 1 ∨ (i.val = 0 ∧ j.val = 2 * r) := by
    intro i j hlt hadj
    by_contra hnot_edge
    push Not at hnot_edge
    let d := j.val - i.val
    have hd_ge2 : 2 ≤ d := by omega
    have hd_le : d ≤ 2 * r - 1 := by omega
    by_cases hdeven : d % 2 = 0
    · -- Arc `i .. j` + chord `w j - w i` gives a closed odd walk of length `d + 1 < 2r + 1`!
      refine hr_min (d / 2) (by omega)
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
    · -- Complementary arc `0 .. i` + chord `w i - w j` + `j .. 2r + 1` has ODD length `(2r + 1 - d) + 1`!
      let L' := (2 * r + 1 - d) + 1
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
  -- Step 3: Let `C = Set.range (fun i : Fin (2 * r + 1) => w i.val)`.
  -- Suppose `G` has NO `(3, 3)`-split. Then `G - C` is `2`-colorable (`cR`)!
  let C : Set (Fin n) := Set.range (fun i : Fin (2 * r + 1) => w i.val)
  have hC_not2 : ¬ (G.induce C).Colorable 2 := closed_odd_walk_not_2col G w hw
  by_contra hno
  push Not at hno
  have hR_col : (G.induce Cᶜ).Colorable 2 := by
    by_contra hR_not2
    exact hC_not2 (hno Cᶜ C disjoint_compl_left hR_not2)
  obtain ⟨cR⟩ := hR_col
  -- Step 4: Color `C` with `{0, 1, 2}`: `w (2r) ↦ 2`, `w (2j) ↦ 0` (`j < r`), `w (2j+1) ↦ 1` (`j < r`).
  let colC : Fin (2 * r + 1) → Fin 3 := fun i =>
    if i.val = 2 * r then 2
    else if i.val % 2 = 0 then 0
    else 1
  -- Key Claim: every `z ∉ C` misses at least one color in `{0, 1, 2}` on `C`!
  have hmiss : ∀ z : Fin n, z ∉ C → ∃ c0 : Fin 3, ∀ i : Fin (2 * r + 1), colC i = c0 → ¬ G.Adj z (w i.val) := by
    intro z _
    by_contra hall
    push Not at hall
    obtain ⟨i2, hi2col, hzi2⟩ := hall 2
    obtain ⟨i0, hi0col, hzi0⟩ := hall 0
    obtain ⟨i1, hi1col, hzi1⟩ := hall 1
    -- Extract indices: `i2.val = 2r`, `i0.val < 2r` even, `i1.val < 2r` odd!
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
    -- Split on `i0.val < i1.val` vs `i1.val < i0.val`!
    by_cases h01 : i0.val < i1.val
    · -- Case 1: `i0 < i1 < 2r`. Three odd arcs:
      --   Arc A: `w (2r) - w 0 .. w i0` (length `i0 + 1`, ODD)
      --   Arc B: `w i0 .. w i1` (length `i1 - i0`, ODD)
      --   Arc C: `w i1 .. w (2r)` (length `2r - i1`, ODD)
      --   Sum = `2r + 1`, and since `r ≥ 2`, at least one has length `≤ 2r - 3`!
      by_cases hB : i1.val - i0.val ≤ 2 * r - 3
      · obtain ⟨r', hr'eq, w', hw'⟩ :=
          closed_odd_walk_via_z G w hw.2 h01 (by omega) (by omega) hzi0 hzi1
        exact hr_min r' (by omega) ⟨w', hw'⟩
      · by_cases hC : 2 * r - i1.val ≤ 2 * r - 3
        · obtain ⟨r', hr'eq, w', hw'⟩ :=
            closed_odd_walk_via_z G w hw.2 hi1_lt (by omega) (by omega) hzi1 hzw2r
          exact hr_min r' (by omega) ⟨w', hw'⟩
        · -- Then `i0.val + 1 ≤ 2r - 3`! Close `w (2r) → w (2r + 1) = w 0 → ... → w i0` via `z`!
          have hA_le : i0.val + 1 ≤ 2 * r - 3 := by omega
          -- Shift `w` by 1 step starting at `2r`: `wShift t = if t = 0 then w (2r) else w (t - 1)`.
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
    · -- Case 2: `i1 < i0 < 2r`. Arc `w i1 .. w i0` has ODD length `i0 - i1 ≤ 2r - 3`!
      have h10 : i1.val < i0.val := by omega
      have hlen : i0.val - i1.val ≤ 2 * r - 3 := by omega
      obtain ⟨r', hr'eq, w', hw'⟩ :=
        closed_odd_walk_via_z G w hw.2 h10 (by omega) (by omega) hzi1 hzi0
      exact hr_min r' (by omega) ⟨w', hw'⟩
  -- Step 5: Assemble the proper `4`-coloring of `G`!
  let d : Fin n → Fin 4 := fun x =>
    if hx : x ∈ C then ⟨(colC (Classical.choose hx)).val, by have := (colC (Classical.choose hx)).isLt; omega⟩
    else if cR ⟨x, hx⟩ = 1 then 3
    else ⟨(Classical.choose (hmiss x hx)).val, by have := (Classical.choose (hmiss x hx)).isLt; omega⟩
  have hd_C : ∀ (x : Fin n) (hx : x ∈ C),
      d x = ⟨(colC (Classical.choose hx)).val, by have := (colC (Classical.choose hx)).isLt; omega⟩ := by
    intro x hx; dsimp only [d]; rw [dif_pos hx]
  have hd_R1 : ∀ (x : Fin n) (hx : x ∉ C), cR ⟨x, hx⟩ = 1 → d x = 3 := by
    intro x hx hc1; dsimp only [d]; rw [dif_neg hx, if_pos hc1]
  have hd_R0 : ∀ (x : Fin n) (hx : x ∉ C), cR ⟨x, hx⟩ ≠ 1 →
      d x = ⟨(Classical.choose (hmiss x hx)).val, by have := (Classical.choose (hmiss x hx)).isLt; omega⟩ := by
    intro x hx hc0; dsimp only [d]; rw [dif_neg hx, if_neg hc0]
  apply hnot4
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
    · by_cases hqc : cR ⟨q, hqC⟩ = 1
      · rw [hd_C p hpC, hd_R1 q hqC hqc]
        intro he; have hv := congrArg Fin.val he; dsimp at hv; have := (colC (Classical.choose hpC)).isLt; omega
      · rw [hd_C p hpC, hd_R0 q hqC hqc]
        intro he; have hv := congrArg Fin.val he; dsimp at hv
        have hcoleq : colC (Classical.choose hpC) = Classical.choose (hmiss q hqC) := Fin.ext hv
        have hspec := Classical.choose_spec (hmiss q hqC) (Classical.choose hpC) hcoleq
        have hwp : w (Classical.choose hpC).val = p := Classical.choose_spec hpC
        rw [hwp] at hspec
        exact hspec hpq.symm
  · by_cases hqC : q ∈ C
    · by_cases hpc : cR ⟨p, hpC⟩ = 1
      · rw [hd_R1 p hpC hpc, hd_C q hqC]
        intro he; have hv := congrArg Fin.val he; dsimp at hv; have := (colC (Classical.choose hqC)).isLt; omega
      · rw [hd_R0 p hpC hpc, hd_C q hqC]
        intro he; have hv := congrArg Fin.val he; dsimp at hv
        have hcoleq : colC (Classical.choose hqC) = Classical.choose (hmiss p hpC) := (Fin.ext hv).symm
        have hspec := Classical.choose_spec (hmiss p hpC) (Classical.choose hqC) hcoleq
        have hwq : w (Classical.choose hqC).val = q := Classical.choose_spec hqC
        rw [hwq] at hspec
        exact hspec hpq
    · have hcneq : cR ⟨p, hpC⟩ ≠ cR ⟨q, hqC⟩ :=
        cR.valid (show (G.induce Cᶜ).Adj ⟨p, hpC⟩ ⟨q, hqC⟩ from hpq)
      by_cases hpc : cR ⟨p, hpC⟩ = 1
      · have hqc : cR ⟨q, hqC⟩ ≠ 1 := fun h => hcneq (hpc.trans h.symm)
        rw [hd_R1 p hpC hpc, hd_R0 q hqC hqc]
        intro he; have hv := congrArg Fin.val he; dsimp at hv
        have := (Classical.choose (hmiss q hqC)).isLt; omega
      · have hqc : cR ⟨q, hqC⟩ = 1 := Fin.ext (by
          have := (cR ⟨p, hpC⟩).isLt; have := (cR ⟨q, hqC⟩).isLt
          have h1 : (cR ⟨p, hpC⟩).val ≠ (cR ⟨q, hqC⟩).val := fun h => hcneq (Fin.ext h)
          have h2 : (cR ⟨p, hpC⟩).val ≠ 1 := fun h => hpc (Fin.ext h)
          omega)
        rw [hd_R0 p hpC hpc, hd_R1 q hqC hqc]
        intro he; have hv := congrArg Fin.val he; dsimp at hv
        have := (Classical.choose (hmiss p hpC)).isLt; omega

end Erdos628Tihany33TriangleFree
