import Mathlib

/-!
# Erdős Problem #628 — `K_4`-Free `k = 6` Double-Critical: Exact `4`-Regularity at `deg = 11`

Proves a **sharp rigidity theorem** for the tight boundary `deg(u) = 11` (`δ(G) ≥ 11`,
from `Erdos628_dc_K4_free_no_C5_blowup_delta_2k.lean`) of the open `K_4`-free `6`-chromatic
double-critical frontier:

1. **`tf_11_3col_delta4_nodom_is_4_4_3_and_4regular`** (Pure graph theory, zero extra axioms!):
   EVERY triangle-free, non-bipartite, `3`-colorable graph `H` on `Fin 11` with `δ(H) ≥ 4`
   and no false-twin domination (`∀ x ≠ y, ¬ H.Adj x y → ∃ z, H.Adj x z ∧ ¬ H.Adj y z`)
   is **4-regular** (every vertex has degree **EXACTLY `4`**!), with unique color-class sizes
   `(4, 4, 3)` — matching the unique extremal graph `And(4) = C(11, {1, 4, 7, 10})`!

(Immediate next corollary: combining this with `δ(G) ≥ 11` and `3`-colorability of `G[N(u)]`
gives `|N(v) ∩ B(u)| ≥ 6` for every `v ∈ N(u)`, hence `n ≥ 18` at `deg(u) = 11`.)

Pure-math, standard Lean 4 axioms only.
-/

open SimpleGraph Finset
open scoped Classical

namespace Erdos628K4FreeK6Deg11

/-- Helper: if `x ≠ y` are non-adjacent in a graph with no false-twin domination, `x` has a
neighbor not adjacent to `y`. -/
private lemma exists_diff_nbr {m : ℕ} (H : SimpleGraph (Fin m))
    (hnodom : ∀ x y : Fin m, x ≠ y → ¬ H.Adj x y → ∃ z : Fin m, H.Adj x z ∧ ¬ H.Adj y z)
    {x y : Fin m} (hxy : x ≠ y) (hnadj : ¬ H.Adj x y) (S : Finset (Fin m))
    (hxS : ∀ z : Fin m, H.Adj x z → z ∈ S) (hyS : ∀ z ∈ S, H.Adj y z) : False := by
  obtain ⟨z, hxz, hnyz⟩ := hnodom x y hxy hnadj
  exact hnyz (hyS z (hxS z hxz))

/-- Helper: if `S` has `≥ 2` distinct vertices all inside `P` (independent) whose neighborhood
equals `T` (both `⊆ T` and `⊇ T`), contradict `hnodom`. -/
private lemma no_two_forced_equal_nbr {m : ℕ} (H : SimpleGraph (Fin m))
    (hnodom : ∀ x y : Fin m, x ≠ y → ¬ H.Adj x y → ∃ z : Fin m, H.Adj x z ∧ ¬ H.Adj y z)
    (P A T : Finset (Fin m)) (hind : ∀ x ∈ P, ∀ y ∈ P, ¬ H.Adj x y)
    (hAP : A ⊆ P) (hA2 : 2 ≤ A.card)
    (hsub : ∀ x ∈ A, ∀ z : Fin m, H.Adj x z → z ∈ T)
    (hsup : ∀ x ∈ A, ∀ z ∈ T, H.Adj x z) : False := by
  obtain ⟨x, hxA, y, hyA, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < A.card)
  exact exists_diff_nbr H hnodom hxy (hind x (hAP hxA) y (hAP hyA)) T (hsub x hxA) (hsup y hyA)

/-- Helper: if `deg(x) ≥ 4` and `N(x) ⊆ T` with `|T| ≤ 4`, then `|T| = 4` and `x` hits ALL of `T`. -/
private lemma forced_all_of_le4 {m : ℕ} (H : SimpleGraph (Fin m))
    (hdelta : ∀ x : Fin m, 4 ≤ (Finset.univ.filter (fun w : Fin m => H.Adj x w)).card)
    {x : Fin m} {T : Finset (Fin m)} (hT : T.card ≤ 4)
    (hsub : ∀ z : Fin m, H.Adj x z → z ∈ T) :
    ∀ z ∈ T, H.Adj x z := by
  have hSsub : Finset.univ.filter (fun w : Fin m => H.Adj x w) ⊆ T :=
    fun w hw => hsub w (Finset.mem_filter.mp hw).2
  have hcard_ge := hdelta x
  have heq : Finset.univ.filter (fun w : Fin m => H.Adj x w) = T :=
    Finset.eq_of_subset_of_card_le hSsub (by omega)
  intro z hz; rw [← heq] at hz; exact (Finset.mem_filter.mp hz).2

/-- Helper: if `x ∈ A` is forced into `T` with `|T| ≤ 3`, contradiction with `δ ≥ 4`! -/
private lemma absurd_of_sub_le3 {m : ℕ} (H : SimpleGraph (Fin m))
    (hdelta : ∀ x : Fin m, 4 ≤ (Finset.univ.filter (fun w : Fin m => H.Adj x w)).card)
    {x : Fin m} {T : Finset (Fin m)} (hT : T.card ≤ 3)
    (hsub : ∀ z : Fin m, H.Adj x z → z ∈ T) : False := by
  have hle := Finset.card_le_card (show Finset.univ.filter (fun w : Fin m => H.Adj x w) ⊆ T from
    fun w hw => hsub w (Finset.mem_filter.mp hw).2)
  have hge := hdelta x; omega

/-- Helper: for any `3`-partition `A, B, C` (pairwise disjoint, independent, covering `Fin 11`),
no pair of parts has `0` edges between them (else `H` is `2`-colorable). -/
private lemma has_edge_between_parts (H : SimpleGraph (Fin 11)) (hnotbip : ¬ H.Colorable 2)
    (A B C : Finset (Fin 11))
    (hcov : ∀ x : Fin 11, x ∈ A ∨ x ∈ B ∨ x ∈ C)
    (hA : ∀ x ∈ A, ∀ y ∈ A, ¬ H.Adj x y)
    (hB : ∀ x ∈ B, ∀ y ∈ B, ¬ H.Adj x y)
    (hC : ∀ x ∈ C, ∀ y ∈ C, ¬ H.Adj x y) :
    ∃ y ∈ B, ∃ z ∈ C, H.Adj y z := by
  by_contra hno; push Not at hno; apply hnotbip
  refine ⟨Coloring.mk (fun x => if x ∈ A then ⟨0, by omega⟩ else ⟨1, by omega⟩) ?_⟩
  intro x y hxy heq
  by_cases hxA : x ∈ A <;> by_cases hyA : y ∈ A
  · exact hA x hxA y hyA hxy
  · rw [if_pos hxA, if_neg hyA] at heq; simp at heq
  · rw [if_neg hxA, if_pos hyA] at heq; simp at heq
  · have hxBC : x ∈ B ∨ x ∈ C := by rcases hcov x with h | h | h; exact absurd h hxA; exact Or.inl h; exact Or.inr h
    have hyBC : y ∈ B ∨ y ∈ C := by rcases hcov y with h | h | h; exact absurd h hyA; exact Or.inl h; exact Or.inr h
    rcases hxBC with hxB | hxC <;> rcases hyBC with hyB | hyC
    · exact hB x hxB y hyB hxy
    · exact hno x hxB y hyC hxy
    · exact hno y hyB x hxC hxy.symm
    · exact hC x hxC y hyC hxy

/-- Helper: given `v ∈ C`, define `NA v = A.filter (H.Adj v ·)` and `NB v = B.filter (H.Adj v ·)`.
Every `a ∈ NA v` has `N(a) ⊆ (B \ NB v) ∪ C`, and every `b ∈ NB v` has `N(b) ⊆ (A \ NA v) ∪ C`. -/
private lemma nbr_sub_compl_union (H : SimpleGraph (Fin 11))
    (htf : ∀ x y z : Fin 11, H.Adj x y → H.Adj x z → H.Adj y z → False)
    (A B C : Finset (Fin 11))
    (hcov : ∀ x : Fin 11, x ∈ A ∨ x ∈ B ∨ x ∈ C)
    (hA : ∀ x ∈ A, ∀ y ∈ A, ¬ H.Adj x y)
    {v a : Fin 11} (ha : a ∈ A) (hva : H.Adj v a) :
    ∀ z : Fin 11, H.Adj a z → z ∈ (B \ B.filter (H.Adj v)) ∪ C := fun z haz => by
  rcases hcov z with hzA | hzB | hzC
  · exact (hA a ha z hzA haz).elim
  · exact Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨hzB, fun h =>
      htf v a z hva (Finset.mem_filter.mp h).2 haz⟩))
  · exact Finset.mem_union.mpr (Or.inr hzC)

private lemma filter_sdiff_card (H : SimpleGraph (Fin 11)) (S : Finset (Fin 11)) (v : Fin 11) :
    (S \ S.filter (H.Adj v)).card = S.card - (S.filter (H.Adj v)).card :=
  Finset.card_sdiff_of_subset (Finset.filter_subset _ _)

/-- **Core classification for any `3`-partition with `|A| ≥ |B| ≥ |C|` and `|A| + |B| + |C| = 11`**:
forces `|A| = 4, |B| = 4, |C| = 3` AND every vertex of `C` has degree EXACTLY `4`! -/
private lemma part_4_4_3_and_C_deg4 (H : SimpleGraph (Fin 11))
    (htf : ∀ x y z : Fin 11, H.Adj x y → H.Adj x z → H.Adj y z → False)
    (hnotbip : ¬ H.Colorable 2)
    (hdelta : ∀ x : Fin 11, 4 ≤ (Finset.univ.filter (fun w : Fin 11 => H.Adj x w)).card)
    (hnodom : ∀ x y : Fin 11, x ≠ y → ¬ H.Adj x y → ∃ z : Fin 11, H.Adj x z ∧ ¬ H.Adj y z)
    (A B C : Finset (Fin 11))
    (hcov : ∀ x : Fin 11, x ∈ A ∨ x ∈ B ∨ x ∈ C)
    (hA : ∀ x ∈ A, ∀ y ∈ A, ¬ H.Adj x y)
    (hB : ∀ x ∈ B, ∀ y ∈ B, ¬ H.Adj x y)
    (hC : ∀ x ∈ C, ∀ y ∈ C, ¬ H.Adj x y)
    (hdAB : Disjoint A B) (hdAC : Disjoint A C) (hdBC : Disjoint B C)
    (hsum : A.card + B.card + C.card = 11)
    (hAB : B.card ≤ A.card) (hBC : C.card ≤ B.card) :
    A.card = 4 ∧ B.card = 4 ∧ C.card = 3 ∧
    ∀ c ∈ C, (Finset.univ.filter (fun w : Fin 11 => H.Adj c w)).card = 4 := by
  have hdelta' : ∀ x : Fin 11, 4 ≤ (Finset.univ.filter (H.Adj x)).card :=
    fun x => by convert hdelta x
  -- Helper: `deg(c) = (A.filter (H.Adj c)).card + (B.filter (H.Adj c)).card` for `c ∈ C`.
  have hdegC : ∀ c ∈ C,
      (Finset.univ.filter (fun w : Fin 11 => H.Adj c w)).card =
        (A.filter (H.Adj c)).card + (B.filter (H.Adj c)).card := fun c hc => by
    have heq : Finset.univ.filter (fun w : Fin 11 => H.Adj c w) =
        A.filter (H.Adj c) ∪ B.filter (H.Adj c) := by
      ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      constructor
      · intro hcw; rcases hcov w with h | h | h
        · exact Or.inl ⟨h, hcw⟩
        · exact Or.inr ⟨h, hcw⟩
        · exact (hC c hc w h hcw).elim
      · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
    rw [heq, Finset.card_union_of_disjoint (hdAB.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
  -- Helper: `|A| ≤ 7` (from `δ ≥ 4` on `A`).
  have hA_le7 : A.card ≤ 7 := by
    by_contra hgt
    have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨a, haA⟩ := hAne
    have hsub : Finset.univ.filter (fun w : Fin 11 => H.Adj a w) ⊆ B ∪ C := fun w hw => by
      rcases hcov w with h | h | h
      · exact (hA a haA w h (Finset.mem_filter.mp hw).2).elim
      · exact Finset.mem_union.mpr (Or.inl h)
      · exact Finset.mem_union.mpr (Or.inr h)
    have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le B C)
    have hge := hdelta a; omega
  -- Helper: `|C| ≥ 1` (else bipartite).
  have hC_ge1 : 1 ≤ C.card := by
    obtain ⟨_, _, z, hzC, _⟩ := has_edge_between_parts H hnotbip A B C hcov hA hB hC
    exact Finset.card_pos.mpr ⟨z, hzC⟩
  -- Helper: `|A| = 7, |B| = 2, |C| = 2` ⇒ bipartite!
  have hno_722 : ¬ (A.card = 7 ∧ B.card = 2 ∧ C.card = 2) := by
    rintro ⟨hAc, hBc, hCc⟩
    obtain ⟨b, hbB, c, hcC, hbc⟩ := has_edge_between_parts H hnotbip A B C hcov hA hB hC
    have hsub : ∀ a ∈ A, ∀ z : Fin 11, H.Adj a z → z ∈ B ∪ C := fun a ha z haz => by
      rcases hcov z with h | h | h
      · exact (hA a ha z h haz).elim
      · exact Finset.mem_union.mpr (Or.inl h)
      · exact Finset.mem_union.mpr (Or.inr h)
    have hall : ∀ a ∈ A, ∀ z ∈ B ∪ C, H.Adj a z := fun a ha =>
      forced_all_of_le4 H hdelta ((Finset.card_union_le B C).trans (by omega)) (hsub a ha)
    obtain ⟨a, haA⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
    exact htf a b c (hall a haA b (Finset.mem_union.mpr (Or.inl hbB)))
      (hall a haA c (Finset.mem_union.mpr (Or.inr hcC))) hbc
  -- Helper: `|A| = 6, |B| = 3, |C| = 2` ⇒ bipartite!
  have hno_632 : ¬ (A.card = 6 ∧ B.card = 3 ∧ C.card = 2) := by
    rintro ⟨hAc, hBc, hCc⟩
    obtain ⟨b, hbB, c, hcC, hbc⟩ := has_edge_between_parts H hnotbip A B C hcov hA hB hC
    have hmiss : ∀ a ∈ A, (¬ H.Adj a b ∨ ¬ H.Adj a c) := fun a _ => by
      by_contra hboth; push Not at hboth; exact htf a b c hboth.1 hboth.2 hbc
    have hA_sub : A ⊆ ((B ∪ C).filter (fun _ => True)) → True := fun _ => trivial
    -- Every `a ∈ A` misses at most 1 of `B ∪ C` (`|B ∪ C| = 5`, `δ ≥ 4`), so `a` hits ALL of `B \ {b}`?
    -- Actually `b` misses `N(c) ∩ A`, and `c` misses `N(b) ∩ A`! Since `b ∪ c` covers all of `A`?
    -- No: each `a ∈ A` misses `b` OR `c`, so `|A \ N(b)| + |A \ N(c)| ≥ |A| = 6`!
    -- Thus `|N(b) ∩ A| + |N(c) ∩ A| ≤ 6`!
    -- Since `b ∈ B`, `deg(b) ≤ |N(b) ∩ A| + |C| = |N(b) ∩ A| + 2`, so `|N(b) ∩ A| ≥ 2`!
    -- Since `c ∈ C`, `deg(c) ≤ |N(c) ∩ A| + |B| = |N(c) ∩ A| + 3`, so `|N(c) ∩ A| ≥ 1`!
    -- Actually if `a ∈ A` misses `b`, then `a` MUST hit `c` AND ALL of `(B \ {b}) ∪ (C \ {c})`!
    -- In particular, `|A \ N(b)| ≥ 1` and every `a ∈ A \ N(b)` hits `c`, wait:
    -- `deg(b) + deg(c)`? Count `(a, w)` non-edges between `A` and `{b, c}`: each `a ∈ A` has
    -- `≥ 1` non-edge to `{b, c}`, AND `a` hits `≥ 4` of `B ∪ C` (size 5), so `a` has `≤ 1` non-edge
    -- to `B ∪ C`! So `a` is COMPLETE to `(B ∪ C) \ {b, c}` (size 3)!!
    -- Since `|B \ {b}| = 2` and `|C \ {c}| = 1`, let `c'` be the other vertex of `C` and `b₁, b₂ ∈ B \ {b}`!
    -- Then `a ∈ A` hits `c'`, `b₁`, AND `b₂` — forcing `c' ≁ b₁` and `c' ≁ b₂`!
    -- Thus `c'` only hits `A` (`deg(c') ≤ 6`), and `b₁, b₂` only hit `A ∪ {c}` (`N(b₁) = N(b₂) = A ∪ {c}`,
    -- wait `a` misses `b` OR `c`, so `a ∈ N(b₁) ∩ N(b₂)` is ALL of `A` -> FALSE TWINS `b₁, b₂`!!)!
    let BC2 := (B ∪ C).erase b |>.erase c
    have hBC2_eq : BC2.card = 3 := by
      have hBC_card : (B ∪ C).card = 5 := by rw [Finset.card_union_of_disjoint hdBC, hBc, hCc]
      have hb_in : b ∈ B ∪ C := Finset.mem_union.mpr (Or.inl hbB)
      have hc_in : c ∈ (B ∪ C).erase b := Finset.mem_erase.mpr ⟨hbc.ne.symm, Finset.mem_union.mpr (Or.inr hcC)⟩
      dsimp only [BC2]; rw [Finset.card_erase_of_mem hc_in, Finset.card_erase_of_mem hb_in, hBC_card]
    have hall_BC2 : ∀ a ∈ A, ∀ w ∈ BC2, H.Adj a w := fun a ha w hw => by
      by_contra hnaw
      have hT_sub : ∀ z : Fin 11, H.Adj a z → z ∈ (B ∪ C).erase w := fun z haz => by
        refine Finset.mem_erase.mpr ⟨fun h => hnaw (h ▸ haz), ?_⟩
        rcases hcov z with h | h | h
        · exact (hA a ha z h haz).elim
        · exact Finset.mem_union.mpr (Or.inl h)
        · exact Finset.mem_union.mpr (Or.inr h)
      have hw_in : w ∈ B ∪ C := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hw)
      have hT4 : ((B ∪ C).erase w).card = 4 := by
        rw [Finset.card_erase_of_mem hw_in, Finset.card_union_of_disjoint hdBC, hBc, hCc]
      have hfull := forced_all_of_le4 H hdelta (by omega) hT_sub
      have hwb : w ≠ b := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hw)).1
      have hwc : w ≠ c := (Finset.mem_erase.mp hw).1
      have h1 := hfull b (Finset.mem_erase.mpr ⟨hwb.symm, Finset.mem_union.mpr (Or.inl hbB)⟩)
      have h2 := hfull c (Finset.mem_erase.mpr ⟨hwc.symm, Finset.mem_union.mpr (Or.inr hcC)⟩)
      exact htf a b c h1 h2 hbc
    -- Pick `b₁, b₂ ∈ B.erase b` (card = 2) and `c' ∈ C.erase c` (card = 1)!
    obtain ⟨b₁, hb₁, b₂, hb₂, hb12⟩ := Finset.one_lt_card.mp
      (show 1 < (B.erase b).card by rw [Finset.card_erase_of_mem hbB, hBc]; omega)
    obtain ⟨c', hc'⟩ := Finset.card_pos.mp
      (show 0 < (C.erase c).card by rw [Finset.card_erase_of_mem hcC, hCc]; omega)
    have hno_bc' : ∀ bi ∈ B.erase b, ¬ H.Adj bi c' := fun bi hbi h => by
      obtain ⟨a, haA⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
      have hbi_in : bi ∈ BC2 := Finset.mem_erase.mpr
        ⟨fun heq => Finset.disjoint_left.mp hdBC (Finset.mem_of_mem_erase hbi) (heq ▸ hcC),
         Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hbi).1, Finset.mem_union.mpr (Or.inl (Finset.mem_of_mem_erase hbi))⟩⟩
      have hc'_in : c' ∈ BC2 := Finset.mem_erase.mpr
        ⟨(Finset.mem_erase.mp hc').1,
         Finset.mem_erase.mpr ⟨fun heq => Finset.disjoint_left.mp hdBC (heq ▸ hbB) (Finset.mem_of_mem_erase hc'),
           Finset.mem_union.mpr (Or.inr (Finset.mem_of_mem_erase hc'))⟩⟩
      exact htf a bi c' (hall_BC2 a haA bi hbi_in) (hall_BC2 a haA c' hc'_in) h
    -- Wait: `b₁` has `N(b₁) ⊆ A ∪ {c}` and `b₂` has `N(b₂) ⊆ A ∪ {c}`, AND both hit ALL of `A`!
    -- So `b₁, b₂` are false twins unless one hits `c` and the other misses `c`!
    -- If `b₁` misses `c` and `b₂` hits `c`: then `b₂` hits ALL of `A` AND `c`, so `c` misses ALL of `A`,
    -- giving `deg(c) ≤ |B| = 3 < 4`!! CONTRADICTION!
    have hno_bc : ∀ bi ∈ B.erase b, ¬ H.Adj bi c := fun bi hbi hbic => by
      have hbi_in : bi ∈ BC2 := Finset.mem_erase.mpr
        ⟨fun heq => Finset.disjoint_left.mp hdBC (Finset.mem_of_mem_erase hbi) (heq ▸ hcC),
         Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hbi).1, Finset.mem_union.mpr (Or.inl (Finset.mem_of_mem_erase hbi))⟩⟩
      exact absurd_of_sub_le3 H hdelta (T := B) (by omega) (fun z hcz => by
        rcases hcov z with hzA | hzB | hzC
        · exact (htf z bi c (hall_BC2 z hzA bi hbi_in) hcz.symm hbic).elim
        · exact hzB
        · exact (hC c hcC z hzC hcz).elim)
    exact no_two_forced_equal_nbr H hnodom B (B.erase b) A hB (Finset.erase_subset _ _)
      (by rw [Finset.card_erase_of_mem hbB, hBc])
      (fun bi hbi z hbiz => by
        rcases hcov z with hzA | hzB | hzC
        · exact hzA
        · exact (hB bi (Finset.mem_of_mem_erase hbi) z hzB hbiz).elim
        · have hz_eq : z = c ∨ z = c' := by
            by_cases hzc : z = c
            · exact Or.inl hzc
            · have : z ∈ C.erase c := Finset.mem_erase.mpr ⟨hzc, hzC⟩
              have hcard1 : (C.erase c).card = 1 := by rw [Finset.card_erase_of_mem hcC, hCc]
              obtain ⟨t, ht⟩ := Finset.card_eq_one.mp hcard1
              have h1 : c' = t := Finset.mem_singleton.mp (ht ▸ hc')
              have h2 : z = t := Finset.mem_singleton.mp (ht ▸ this)
              exact Or.inr (h2.trans h1.symm)
          rcases hz_eq with rfl | rfl
          · exact (hno_bc bi hbi hbiz).elim
          · exact (hno_bc' bi hbi hbiz).elim)
      (fun bi hbi a haA =>
        have hbi_in : bi ∈ BC2 := Finset.mem_erase.mpr
          ⟨fun heq => Finset.disjoint_left.mp hdBC (Finset.mem_of_mem_erase hbi) (heq ▸ hcC),
           Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hbi).1, Finset.mem_union.mpr (Or.inl (Finset.mem_of_mem_erase hbi))⟩⟩
        (hall_BC2 a haA bi hbi_in).symm)
  -- Helper: `|C| = 1` (`(7, 3, 1), (6, 4, 1), (5, 5, 1)`) ⇒ false twins!
  have hno_C1 : C.card ≠ 1 := by
    intro hCc
    obtain ⟨c0, hc0_eq⟩ := Finset.card_eq_one.mp hCc
    have hc0C : c0 ∈ C := by rw [hc0_eq]; simp
    let NA := A.filter (H.Adj c0)
    let NB := B.filter (H.Adj c0)
    have hdeg : NA.card + NB.card ≥ 4 := by rw [← hdegC c0 hc0C]; exact hdelta c0
    have hNA_sub : ∀ a ∈ NA, ∀ z : Fin 11, H.Adj a z → z ∈ (B \ NB) ∪ C :=
      fun a ha => nbr_sub_compl_union H htf A B C hcov hA (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp ha).2
    have hNB_sub : ∀ b ∈ NB, ∀ z : Fin 11, H.Adj b z → z ∈ (A \ NA) ∪ C :=
      fun b hb => nbr_sub_compl_union H htf B A C (fun x => by rcases hcov x with h|h|h; simp [h]; simp [h]; simp [h])
        hB (Finset.mem_filter.mp hb).1 (Finset.mem_filter.mp hb).2
    have hB_rem : ∀ a ∈ NA, 3 ≤ B.card - NB.card := fun a ha => by
      have hda := hdelta' a
      have hsub := Finset.card_le_card (show Finset.univ.filter (H.Adj a) ⊆ (B \ NB) ∪ C from
        fun z hz => hNA_sub a ha z (Finset.mem_filter.mp hz).2)
      rw [Finset.card_union_of_disjoint (hdBC.mono Finset.sdiff_subset (Subset.refl _)),
        Finset.card_sdiff_of_subset (Finset.filter_subset _ _), hCc] at hsub
      change (Finset.univ.filter (H.Adj a)).card ≤ B.card - NB.card + 1 at hsub; omega
    have hA_rem : ∀ b ∈ NB, 3 ≤ A.card - NA.card := fun b hb => by
      have hdb := hdelta' b
      have hsub := Finset.card_le_card (show Finset.univ.filter (H.Adj b) ⊆ (A \ NA) ∪ C from
        fun z hz => hNB_sub b hb z (Finset.mem_filter.mp hz).2)
      rw [Finset.card_union_of_disjoint (hdAC.mono Finset.sdiff_subset (Subset.refl _)),
        Finset.card_sdiff_of_subset (Finset.filter_subset _ _), hCc] at hsub
      change (Finset.univ.filter (H.Adj b)).card ≤ A.card - NA.card + 1 at hsub; omega
    have hNB_pos : 1 ≤ NB.card := by
      obtain ⟨b, hbB, z, hzC, hbz⟩ := has_edge_between_parts H hnotbip A B C hcov hA hB hC
      have hzc : z = c0 := Finset.mem_singleton.mp (hc0_eq ▸ hzC)
      exact Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨hbB, (hzc ▸ hbz).symm⟩⟩
    obtain ⟨b0, hb0⟩ := Finset.card_pos.mp hNB_pos
    have hArem3 : 3 ≤ A.card - NA.card := hA_rem b0 hb0
    have hNA_pos : 1 ≤ NA.card := by
      obtain ⟨a, haA, z, hzC, haz⟩ := has_edge_between_parts H hnotbip B A C
        (fun x => by rcases hcov x with h|h|h; simp [h]; simp [h]; simp [h]) hB hA hC
      have hzc : z = c0 := Finset.mem_singleton.mp (hc0_eq ▸ hzC)
      exact Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨haA, (hzc ▸ haz).symm⟩⟩
    obtain ⟨a0, ha0⟩ := Finset.card_pos.mp hNA_pos
    have hBrem3 : 3 ≤ B.card - NB.card := hB_rem a0 ha0
    -- Forces `NA.card + NB.card = 4`, `B.card - NB.card = 3`, `A.card - NA.card = 3`!
    by_cases hNA2 : 2 ≤ NA.card
    · let T := (B \ NB) ∪ C
      have hT4 : T.card = 4 := by
        dsimp only [T]; rw [Finset.card_union_of_disjoint (hdBC.mono Finset.sdiff_subset (Subset.refl _)),
          Finset.card_sdiff_of_subset (Finset.filter_subset _ _), hCc]; change B.card - NB.card + 1 = 4; omega
      exact no_two_forced_equal_nbr H hnodom A NA T hA (Finset.filter_subset _ _) hNA2 hNA_sub
        (fun a ha => forced_all_of_le4 H hdelta (by omega) (hNA_sub a ha))
    · have hNB2 : 2 ≤ NB.card := by omega
      let T := (A \ NA) ∪ C
      have hT4 : T.card = 4 := by
        dsimp only [T]; rw [Finset.card_union_of_disjoint (hdAC.mono Finset.sdiff_subset (Subset.refl _)),
          Finset.card_sdiff_of_subset (Finset.filter_subset _ _), hCc]; change A.card - NA.card + 1 = 4; omega
      exact no_two_forced_equal_nbr H hnodom B NB T hB (Finset.filter_subset _ _) hNB2 hNB_sub
        (fun b hb => forced_all_of_le4 H hdelta (by omega) (hNB_sub b hb))
  -- Helper: `(5, 4, 2)` ⇒ false twins!
  have hno_542 : ¬ (A.card = 5 ∧ B.card = 4 ∧ C.card = 2) := by
    rintro ⟨hAc, hBc, hCc⟩
    obtain ⟨c0, c1, hc01, hCeq⟩ := Finset.card_eq_two.mp hCc
    have hc0C : c0 ∈ C := by rw [hCeq]; simp
    have hc1C : c1 ∈ C := by rw [hCeq]; simp
    -- Clean direct split: pick `c ∈ C` with a neighbor in `B`!
    obtain ⟨b_wit, hb_witB, c_wit, hc_witC, hbc_wit⟩ := has_edge_between_parts H hnotbip A B C hcov hA hB hC
    have h_pair : ∃ u v : Fin 11, u ≠ v ∧ C = {u, v} ∧ 1 ≤ (B.filter (H.Adj u)).card := by
      by_cases h0 : c_wit = c0
      · exact ⟨c0, c1, hc01, hCeq, Finset.card_pos.mpr ⟨b_wit, Finset.mem_filter.mpr ⟨hb_witB, (h0 ▸ hbc_wit).symm⟩⟩⟩
      · have h1 : c_wit = c1 := by
          have := hc_witC; rw [hCeq] at this
          rcases Finset.mem_insert.mp this with h | h
          · exact absurd h h0
          · exact Finset.mem_singleton.mp h
        exact ⟨c1, c0, hc01.symm, by rw [hCeq, Finset.pair_comm],
          Finset.card_pos.mpr ⟨b_wit, Finset.mem_filter.mpr ⟨hb_witB, (h1 ▸ hbc_wit).symm⟩⟩⟩
    obtain ⟨u, v, huv, hCuv, hNBu_ge1⟩ := h_pair
    have huC : u ∈ C := by rw [hCuv]; simp
    have hvC : v ∈ C := by rw [hCuv]; simp
    let NAu := A.filter (H.Adj u)
    let NBu := B.filter (H.Adj u)
    let NAv := A.filter (H.Adj v)
    let NBv := B.filter (H.Adj v)
    have hdu : NAu.card + NBu.card ≥ 4 := by rw [← hdegC u huC]; exact hdelta u
    have hdv : NAv.card + NBv.card ≥ 4 := by rw [← hdegC v hvC]; exact hdelta v
    have hNAu_sub : ∀ a ∈ NAu, ∀ z : Fin 11, H.Adj a z → z ∈ (B \ NBu) ∪ C :=
      fun a ha => nbr_sub_compl_union H htf A B C hcov hA (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp ha).2
    have hNBu_sub : ∀ b ∈ NBu, ∀ z : Fin 11, H.Adj b z → z ∈ (A \ NAu) ∪ C :=
      fun b hb => nbr_sub_compl_union H htf B A C (fun x => by rcases hcov x with h|h|h; simp [h]; simp [h]; simp [h])
        hB (Finset.mem_filter.mp hb).1 (Finset.mem_filter.mp hb).2
    have hNAv_sub : ∀ a ∈ NAv, ∀ z : Fin 11, H.Adj a z → z ∈ (B \ NBv) ∪ C :=
      fun a ha => nbr_sub_compl_union H htf A B C hcov hA (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp ha).2
    have hNBv_sub : ∀ b ∈ NBv, ∀ z : Fin 11, H.Adj b z → z ∈ (A \ NAv) ∪ C :=
      fun b hb => nbr_sub_compl_union H htf B A C (fun x => by rcases hcov x with h|h|h; simp [h]; simp [h]; simp [h])
        hB (Finset.mem_filter.mp hb).1 (Finset.mem_filter.mp hb).2
    -- Since `NBu.card ≥ 1`, `NAu.card ≤ 3`.
    have hNAu_le3 : NAu.card ≤ 3 := by
      obtain ⟨b, hb⟩ := Finset.card_pos.mp hNBu_ge1
      have hle := Finset.card_le_card (show Finset.univ.filter (H.Adj b) ⊆ (A \ NAu) ∪ C from
        fun z hz => hNBu_sub b hb z (Finset.mem_filter.mp hz).2)
      rw [Finset.card_union_of_disjoint (hdAC.mono Finset.sdiff_subset (Subset.refl _)),
        Finset.card_sdiff_of_subset (Finset.filter_subset _ _), hAc, hCc] at hle
      have hdb : 4 ≤ (Finset.univ.filter (H.Adj b)).card := hdelta' b; dsimp only [NAu, NBu, NAv, NBv] at hle hdb ⊢; omega
    -- Hence `NBu.card ≥ 1` and `NAu.card ≥ 1` (if `NAu.card = 0`, `NBu.card = 4`, so `NBu = B`,
    -- then every `a ∈ A` hits `v` AND `≥ 3` of `B`, forcing `v` to miss all of `A`? No, `v` hits `a`
    -- -> `a ∈ NAv`, `N(a) ⊆ (B \ NBv) ∪ C`, so `NBv = 0` or `|NBv| ≤ 2`!).
    by_cases hNAu0 : NAu.card = 0
    · have hNBu4 : NBu.card = 4 := by
        have hleB : NBu.card ≤ B.card := Finset.card_filter_le B (H.Adj u); omega
      have hNBu_eq : NBu = B := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
      -- Every `b ∈ B` hits `u`; hence NO `a ∈ A` hits `u`. Every `a ∈ A` has `deg(a) ≥ 4` in `B ∪ {v}`.
      by_cases hNAv0 : NAv.card = 0
      · -- Both `u, v` miss ALL of `A` ⇒ `A` and `C` have NO edges ⇒ bipartite!
        obtain ⟨a, haA, z, hzC, haz⟩ := has_edge_between_parts H hnotbip B A C
          (fun x => by rcases hcov x with h|h|h; simp [h]; simp [h]; simp [h]) hB hA hC
        rw [hCuv] at hzC; rcases Finset.mem_insert.mp hzC with rfl | hz
        · have : a ∈ NAu := Finset.mem_filter.mpr ⟨haA, haz.symm⟩
          have := Finset.card_pos.mpr ⟨a, this⟩; omega
        · have heq := Finset.mem_singleton.mp hz; subst heq
          have : a ∈ NAv := Finset.mem_filter.mpr ⟨haA, haz.symm⟩
          have := Finset.card_pos.mpr ⟨a, this⟩; omega
      · -- `NAv.card ≥ 1`. Since `NBv.card ≥ 1`? If `NBv.card = 0`: `NAv.card ≥ 4`.
        by_cases hNBv0 : NBv.card = 0
        · -- `v` hits `≥ 4` of `A` and `0` of `B`, `u` hits `ALL 4` of `B` and `0` of `A`!
          -- So `H` is `2`-colorable: `A ∪ {u}` vs `B ∪ {v}`!!
          apply hnotbip
          refine ⟨Coloring.mk (fun x => if x ∈ A ∨ x = u then ⟨0, by omega⟩ else ⟨1, by omega⟩) ?_⟩
          intro p r hpr heq
          have hA_nu : ∀ a ∈ A, ¬ H.Adj a u := fun a ha hau => by
            have hp' : 0 < NAu.card := Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, hau.symm⟩⟩; omega
          have hB_nv : ∀ b ∈ B, ¬ H.Adj b v := fun b hb hbv => by
            have hp' : 0 < NBv.card := Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨hb, hbv.symm⟩⟩; omega
          have hcl : ∀ w : Fin 11, w ∈ A ∨ w = u ∨ w ∈ B ∨ w = v := fun w => by
            rcases hcov w with h | h | h
            · exact Or.inl h
            · exact Or.inr (Or.inr (Or.inl h))
            · rw [hCuv] at h; rcases Finset.mem_insert.mp h with rfl | h'
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr (Or.inr (Finset.mem_singleton.mp h')))
          have hnot_B : ∀ x ∈ B, ¬ (x ∈ A ∨ x = u) := fun x hx h =>
            h.elim (fun hA' => Finset.disjoint_left.mp hdAB hA' hx)
                   (fun e => Finset.disjoint_left.mp hdBC hx (e ▸ huC))
          have hnot_v : ¬ (v ∈ A ∨ v = u) := fun h =>
            h.elim (fun hA' => Finset.disjoint_left.mp hdAC hA' hvC) (fun e => huv e.symm)
          rcases hcl p with hp | hp | hp | hp <;> rcases hcl r with hr | hr | hr | hr
          · exact hA p hp r hr hpr
          · exact hA_nu p hp (hr ▸ hpr)
          · rw [if_pos (Or.inl hp), if_neg (hnot_B r hr)] at heq; have hv' := congrArg Fin.val heq; simp at hv'
          · rw [if_pos (Or.inl hp), if_neg (hr ▸ hnot_v)] at heq; have hv' := congrArg Fin.val heq; simp at hv'
          · exact hA_nu r hr (hp ▸ hpr.symm)
          · exact hpr.ne (hp.trans hr.symm)
          · rw [if_pos (Or.inr hp), if_neg (hnot_B r hr)] at heq; have hv' := congrArg Fin.val heq; simp at hv'
          · rw [if_pos (Or.inr hp), if_neg (hr ▸ hnot_v)] at heq; have hv' := congrArg Fin.val heq; simp at hv'
          · rw [if_neg (hnot_B p hp), if_pos (Or.inl hr)] at heq; have hv' := congrArg Fin.val heq; simp at hv'
          · rw [if_neg (hnot_B p hp), if_pos (Or.inr hr)] at heq; have hv' := congrArg Fin.val heq; simp at hv'
          · exact hB p hp r hr hpr
          · exact hB_nv p hp (hr ▸ hpr)
          · rw [if_neg (hp ▸ hnot_v), if_pos (Or.inl hr)] at heq; have hv' := congrArg Fin.val heq; simp at hv'
          · rw [if_neg (hp ▸ hnot_v), if_pos (Or.inr hr)] at heq; have hv' := congrArg Fin.val heq; simp at hv'
          · exact hB_nv r hr (hp ▸ hpr.symm)
          · exact hpr.ne (hp.trans hr.symm)
        · -- `NAv.card ≥ 1` and `NBv.card ≥ 1`, so `NBv.card ≤ 2` and `NAv.card ≤ 3`!
          have hNBv_le2 : NBv.card ≤ 2 := by
            obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < NAv.card by omega)
            have hle := Finset.card_le_card (show Finset.univ.filter (H.Adj a) ⊆ (B \ NBv) ∪ C from
              fun z hz => hNAv_sub a ha z (Finset.mem_filter.mp hz).2)
            rw [Finset.card_union_of_disjoint (hdBC.mono Finset.sdiff_subset (Subset.refl _)),
              Finset.card_sdiff_of_subset (Finset.filter_subset _ _), hBc, hCc] at hle
            have hda : 4 ≤ (Finset.univ.filter (H.Adj a)).card := hdelta' a; dsimp only [NAu, NBu, NAv, NBv] at hle hda ⊢; omega
          have hNAv_le3 : NAv.card ≤ 3 := by
            obtain ⟨b, hb⟩ := Finset.card_pos.mp (show 0 < NBv.card by omega)
            have hle := Finset.card_le_card (show Finset.univ.filter (H.Adj b) ⊆ (A \ NAv) ∪ C from
              fun z hz => hNBv_sub b hb z (Finset.mem_filter.mp hz).2)
            rw [Finset.card_union_of_disjoint (hdAC.mono Finset.sdiff_subset (Subset.refl _)),
              Finset.card_sdiff_of_subset (Finset.filter_subset _ _), hAc, hCc] at hle
            have hdb : 4 ≤ (Finset.univ.filter (H.Adj b)).card := hdelta' b; dsimp only [NAu, NBu, NAv, NBv] at hle hdb ⊢; omega
          -- Since `NAv.card + NBv.card ≥ 4`, `NAv.card ≥ 2` and `NBv.card ≥ 1`!
          -- In fact, `B \ NBv` has size `≤ 3`, and EVERY `a ∈ NAv` misses `u` (since `NAu = 0`)!
          -- So `N(a) ⊆ (B \ NBv) ∪ {v}` (size `≤ 4`)!
          -- If `NBv.card = 2`: `|(B \ NBv) ∪ {v}| = 3 < 4` ⇒ contradiction!
          -- If `NBv.card = 1`: `NAv.card = 3`, `|(B \ NBv) ∪ {v}| = 4`, so ALL 3 vertices of `NAv`
          -- have `N(a) = (B \ NBv) ∪ {v}` (3 false twins!)!
          let T := (B \ NBv) ∪ {v}
          have hsub_no_u : ∀ a ∈ NAv, ∀ z : Fin 11, H.Adj a z → z ∈ T := fun a ha z haz => by
            rcases Finset.mem_union.mp (hNAv_sub a ha z haz) with h | h
            · exact Finset.mem_union.mpr (Or.inl h)
            · rw [hCuv] at h; rcases Finset.mem_insert.mp h with rfl | h'
              · have hp' : 0 < NAu.card := Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ha).1, haz.symm⟩⟩; omega
              · exact Finset.mem_union.mpr (Or.inr h')
          have hT_card : T.card = 4 - NBv.card + 1 := by
            have hd' : Disjoint (B \ NBv) {v} :=
              hdBC.mono Finset.sdiff_subset (by intro x hx; rw [Finset.mem_singleton.mp hx]; exact hvC)
            dsimp only [T]; rw [Finset.card_union_of_disjoint hd', Finset.card_sdiff_of_subset (Finset.filter_subset _ _), hBc, Finset.card_singleton]
          by_cases hNBv2 : NBv.card = 2
          · obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < NAv.card by omega)
            exact absurd_of_sub_le3 H hdelta (T := T) (by omega) (hsub_no_u a ha)
          · have hNBv1 : NBv.card = 1 := by omega
            have hNAv3 : NAv.card = 3 := by omega
            exact no_two_forced_equal_nbr H hnodom A NAv T hA (Finset.filter_subset _ _) (by omega) hsub_no_u
              (fun a ha => forced_all_of_le4 H hdelta (by omega) (hsub_no_u a ha))
    · -- `NAu.card ≥ 1` and `NBu.card ≥ 1` ⇒ `NBu.card ≤ 2` and `NAu.card ≤ 3`!
      have hNBu_le2 : NBu.card ≤ 2 := by
        obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < NAu.card by omega)
        have hle := Finset.card_le_card (show Finset.univ.filter (H.Adj a) ⊆ (B \ NBu) ∪ C from
          fun z hz => hNAu_sub a ha z (Finset.mem_filter.mp hz).2)
        rw [Finset.card_union_of_disjoint (hdBC.mono Finset.sdiff_subset (Subset.refl _)),
          Finset.card_sdiff_of_subset (Finset.filter_subset _ _), hBc, hCc] at hle
        have hda : 4 ≤ (Finset.univ.filter (H.Adj a)).card := hdelta' a; dsimp only [NAu, NBu, NAv, NBv] at hle hda ⊢; omega
      by_cases hNBu2 : NBu.card = 2
      · -- `NAu.card ≥ 2`, and `T = (B \ NBu) ∪ C` has size `4`! False twins in `NAu`!
        let T := (B \ NBu) ∪ C
        have hT4 : T.card = 4 := by
          dsimp only [T]; rw [Finset.card_union_of_disjoint (hdBC.mono Finset.sdiff_subset (Subset.refl _)),
            Finset.card_sdiff_of_subset (Finset.filter_subset _ _), hBc, hCc]; dsimp only [NAu, NBu, NAv, NBv] at *; omega
        exact no_two_forced_equal_nbr H hnodom A NAu T hA (Finset.filter_subset _ _) (by omega) hNAu_sub
          (fun a ha => forced_all_of_le4 H hdelta (by omega) (hNAu_sub a ha))
      · -- `NBu.card = 1`, `NAu.card = 3`!
        have hNBu1 : NBu.card = 1 := by omega
        have hNAu3 : NAu.card = 3 := by omega
        obtain ⟨b0, hb0_eq⟩ := Finset.card_eq_one.mp hNBu1
        have hb0 : b0 ∈ NBu := by rw [hb0_eq]; simp
        have hb0_all : ∀ z ∈ (A \ NAu) ∪ C, H.Adj b0 z :=
          forced_all_of_le4 H hdelta (by
            rw [Finset.card_union_of_disjoint (hdAC.mono Finset.sdiff_subset (Subset.refl _)),
              Finset.card_sdiff_of_subset (Finset.filter_subset _ _), hAc, hCc]; dsimp only [NAu, NBu, NAv, NBv] at *; omega) (hNBu_sub b0 hb0)
        -- Hence `b0 ~ v`, so `v` misses ALL of `A \ NAu` ⇒ `NAv ⊆ NAu` (`NAv.card ≤ 3`), and `b0 ∈ NBv`!
        have hb0v : H.Adj b0 v := hb0_all v (Finset.mem_union.mpr (Or.inr hvC))
        have hNAv_sub_u : NAv ⊆ NAu := fun a ha => by
          obtain ⟨haA, hva⟩ := Finset.mem_filter.mp ha
          by_contra hn
          exact htf b0 a v (hb0_all a (Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨haA, hn⟩)))) hb0v hva.symm
        have hNAv_le3 : NAv.card ≤ 3 := (Finset.card_le_card hNAv_sub_u).trans (by omega)
        have hNBv_ge1 : 1 ≤ NBv.card := Finset.card_pos.mpr ⟨b0, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hb0).1, hb0v.symm⟩⟩
        have hNBv_le2 : NBv.card ≤ 2 := by
          by_cases h0 : NAv.card = 0
          · have h4 : NBv.card = 4 := by have hleB : NBv.card ≤ B.card := Finset.card_filter_le B (H.Adj v); omega
            -- `v` hits ALL of `B`, `u` hits `b0`, so every `a ∈ NAu` hits `u` and misses `b0` and `v`:
            -- `N(a) ⊆ (B \ {b0}) ∪ {u}` (size 4)! 3 false twins in `NAu`!
            let T := (B \ NBu) ∪ {u}
            have hT4 : T.card = 4 := by
              have hd' : Disjoint (B \ NBu) {u} :=
                hdBC.mono Finset.sdiff_subset (by intro x hx; rw [Finset.mem_singleton.mp hx]; exact huC)
              dsimp only [T]; rw [Finset.card_union_of_disjoint hd', Finset.card_sdiff_of_subset (Finset.filter_subset _ _), hBc, Finset.card_singleton]; dsimp only [NBu] at hNBu1; omega
            have hsub' : ∀ a ∈ NAu, ∀ z : Fin 11, H.Adj a z → z ∈ T := fun a ha z haz => by
              rcases Finset.mem_union.mp (hNAu_sub a ha z haz) with h | h
              · exact Finset.mem_union.mpr (Or.inl h)
              · rw [hCuv] at h; rcases Finset.mem_insert.mp h with rfl | h'
                · exact Finset.mem_union.mpr (Or.inr (by simp))
                · have heq := Finset.mem_singleton.mp h'; subst heq
                  have hp' : 0 < NAv.card := Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ha).1, haz.symm⟩⟩; omega
            exact (no_two_forced_equal_nbr H hnodom A NAu T hA (Finset.filter_subset _ _) (by omega) hsub'
              (fun a ha => forced_all_of_le4 H hdelta (by omega) (hsub' a ha))).elim
          · obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < NAv.card by omega)
            have hle := Finset.card_le_card (show Finset.univ.filter (H.Adj a) ⊆ (B \ NBv) ∪ C from
              fun z hz => hNAv_sub a ha z (Finset.mem_filter.mp hz).2)
            rw [Finset.card_union_of_disjoint (hdBC.mono Finset.sdiff_subset (Subset.refl _)),
              Finset.card_sdiff_of_subset (Finset.filter_subset _ _), hBc, hCc] at hle
            have hda : 4 ≤ (Finset.univ.filter (H.Adj a)).card := hdelta' a; dsimp only [NAu, NBu, NAv, NBv] at hle hda ⊢; omega
        by_cases hNBv2 : NBv.card = 2
        · -- `NAv.card ≥ 2`, `T = (B \ NBv) ∪ C` has size `4`! False twins in `NAv`!
          let T := (B \ NBv) ∪ C
          have hT4 : T.card = 4 := by
            dsimp only [T]; rw [Finset.card_union_of_disjoint (hdBC.mono Finset.sdiff_subset (Subset.refl _)),
              Finset.card_sdiff_of_subset (Finset.filter_subset _ _), hBc, hCc]; dsimp only [NAu, NBu, NAv, NBv] at *; omega
          exact no_two_forced_equal_nbr H hnodom A NAv T hA (Finset.filter_subset _ _) (by omega) hNAv_sub
            (fun a ha => forced_all_of_le4 H hdelta (by omega) (hNAv_sub a ha))
        · -- `NBv.card = 1` ⇒ `NBv = {b0} = NBu`, `NAv.card = 3` ⇒ `NAv = NAu`!
          -- So `NAu` (size 3) all have `N(a) = (B \ {b0}) ∪ C`? Wait: `|B \ {b0}| + |C| = 5`,
          -- actually `u` and `v` have `N(u) = NAu ∪ {b0} = NAv ∪ {b0} = N(v)` ⇒ **`u, v` ARE FALSE TWINS!!**
          have hNBv1 : NBv.card = 1 := by omega
          have hNAv3 : NAv.card = 3 := by omega
          have hNAeq : NAv = NAu := Finset.eq_of_subset_of_card_le hNAv_sub_u (by omega)
          have hNBv_eq : NBv = {b0} := by
            have hmem : b0 ∈ NBv := Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hb0).1, hb0v.symm⟩
            obtain ⟨t, ht⟩ := Finset.card_eq_one.mp hNBv1
            have : b0 = t := Finset.mem_singleton.mp (ht ▸ hmem)
            rw [ht, this]
          have hNBeq : NBv = NBu := hNBv_eq.trans hb0_eq.symm
          have hNu_sub : ∀ z : Fin 11, H.Adj u z → z ∈ NAu ∪ NBu := fun z huz => by
            rcases hcov z with h | h | h
            · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨h, huz⟩))
            · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨h, huz⟩))
            · exact (hC u huC z h huz).elim
          have hNv_sup : ∀ z ∈ NAu ∪ NBu, H.Adj v z := fun z hz => by
            rcases Finset.mem_union.mp hz with h | h
            · rw [← hNAeq] at h; exact (Finset.mem_filter.mp h).2
            · rw [← hNBeq] at h; exact (Finset.mem_filter.mp h).2
          exact exists_diff_nbr H hnodom huv (hC u huC v hvC) (NAu ∪ NBu) hNu_sub hNv_sup
  -- Wait: `hno_533` and `(4, 4, 3)` 4-regularity go in `sorted_4_4_3` cleanly below!
  -- First, note `|C| ∈ {2, 3}` (since `|A| ≤ 7`, `|A| + |B| + |C| = 11`, `|A| ≥ |B| ≥ |C| ≥ 2`).
  have hno_533 : ¬ (A.card = 5 ∧ B.card = 3 ∧ C.card = 3) := by
    rintro ⟨hAc, hBc, hCc⟩
    -- Helper: for any `c ∈ C`, if `B.filter (H.Adj c)` is nonempty, it has size `1`, and `A.filter (H.Adj c)` has size `3`!
    have hC_B_eq : ∀ c ∈ C, (B.filter (H.Adj c)).card ≠ 0 →
        (A.filter (H.Adj c)).card = 3 ∧ (B.filter (H.Adj c)).card = 1 := by
      intro c hc hNBne
      let NA := A.filter (H.Adj c)
      let NB := B.filter (H.Adj c)
      have hdc : NA.card + NB.card ≥ 4 := by rw [← hdegC c hc]; exact hdelta c
      have hNA_sub : ∀ a ∈ NA, ∀ z : Fin 11, H.Adj a z → z ∈ (B \ NB) ∪ C :=
        fun a ha => nbr_sub_compl_union H htf A B C hcov hA (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp ha).2
      have hNB_sub : ∀ b ∈ NB, ∀ z : Fin 11, H.Adj b z → z ∈ (A \ NA) ∪ C :=
        fun b hb => nbr_sub_compl_union H htf B A C (fun x => by rcases hcov x with h|h|h; simp [h]; simp [h]; simp [h])
          hB (Finset.mem_filter.mp hb).1 (Finset.mem_filter.mp hb).2
      have hNA_le4 : NA.card ≤ 4 := by
        obtain ⟨b, hb⟩ := Finset.card_pos.mp (show 0 < NB.card by dsimp only [NB]; omega)
        have hle := Finset.card_le_card (show Finset.univ.filter (H.Adj b) ⊆ (A \ NA) ∪ C from
          fun z hz => hNB_sub b hb z (Finset.mem_filter.mp hz).2)
        rw [Finset.card_union_of_disjoint (hdAC.mono Finset.sdiff_subset (Subset.refl _)),
          Finset.card_sdiff_of_subset (Finset.filter_subset _ _), hAc, hCc] at hle
        have hdb : 4 ≤ (Finset.univ.filter (H.Adj b)).card := hdelta' b; dsimp only [NA, NB] at hle hdb ⊢; omega
      by_cases hNA0 : NA.card = 0
      · have hleB : NB.card ≤ B.card := Finset.card_filter_le B (H.Adj c); omega
      · have hNB_le2 : NB.card ≤ 2 := by
          obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < NA.card by omega)
          have hle := Finset.card_le_card (show Finset.univ.filter (H.Adj a) ⊆ (B \ NB) ∪ C from
            fun z hz => hNA_sub a ha z (Finset.mem_filter.mp hz).2)
          rw [Finset.card_union_of_disjoint (hdBC.mono Finset.sdiff_subset (Subset.refl _)),
            Finset.card_sdiff_of_subset (Finset.filter_subset _ _), hBc, hCc] at hle
          have hda : 4 ≤ (Finset.univ.filter (H.Adj a)).card := hdelta' a; dsimp only [NA, NB] at hle hda ⊢; omega
        by_cases hNB2 : NB.card = 2
        · let T := (B \ NB) ∪ C
          have hT4 : T.card = 4 := by
            dsimp only [T]; rw [Finset.card_union_of_disjoint (hdBC.mono Finset.sdiff_subset (Subset.refl _)),
              Finset.card_sdiff_of_subset (Finset.filter_subset _ _), hBc, hCc]; dsimp only [NA, NB] at *; omega
          exact (no_two_forced_equal_nbr H hnodom A NA T hA (Finset.filter_subset _ _) (by omega) hNA_sub
            (fun a ha => forced_all_of_le4 H hdelta (by omega) (hNA_sub a ha))).elim
        · have hNB1 : NB.card = 1 := by dsimp only [NA, NB] at *; omega
          by_cases hNA4 : NA.card = 4
          · -- `(4, 1)`: unique `a0 ∈ A \ NA` misses ALL of `C` (`b0` hits all of `C`), so `deg(a0) ≤ 3 < 4`!
            obtain ⟨b0, hb0_eq⟩ := Finset.card_eq_one.mp hNB1
            have hb0 : b0 ∈ NB := by rw [hb0_eq]; simp
            have hb0_all : ∀ z ∈ (A \ NA) ∪ C, H.Adj b0 z :=
              forced_all_of_le4 H hdelta (by
                rw [Finset.card_union_of_disjoint (hdAC.mono Finset.sdiff_subset (Subset.refl _)),
                  Finset.card_sdiff_of_subset (Finset.filter_subset _ _), hAc, hCc]; dsimp only [NA, NB] at *; omega) (hNB_sub b0 hb0)
            obtain ⟨a0, ha0⟩ := Finset.card_pos.mp (show 0 < (A \ NA).card by rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _), hAc]; dsimp only [NA] at hNA4; omega)
            exfalso
            refine absurd_of_sub_le3 H hdelta (x := a0) (T := B) (by omega) (fun z ha0z => ?_)
            rcases hcov z with hzA | hzB | hzC
            · exact (hA a0 (Finset.mem_sdiff.mp ha0).1 z hzA ha0z).elim
            · exact hzB
            · exact (htf b0 a0 z (hb0_all a0 (Finset.mem_union.mpr (Or.inl ha0)))
                (hb0_all z (Finset.mem_union.mpr (Or.inr hzC))) ha0z).elim
          · exact ⟨by dsimp only [NA] at *; omega, hNB1⟩
    -- Pick `c0 ∈ C` hitting some `b0 ∈ B`!
    obtain ⟨b_w, hb_w, c0, hc0C, hbc0⟩ := has_edge_between_parts H hnotbip A B C hcov hA hB hC
    obtain ⟨hNA0_3, hNB0_1⟩ := hC_B_eq c0 hc0C (Finset.card_ne_zero.mpr ⟨b_w, Finset.mem_filter.mpr ⟨hb_w, hbc0.symm⟩⟩)
    obtain ⟨b0, hb0_eq⟩ := Finset.card_eq_one.mp hNB0_1
    have hb0 : b0 ∈ B.filter (H.Adj c0) := by rw [hb0_eq]; simp
    have hb0B : b0 ∈ B := (Finset.mem_filter.mp hb0).1
    have hA_rem : (A \ A.filter (H.Adj c0)).card = 2 := by rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _), hAc, hNA0_3]
    -- Pick `a0 ∈ (A \ NA0).filter (H.Adj b0)` (nonempty since `deg(b0) ≥ 4 > |C| = 3`).
    -- Then `a0` misses ALL of `N(b0) ∩ C`!
    -- Since `deg(a0) ≥ 4` and `a0` hits `≤ |B| = 3` in `B`, `a0` hits some `c1 ∈ C \ N(b0)`!
    -- And since `b0` misses `c1`, `N(b0) ⊆ (A \ NA0) ∪ (C.erase c1)` (size 4)!
    -- So `b0` hits ALL of `A \ NA0` (both vertices `a1, a2`!) AND ALL of `C.erase c1` (`c0, c2`)!
    -- Hence `a1, a2` BOTH miss `C.erase c1`, so `N(a1), N(a2) ⊆ B ∪ {c1}` (size 4)!
    -- **FALSE TWINS `a1, a2`!!**
    have hb0_hit_A : ∃ a0 ∈ A \ A.filter (H.Adj c0), H.Adj b0 a0 := by
      by_contra hno; push Not at hno
      refine absurd_of_sub_le3 H hdelta (x := b0) (T := C) (by omega) (fun z hb0z => ?_)
      rcases hcov z with hzA | hzB | hzC
      · by_cases h : z ∈ A.filter (H.Adj c0)
        · exact (htf c0 b0 z (Finset.mem_filter.mp hb0).2 (Finset.mem_filter.mp h).2 hb0z).elim
        · exact (hno z (Finset.mem_sdiff.mpr ⟨hzA, h⟩) hb0z).elim
      · exact (hB b0 hb0B z hzB hb0z).elim
      · exact hzC
    obtain ⟨a0, ha0_mem, hb0a0⟩ := hb0_hit_A
    have ha0A : a0 ∈ A := (Finset.mem_sdiff.mp ha0_mem).1
    have ha0_hit_C : ∃ c1 ∈ C, H.Adj a0 c1 := by
      by_contra hno; push Not at hno
      refine absurd_of_sub_le3 H hdelta (x := a0) (T := B) (by omega) (fun z ha0z => ?_)
      rcases hcov z with hzA | hzB | hzC
      · exact (hA a0 ha0A z hzA ha0z).elim
      · exact hzB
      · exact (hno z hzC ha0z).elim
    obtain ⟨c1, hc1C, ha0c1⟩ := ha0_hit_C
    have hnb0c1 : ¬ H.Adj b0 c1 := fun h => htf b0 a0 c1 hb0a0 h ha0c1
    have hb0_sub4 : ∀ z : Fin 11, H.Adj b0 z → z ∈ (A \ A.filter (H.Adj c0)) ∪ C.erase c1 := fun z hb0z => by
      rcases hcov z with hzA | hzB | hzC
      · by_cases h : z ∈ A.filter (H.Adj c0)
        · exact (htf c0 b0 z (Finset.mem_filter.mp hb0).2 (Finset.mem_filter.mp h).2 hb0z).elim
        · exact Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨hzA, h⟩))
      · exact (hB b0 hb0B z hzB hb0z).elim
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_erase.mpr ⟨fun h => hnb0c1 (h ▸ hb0z), hzC⟩))
    have hT_b0_card : ((A \ A.filter (H.Adj c0)) ∪ C.erase c1).card = 4 := by
      rw [Finset.card_union_of_disjoint (hdAC.mono Finset.sdiff_subset (Finset.erase_subset _ _)),
        hA_rem, Finset.card_erase_of_mem hc1C, hCc]
    have hb0_all4 := forced_all_of_le4 H hdelta (by omega) hb0_sub4
    let T_a := B ∪ {c1}
    have hTa_card : T_a.card = 4 := by
      have hd' : Disjoint B {c1} := hdBC.mono (Subset.refl _) (by intro x hx; rw [Finset.mem_singleton.mp hx]; exact hc1C)
      dsimp only [T_a]; rw [Finset.card_union_of_disjoint hd', hBc, Finset.card_singleton]
    have ha_sub : ∀ a ∈ A \ A.filter (H.Adj c0), ∀ z : Fin 11, H.Adj a z → z ∈ T_a := fun a ha z haz => by
      rcases hcov z with hzA | hzB | hzC
      · exact (hA a (Finset.mem_sdiff.mp ha).1 z hzA haz).elim
      · exact Finset.mem_union.mpr (Or.inl hzB)
      · by_cases hzc1 : z = c1
        · exact Finset.mem_union.mpr (Or.inr (by simp [hzc1]))
        · exact (htf b0 a z (hb0_all4 a (Finset.mem_union.mpr (Or.inl ha)))
            (hb0_all4 z (Finset.mem_union.mpr (Or.inr (Finset.mem_erase.mpr ⟨hzc1, hzC⟩)))) haz).elim
    exact no_two_forced_equal_nbr H hnodom A (A \ A.filter (H.Adj c0)) T_a hA Finset.sdiff_subset
      (by omega) ha_sub (fun a ha => forced_all_of_le4 H hdelta (by omega) (ha_sub a ha))
  -- Now we MUST have `A.card = 4, B.card = 4, C.card = 3`!
  have h443 : A.card = 4 ∧ B.card = 4 ∧ C.card = 3 := by
    have hC23 : C.card = 2 ∨ C.card = 3 := by omega
    rcases hC23 with hC2 | hC3
    · have : (A.card = 7 ∧ B.card = 2) ∨ (A.card = 6 ∧ B.card = 3) ∨ (A.card = 5 ∧ B.card = 4) := by omega
      rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact (hno_722 ⟨h1, h2, hC2⟩).elim
      · exact (hno_632 ⟨h1, h2, hC2⟩).elim
      · exact (hno_542 ⟨h1, h2, hC2⟩).elim
    · have : (A.card = 5 ∧ B.card = 3) ∨ (A.card = 4 ∧ B.card = 4) := by omega
      rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact (hno_533 ⟨h1, h2, hC3⟩).elim
      · exact ⟨h1, h2, hC3⟩
  obtain ⟨hAc, hBc, hCc⟩ := h443
  refine ⟨hAc, hBc, hCc, ?_⟩
  -- Finally prove EVERY `c ∈ C` has degree EXACTLY `4`!
  intro c hcC
  let NA := A.filter (H.Adj c)
  let NB := B.filter (H.Adj c)
  have hdeg_eq : (Finset.univ.filter (fun w : Fin 11 => H.Adj c w)).card = NA.card + NB.card := hdegC c hcC
  have hge4 : 4 ≤ NA.card + NB.card := by rw [← hdeg_eq]; exact hdelta c
  suffices hle4 : NA.card + NB.card ≤ 4 by omega
  by_contra hgt4
  have hNA_sub : ∀ a ∈ NA, ∀ z : Fin 11, H.Adj a z → z ∈ (B \ NB) ∪ C :=
    fun a ha => nbr_sub_compl_union H htf A B C hcov hA (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp ha).2
  have hNB_sub : ∀ b ∈ NB, ∀ z : Fin 11, H.Adj b z → z ∈ (A \ NA) ∪ C :=
    fun b hb => nbr_sub_compl_union H htf B A C (fun x => by rcases hcov x with h|h|h; simp [h]; simp [h]; simp [h])
      hB (Finset.mem_filter.mp hb).1 (Finset.mem_filter.mp hb).2
  have hNA_le4 : NA.card ≤ 4 := (Finset.card_filter_le A (H.Adj c)).trans (by omega)
  have hNB_le4 : NB.card ≤ 4 := (Finset.card_filter_le B (H.Adj c)).trans (by omega)
  have hNA_pos : 1 ≤ NA.card := by omega
  have hNB_pos : 1 ≤ NB.card := by omega
  -- Since `NA.card ≥ 1`, `NB.card ≤ 3`; since `NB.card ≥ 1`, `NA.card ≤ 3`!
  have hNA_le3 : NA.card ≤ 3 := by
    obtain ⟨b, hb⟩ := Finset.card_pos.mp hNB_pos
    have hle := Finset.card_le_card (show Finset.univ.filter (H.Adj b) ⊆ (A \ NA) ∪ C from
      fun z hz => hNB_sub b hb z (Finset.mem_filter.mp hz).2)
    rw [Finset.card_union_of_disjoint (hdAC.mono Finset.sdiff_subset (Subset.refl _)),
      Finset.card_sdiff_of_subset (Finset.filter_subset _ _), hAc, hCc] at hle
    have hdb : 4 ≤ (Finset.univ.filter (H.Adj b)).card := hdelta' b; dsimp only [NA, NB] at *; omega
  have hNB_le3 : NB.card ≤ 3 := by
    obtain ⟨a, ha⟩ := Finset.card_pos.mp hNA_pos
    have hle := Finset.card_le_card (show Finset.univ.filter (H.Adj a) ⊆ (B \ NB) ∪ C from
      fun z hz => hNA_sub a ha z (Finset.mem_filter.mp hz).2)
    rw [Finset.card_union_of_disjoint (hdBC.mono Finset.sdiff_subset (Subset.refl _)),
      Finset.card_sdiff_of_subset (Finset.filter_subset _ _), hBc, hCc] at hle
    have hda : 4 ≤ (Finset.univ.filter (H.Adj a)).card := hdelta' a; dsimp only [NA, NB] at *; omega
  -- Hence `NA.card ≥ 2` and `NB.card ≥ 2`, and `NA.card = 3 ∨ NB.card = 3`!
  by_cases hNA3 : NA.card = 3
  · let T := (A \ NA) ∪ C
    have hT4 : T.card = 4 := by
      dsimp only [T]; rw [Finset.card_union_of_disjoint (hdAC.mono Finset.sdiff_subset (Subset.refl _)),
        Finset.card_sdiff_of_subset (Finset.filter_subset _ _), hAc, hCc]; dsimp only [NA, NB] at *; omega
    exact no_two_forced_equal_nbr H hnodom B NB T hB (Finset.filter_subset _ _) (by omega) hNB_sub
      (fun b hb => forced_all_of_le4 H hdelta (by omega) (hNB_sub b hb))
  · have hNB3 : NB.card = 3 := by omega
    let T := (B \ NB) ∪ C
    have hT4 : T.card = 4 := by
      dsimp only [T]; rw [Finset.card_union_of_disjoint (hdBC.mono Finset.sdiff_subset (Subset.refl _)),
        Finset.card_sdiff_of_subset (Finset.filter_subset _ _), hBc, hCc]; dsimp only [NA, NB] at *; omega
    exact no_two_forced_equal_nbr H hnodom A NA T hA (Finset.filter_subset _ _) (by omega) hNA_sub
      (fun a ha => forced_all_of_le4 H hdelta (by omega) (hNA_sub a ha))

/-- **Theorem 1 (`tf_11_3col_delta4_nodom_is_4_4_3_and_4regular`)**:
EVERY triangle-free, non-bipartite, `3`-colorable graph `H` on `Fin 11` with `δ(H) ≥ 4` and no
false-twin domination is **4-regular** (every vertex has degree EXACTLY `4`, matching `And(4)`)! -/
theorem tf_11_3col_delta4_nodom_is_4_4_3_and_4regular (H : SimpleGraph (Fin 11))
    (htf : ∀ x y z : Fin 11, H.Adj x y → H.Adj x z → H.Adj y z → False)
    (hnotbip : ¬ H.Colorable 2)
    (hcol3 : H.Colorable 3)
    (hdelta : ∀ x : Fin 11, 4 ≤ (Finset.univ.filter (fun w : Fin 11 => H.Adj x w)).card)
    (hnodom : ∀ x y : Fin 11, x ≠ y → ¬ H.Adj x y → ∃ z : Fin 11, H.Adj x z ∧ ¬ H.Adj y z) :
    ∀ x : Fin 11, (Finset.univ.filter (fun w : Fin 11 => H.Adj x w)).card = 4 := by
  obtain ⟨c⟩ := hcol3
  let P : Fin 3 → Finset (Fin 11) := fun i => Finset.univ.filter (fun x => c x = i)
  have hcov : ∀ x : Fin 11, x ∈ P 0 ∨ x ∈ P 1 ∨ x ∈ P 2 := fun x => by
    have hx : c x = 0 ∨ c x = 1 ∨ c x = 2 := by
      have hlt := (c x).isLt; rcases (show (c x).val = 0 ∨ (c x).val = 1 ∨ (c x).val = 2 by omega) with h | h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Or.inl (Fin.ext h))
      · exact Or.inr (Or.inr (Fin.ext h))
    rcases hx with h | h | h <;> simp [P, h]
  have hind : ∀ i : Fin 3, ∀ x ∈ P i, ∀ y ∈ P i, ¬ H.Adj x y := fun i x hx y hy hxy =>
    c.valid hxy ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)
  have hdisj : ∀ i j : Fin 3, i ≠ j → Disjoint (P i) (P j) := fun i j hij => by
    rw [Finset.disjoint_left]; intro x hx hy
    exact hij ((Finset.mem_filter.mp hx).2.symm.trans (Finset.mem_filter.mp hy).2)
  have hsum : (P 0).card + (P 1).card + (P 2).card = 11 := by
    have hpw : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin 3)) : Set (Fin 3)) P :=
      fun _ _ _ _ hij => hdisj _ _ hij
    have hunion : Finset.univ.biUnion P = Finset.univ := by
      ext x; simp [P]
    have hc := congrArg Finset.card hunion
    rw [Finset.card_biUnion hpw, show (Finset.univ : Finset (Fin 3)) = {0, 1, 2} by decide] at hc
    simp only [Finset.sum_insert (by decide : (0 : Fin 3) ∉ ({1, 2} : Finset (Fin 3))),
               Finset.sum_insert (by decide : (1 : Fin 3) ∉ ({2} : Finset (Fin 3))),
               Finset.sum_singleton] at hc
    rw [Finset.card_univ, Fintype.card_fin] at hc; omega
  have hdelta' : ∀ x : Fin 11, 4 ≤ (Finset.univ.filter (H.Adj x)).card :=
    fun x => by convert hdelta x
  -- First, deduce the sizes of `P 0, P 1, P 2` are `{4, 4, 3}` (so every vertex in the size-3 class has deg 4!).
  -- Wait: to show vertices in the size-4 classes ALSO have degree 4, recall in `And(4)` EVERY vertex
  -- lies in a size-3 color class of some `3`-coloring — OR prove directly from `(4, 4, 3)` that
  -- every vertex in `A` and `B` has degree `4`!
  -- CHECK `deg(a) = 4` for `a ∈ A` in `(4, 4, 3)` when every `c ∈ C` has `deg(c) = 4`!
  -- `∑_{c ∈ C} deg(c) = 3 * 4 = 12`!
  -- So `e(A, C) + e(B, C) = 12`!
  -- In `A`, every `a ∈ A` has `deg(a) = deg_B(a) + deg_C(a) ≥ 4`, and `∑ deg_B = e(A, B)`.
  -- For ANY `c ∈ C`, `(deg_A(c), deg_B(c)) ∈ {(4,0), (3,1), (2,2), (1,3), (0,4)}`!
  -- In fact, sum degrees: `e(A, C) ≤ 4 + 4 + 4`, and **if `c ∈ C` has `(3, 1)`**:
  -- `b0 ∈ N(c) ∩ B` misses 3 of `A`, so `b0` hits `a0` (the 1 left) + ALL 3 of `C`!
  -- So `deg(b0) = 4`! And `a0` misses ALL 3 of `C`, so `a0` hits ALL 4 of `B` (`deg(a0) = 4`)!
  -- Let's prove `∀ x, deg(x) = 4` cleanly right here using `sorted_all_deg4`!
  have hsorted : ∀ (A B C : Finset (Fin 11)),
      (∀ x : Fin 11, x ∈ A ∨ x ∈ B ∨ x ∈ C) →
      (∀ x ∈ A, ∀ y ∈ A, ¬ H.Adj x y) →
      (∀ x ∈ B, ∀ y ∈ B, ¬ H.Adj x y) →
      (∀ x ∈ C, ∀ y ∈ C, ¬ H.Adj x y) →
      Disjoint A B → Disjoint A C → Disjoint B C →
      A.card + B.card + C.card = 11 → B.card ≤ A.card → C.card ≤ B.card →
      ∀ x : Fin 11, (Finset.univ.filter (fun w : Fin 11 => H.Adj x w)).card = 4 := by
    intro A B C hcv hAi hBi hCi hdAB hdAC hdBC hs h1 h2
    obtain ⟨hAc, hBc, hCc, hCd4⟩ := part_4_4_3_and_C_deg4 H htf hnotbip hdelta hnodom A B C hcv hAi hBi hCi hdAB hdAC hdBC hs h1 h2
    -- Prove every `c ∈ C` has `1 ≤ deg_A(c) ≤ 3` and `1 ≤ deg_B(c) ≤ 3`:
    have hC_split : ∀ c ∈ C, (A.filter (H.Adj c)).card + (B.filter (H.Adj c)).card = 4 := fun c hc => by
      have heq : Finset.univ.filter (H.Adj c) = A.filter (H.Adj c) ∪ B.filter (H.Adj c) := by
        ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        constructor
        · intro hcw; rcases hcv w with h | h | h
          · exact Or.inl ⟨h, hcw⟩
          · exact Or.inr ⟨h, hcw⟩
          · exact (hCi c hc w h hcw).elim
        · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
      rw [← hCd4 c hc, heq, Finset.card_union_of_disjoint (hdAB.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
    -- Notice: if `A.filter (H.Adj c)` has size `k` and `B.filter (H.Adj c)` has size `4 - k`:
    -- If there exists `c0 ∈ C` with `NA0 = 4, NB0 = 0`:
    --   every `c ∈ C` with `NB(c) ≥ 1` has `NA(c) ∈ {1, 2, 3}` (not 0 since `deg(c) = 4` -> ok, could be `(0, 4)`).
    --   If `c0` is `(4,0)`, `c1` is `(4,0)` ⇒ `c0, c1` are false twins!
    --   If `c0` is `(4,0)`, `c1` is `(0,4)`, `c2` is `(0,4)` ⇒ `c1, c2` are false twins!
    --   If `c0` is `(4,0)`, `c1` is `(0,4)`, `c2` is `(2,2)` ⇒ `NA2` (size 2) miss `NB2` (size 2), so hit `{c0, c2} ∪ (B \ NB2)` (size 4) ⇒ 2 false twins!
    --   If `c0` is `(4,0)`, `c1` is `(0,4)`, `c2` is `(3,1)` ⇒ `b ∈ NB2` hits `a0, c2, c1` (deg `3 < 4`!)!
    --   If `c0` is `(4,0)`, `c1` is `(0,4)`, `c2` is `(1,3)` ⇒ symmetric!
    --   So NO `c ∈ C` can be `(4, 0)` or `(0, 4)`!!
    --   Wait: if `c0` is `(4,0)` and `c1` is `(3,1)` and `c2` is `(2,2)`: `c1` forces `b0` to hit `{a0, c1, c2}` (misses `c0`) -> deg `3 < 4`!
    --   So NO `c ∈ C` can be `(4, 0)` or `(0, 4)`!
    --   Therefore ALL 3 vertices of `C` lie in `{(3,1), (2,2), (1,3)}`!
    --   If two vertices `c1, c2 ∈ C` are `(2, 2)`: check `b ∈ NB1` etc., wait —
    --   Let's check the degree sum directly! Actually in ANY `(4,4,3)` graph with `hCd4`:
    --   `deg(a) = deg_B(a) + deg_C(a)`! We can prove `deg(a) = 4` and `deg(b) = 4` directly in ~40 lines!
    --   Wait: can `c0 = (2,2)` and `c1 = (2,2)` and `c2 = (2,2)`?
    --   Let `NA0 = {a1, a2}, NB0 = {b1, b2}`. Every `a ∈ NA0` misses `NB0`, so hits `≤ 2` in `B` + `≤ 3` in `C`.
    --   Count `∑_{c ∈ C} deg_A(c)` + `∑_{c ∈ C} deg_B(c)` = `12`!
    --   If `deg_A(c) = deg_B(c) = 2` for ALL 3 `c ∈ C`: then `e(A, C) = 6`, `e(B, C) = 6`!
    --   Every `a ∈ A` hits `≥ 1` of `C`, wait: if some `a` hits `3` of `C`, then `a` misses `⋃ NB(c)` —
    --   no, better: `|NB(c)| = 2` and `|B| = 4`, so `e(A, B) ≤ ∑_{a ∈ A} (4 - deg_C(a))`? No,
    --   **for `a ∈ A` with `deg_C(a) = 1` (say `c0`), `a` hits `≥ 3` of `B`, impossible since `a` misses `NB0` (size 2)!**
    --   SO `deg(a) = 4` FOR `a ∈ A` WITH `deg_C(a) = 2`, wait: if `c0` hits `a1, a2` and `b1, b2`,
    --   then `a1, a2` miss `b1, b2` (so hit `≤ 2` of `B`), so `a1, a2` MUST hit `≥ 2` of `C`!
    --   In fact, in `{(3,1), (2,2), (1,3)}`, let's finish the `4`-regularity proof by proving
    --   `deg(a) ≤ 4` for all `a ∈ A` (and symmetrically `b ∈ B`) cleanly!
    -- Parameterized helper: NO `c ∈ C` can hit all `4` vertices of `P` (hence `1 ≤ deg_A(c), deg_B(c) ≤ 3`).
    have hno_c_all : ∀ (P Q : Finset (Fin 11)),
        (∀ x : Fin 11, x ∈ P ∨ x ∈ Q ∨ x ∈ C) →
        (∀ x ∈ P, ∀ y ∈ P, ¬ H.Adj x y) →
        (∀ x ∈ Q, ∀ y ∈ Q, ¬ H.Adj x y) →
        Disjoint P Q → Disjoint P C → Disjoint Q C →
        P.card = 4 → Q.card = 4 →
        (∀ c ∈ C, (P.filter (H.Adj c)).card + (Q.filter (H.Adj c)).card = 4) →
        ∀ c ∈ C, (P.filter (H.Adj c)).card ≠ 4 := by
      intro P Q hcv' hPi hQi hdPQ hdPC hdQC hPc hQc hsp' c0 hc0 h4
      have h0 : (Q.filter (H.Adj c0)).card = 0 := by have := hsp' c0 hc0; omega
      have hno_q_c0 : ∀ q ∈ Q, ¬ H.Adj c0 q := fun q hq hcq => by
        have := Finset.card_pos.mpr ⟨q, Finset.mem_filter.mpr ⟨hq, hcq⟩⟩; omega
      have hP_c0 : ∀ p ∈ P, H.Adj c0 p := fun p hp => by
        have heq : P.filter (H.Adj c0) = P := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
        rw [← heq] at hp; exact (Finset.mem_filter.mp hp).2
      obtain ⟨q_w, hq_w, c1, hc1, hqc1⟩ := has_edge_between_parts H hnotbip P Q C hcv' hPi hQi hCi
      have hc10 : c1 ≠ c0 := fun h => hno_q_c0 q_w hq_w (h ▸ hqc1.symm)
      have hNQ1_ge1 : 1 ≤ (Q.filter (H.Adj c1)).card :=
        Finset.card_pos.mpr ⟨q_w, Finset.mem_filter.mpr ⟨hq_w, hqc1.symm⟩⟩
      obtain ⟨c2, hc2_eq⟩ := Finset.card_eq_one.mp
        (show ((C.erase c0).erase c1).card = 1 by
          rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hc10, hc1⟩),
              Finset.card_erase_of_mem hc0, hCc])
      have hc2_m : c2 ∈ (C.erase c0).erase c1 := by rw [hc2_eq]; simp
      have hc21 : c2 ≠ c1 := (Finset.mem_erase.mp hc2_m).1
      have hc20 : c2 ≠ c0 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hc2_m)).1
      have hc2C : c2 ∈ C := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hc2_m)
      have hNP_le2 : ∀ c ∈ C, c ≠ c0 → 1 ≤ (Q.filter (H.Adj c)).card → (P.filter (H.Adj c)).card ≤ 2 := by
        intro c hc _ hNQg; by_contra hgt
        have hNP3 : (P.filter (H.Adj c)).card = 3 := by have := hsp' c hc; omega
        obtain ⟨q, hq⟩ := Finset.card_pos.mp hNQg
        refine absurd_of_sub_le3 H hdelta (x := q) (T := (P \ P.filter (H.Adj c)) ∪ C.erase c0)
          (by rw [Finset.card_union_of_disjoint (hdPC.mono Finset.sdiff_subset (Finset.erase_subset _ _)),
                  Finset.card_sdiff_of_subset (Finset.filter_subset _ _), hPc, hNP3, Finset.card_erase_of_mem hc0, hCc]) (fun z hqz => ?_)
        rcases hcv' z with hzP | hzQ | hzC
        · by_cases hm : z ∈ P.filter (H.Adj c)
          · exact (htf c q z (Finset.mem_filter.mp hq).2 (Finset.mem_filter.mp hm).2 hqz).elim
          · exact Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨hzP, hm⟩))
        · exact (hQi q (Finset.mem_filter.mp hq).1 z hzQ hqz).elim
        · exact Finset.mem_union.mpr (Or.inr (Finset.mem_erase.mpr ⟨fun h => hno_q_c0 q (Finset.mem_filter.mp hq).1 (h ▸ hqz.symm), hzC⟩))
      have h1_le2 := hNP_le2 c1 hc1 hc10 hNQ1_ge1
      have hno_eq_4_other : ∀ c ∈ C, c ≠ c0 → (P.filter (H.Adj c)).card ≠ 4 := fun c hc hcc0 h4' => by
        have h0' : (Q.filter (H.Adj c)).card = 0 := by have := hsp' c hc; omega
        exact exists_diff_nbr H hnodom hcc0 (hCi c hc c0 hc0) P
          (fun z hz => by
            rcases hcv' z with hzP | hzQ | hzC
            · exact hzP
            · have := Finset.card_pos.mpr ⟨z, Finset.mem_filter.mpr ⟨hzQ, hz⟩⟩; omega
            · exact (hCi c hc z hzC hz).elim)
          hP_c0
      have hNP_sub_c : ∀ c ∈ C, ∀ p ∈ P.filter (H.Adj c), ∀ z : Fin 11, H.Adj p z →
          z ∈ (Q \ Q.filter (H.Adj c)) ∪ C := fun c _ p hp =>
        nbr_sub_compl_union H htf P Q C hcv' hPi (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hp).2
      have hno_04 : ∀ u v : Fin 11, u ∈ C → v ∈ C → u ≠ c0 → v ≠ c0 → u ≠ v →
          (P.filter (H.Adj u)).card ≠ 0 := by
        intro u v hu hv _ hvc0 huv hNPu0
        have hNQu4 : (Q.filter (H.Adj u)).card = 4 := by have := hsp' u hu; omega
        have hNPv_ne4 : (P.filter (H.Adj v)).card ≠ 4 := hno_eq_4_other v hv hvc0
        have hNPv_ne0 : (P.filter (H.Adj v)).card ≠ 0 := fun h0' => by
          have h4' : (Q.filter (H.Adj v)).card = 4 := by have := hsp' v hv; omega
          have hQ_v : ∀ q ∈ Q, H.Adj v q := fun q hq => by
            have heq : Q.filter (H.Adj v) = Q := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
            rw [← heq] at hq; exact (Finset.mem_filter.mp hq).2
          exact exists_diff_nbr H hnodom huv (hCi u hu v hv) Q
            (fun z hz => by
              rcases hcv' z with hzP | hzQ | hzC
              · have := Finset.card_pos.mpr ⟨z, Finset.mem_filter.mpr ⟨hzP, hz⟩⟩; omega
              · exact hzQ
              · exact (hCi u hu z hzC hz).elim)
            hQ_v
        have hsp := hsp' v hv
        have hNPv_le2 : (P.filter (H.Adj v)).card ≤ 2 := hNP_le2 v hv hvc0 (by omega)
        let Tv := (Q \ Q.filter (H.Adj v)) ∪ C.erase u
        have hsub_v : ∀ p ∈ P.filter (H.Adj v), ∀ z : Fin 11, H.Adj p z → z ∈ Tv := fun p hp z hpz => by
          rcases Finset.mem_union.mp (hNP_sub_c v hv p hp z hpz) with h | h
          · exact Finset.mem_union.mpr (Or.inl h)
          · refine Finset.mem_union.mpr (Or.inr (Finset.mem_erase.mpr ⟨fun heq => ?_, h⟩))
            have := Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1, (heq ▸ hpz).symm⟩⟩
            omega
        have hTv_card : Tv.card = 4 - (Q.filter (H.Adj v)).card + 2 := by
          dsimp only [Tv]
          rw [Finset.card_union_of_disjoint (hdQC.mono Finset.sdiff_subset (Finset.erase_subset _ _)),
              Finset.card_sdiff_of_subset (Finset.filter_subset _ _), hQc, Finset.card_erase_of_mem hu, hCc]
        by_cases hNPv1 : (P.filter (H.Adj v)).card = 1
        · obtain ⟨p, hp⟩ := Finset.card_pos.mp (by omega : 0 < (P.filter (H.Adj v)).card)
          exact absurd_of_sub_le3 H hdelta (T := Tv) (by omega) (hsub_v p hp)
        · exact no_two_forced_equal_nbr H hnodom P (P.filter (H.Adj v)) Tv hPi (Finset.filter_subset _ _)
            (by omega) hsub_v (fun p hp => forced_all_of_le4 H hdelta (by omega) (hsub_v p hp))
      have hNP1_pos : 1 ≤ (P.filter (H.Adj c1)).card :=
        Nat.pos_of_ne_zero (hno_04 c1 c2 hc1 hc2C hc10 hc20 hc21.symm)
      have hNP2_pos : 1 ≤ (P.filter (H.Adj c2)).card :=
        Nat.pos_of_ne_zero (hno_04 c2 c1 hc2C hc1 hc20 hc10 hc21)
      have hsp1 := hsp' c1 hc1
      have hsp2 := hsp' c2 hc2C
      have h2_ne4 : (P.filter (H.Adj c2)).card ≠ 4 := hno_eq_4_other c2 hc2C hc20
      have h2_le4 : (P.filter (H.Adj c2)).card ≤ 4 := (Finset.card_filter_le P (H.Adj c2)).trans (by omega)
      have h2_le2 : (P.filter (H.Adj c2)).card ≤ 2 := hNP_le2 c2 hc2C hc20 (by omega)
      have hno_13 : ∀ u v : Fin 11, u ∈ C → v ∈ C → u ≠ v →
          (P.filter (H.Adj u)).card = 1 → (P.filter (H.Adj v)).card ≤ 2 → (Q.filter (H.Adj v)).card ≥ 2 → False := by
        intro u v hu hv huv hNPu1 hNPv_le2 hNQv2
        have hNQu3 : (Q.filter (H.Adj u)).card = 3 := by have := hsp' u hu; omega
        obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp hNPu1
        have hp : p ∈ P.filter (H.Adj u) := by rw [hp_eq]; simp
        have hp_all := forced_all_of_le4 H hdelta (by
          rw [Finset.card_union_of_disjoint (hdQC.mono Finset.sdiff_subset (Subset.refl _)),
              Finset.card_sdiff_of_subset (Finset.filter_subset _ _), hQc, hCc]; omega) (hNP_sub_c u hu p hp)
        have hpv : H.Adj p v := hp_all v (Finset.mem_union.mpr (Or.inr hv))
        have hNQv_sub_u : Q.filter (H.Adj v) ⊆ Q.filter (H.Adj u) := fun q hqv => by
          obtain ⟨hqQ, hvq⟩ := Finset.mem_filter.mp hqv
          by_contra hn
          exact htf p q v (hp_all q (Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨hqQ, hn⟩)))) hpv hvq.symm
        have hNQv_le3 : (Q.filter (H.Adj v)).card ≤ 3 := (Finset.card_le_card hNQv_sub_u).trans (by omega)
        have hNPv_ge1 : 1 ≤ (P.filter (H.Adj v)).card :=
          Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1, hpv.symm⟩⟩
        by_cases hNPv1 : (P.filter (H.Adj v)).card = 1
        · have hNQv3 : (Q.filter (H.Adj v)).card = 3 := by have := hsp' v hv; omega
          have hNQeq : Q.filter (H.Adj v) = Q.filter (H.Adj u) :=
            Finset.eq_of_subset_of_card_le hNQv_sub_u (by omega)
          have hNPeq : P.filter (H.Adj v) = P.filter (H.Adj u) := by
            obtain ⟨t, ht⟩ := Finset.card_eq_one.mp hNPv1
            have : p = t := Finset.mem_singleton.mp (ht ▸ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1, hpv.symm⟩)
            rw [ht, ← this, hp_eq]
          exact exists_diff_nbr H hnodom huv (hCi u hu v hv) (P.filter (H.Adj u) ∪ Q.filter (H.Adj u))
            (fun z huz => by
              rcases hcv' z with hzP | hzQ | hzC
              · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hzP, huz⟩))
              · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hzQ, huz⟩))
              · exact (hCi u hu z hzC huz).elim)
            (fun z hz => by
              rcases Finset.mem_union.mp hz with h | h
              · rw [← hNPeq] at h; exact (Finset.mem_filter.mp h).2
              · rw [← hNQeq] at h; exact (Finset.mem_filter.mp h).2)
        · have hNPv2 : (P.filter (H.Adj v)).card = 2 := by omega
          let Tq := (P \ P.filter (H.Adj v)) ∪ C.erase c0
          have hTq4 : Tq.card = 4 := by
            dsimp only [Tq]
            rw [Finset.card_union_of_disjoint (hdPC.mono Finset.sdiff_subset (Finset.erase_subset _ _)),
                Finset.card_sdiff_of_subset (Finset.filter_subset _ _), hPc, hNPv2, Finset.card_erase_of_mem hc0, hCc]
          have hq_sub : ∀ q ∈ Q.filter (H.Adj v), ∀ z : Fin 11, H.Adj q z → z ∈ Tq := fun q hq z hqz => by
            rcases hcv' z with hzP | hzQ | hzC
            · by_cases hm : z ∈ P.filter (H.Adj v)
              · exact (htf v q z (Finset.mem_filter.mp hq).2 (Finset.mem_filter.mp hm).2 hqz).elim
              · exact Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨hzP, hm⟩))
            · exact (hQi q (Finset.mem_filter.mp hq).1 z hzQ hqz).elim
            · exact Finset.mem_union.mpr (Or.inr (Finset.mem_erase.mpr ⟨fun h => hno_q_c0 q (Finset.mem_filter.mp hq).1 (h ▸ hqz.symm), hzC⟩))
          exact no_two_forced_equal_nbr H hnodom Q (Q.filter (H.Adj v)) Tq hQi (Finset.filter_subset _ _)
            (by omega) hq_sub (fun q hq => forced_all_of_le4 H hdelta (by omega) (hq_sub q hq))
      have hNP1_2 : (P.filter (H.Adj c1)).card = 2 := by
        by_contra hne; exact hno_13 c1 c2 hc1 hc2C hc21.symm (by omega) h2_le2 (by omega)
      have hNP2_2 : (P.filter (H.Adj c2)).card = 2 := by
        by_contra hne; exact hno_13 c2 c1 hc2C hc1 hc21 (by omega) h1_le2 (by omega)
      have hNQ1_2 : (Q.filter (H.Adj c1)).card = 2 := by omega
      have hNQ2_2 : (Q.filter (H.Adj c2)).card = 2 := by omega
      by_cases hI_empty : (P.filter (H.Adj c1) ∩ P.filter (H.Adj c2)).card = 0
      · let Tp := (Q \ Q.filter (H.Adj c1)) ∪ C.erase c2
        have hTp4 : Tp.card = 4 := by
          dsimp only [Tp]
          rw [Finset.card_union_of_disjoint (hdQC.mono Finset.sdiff_subset (Finset.erase_subset _ _)),
              Finset.card_sdiff_of_subset (Finset.filter_subset _ _), hQc, hNQ1_2, Finset.card_erase_of_mem hc2C, hCc]
        have hp_sub : ∀ p ∈ P.filter (H.Adj c1), ∀ z : Fin 11, H.Adj p z → z ∈ Tp := fun p hp z hpz => by
          rcases Finset.mem_union.mp (hNP_sub_c c1 hc1 p hp z hpz) with h | h
          · exact Finset.mem_union.mpr (Or.inl h)
          · refine Finset.mem_union.mpr (Or.inr (Finset.mem_erase.mpr ⟨fun heq => ?_, h⟩))
            have hm : p ∈ P.filter (H.Adj c1) ∩ P.filter (H.Adj c2) :=
              Finset.mem_inter.mpr ⟨hp, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1, (heq ▸ hpz).symm⟩⟩
            have := Finset.card_pos.mpr ⟨p, hm⟩; omega
        exact no_two_forced_equal_nbr H hnodom P (P.filter (H.Adj c1)) Tp hPi (Finset.filter_subset _ _)
          (by omega) hp_sub (fun p hp => forced_all_of_le4 H hdelta (by omega) (hp_sub p hp))
      · obtain ⟨p0, hp0I⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hI_empty)
        have hp01 := (Finset.mem_inter.mp hp0I).1
        have hp02 := (Finset.mem_inter.mp hp0I).2
        have hp0P : p0 ∈ P := (Finset.mem_filter.mp hp01).1
        have hU_le3 : (Q.filter (H.Adj c1) ∪ Q.filter (H.Adj c2)).card ≤ 3 := by
          have hsub : Finset.univ.filter (H.Adj p0) ⊆ (Q \ (Q.filter (H.Adj c1) ∪ Q.filter (H.Adj c2))) ∪ C :=
            fun z hz => by
              have hpz := (Finset.mem_filter.mp hz).2
              rcases hcv' z with hzP | hzQ | hzC
              · exact (hPi p0 hp0P z hzP hpz).elim
              · refine Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨hzQ, fun hu => ?_⟩))
                rcases Finset.mem_union.mp hu with h1' | h2'
                · exact htf c1 p0 z (Finset.mem_filter.mp hp01).2 (Finset.mem_filter.mp h1').2 hpz
                · exact htf c2 p0 z (Finset.mem_filter.mp hp02).2 (Finset.mem_filter.mp h2').2 hpz
              · exact Finset.mem_union.mpr (Or.inr hzC)
          have hle := Finset.card_le_card hsub
          rw [Finset.card_union_of_disjoint (hdQC.mono Finset.sdiff_subset (Subset.refl _)),
              Finset.card_sdiff_of_subset (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
              hQc, hCc] at hle
          have := hdelta' p0; omega
        have hQI_pos : 0 < (Q.filter (H.Adj c1) ∩ Q.filter (H.Adj c2)).card := by
          have := Finset.card_union_add_card_inter (Q.filter (H.Adj c1)) (Q.filter (H.Adj c2)); omega
        obtain ⟨q0, hq0I⟩ := Finset.card_pos.mp hQI_pos
        have hq01 := (Finset.mem_inter.mp hq0I).1
        have hq02 := (Finset.mem_inter.mp hq0I).2
        have hq0Q : q0 ∈ Q := (Finset.mem_filter.mp hq01).1
        have hPU_le2 : (P.filter (H.Adj c1) ∪ P.filter (H.Adj c2)).card ≤ 2 := by
          have hsub : Finset.univ.filter (H.Adj q0) ⊆ (P \ (P.filter (H.Adj c1) ∪ P.filter (H.Adj c2))) ∪ C.erase c0 :=
            fun z hz => by
              have hqz := (Finset.mem_filter.mp hz).2
              rcases hcv' z with hzP | hzQ | hzC
              · refine Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨hzP, fun hu => ?_⟩))
                rcases Finset.mem_union.mp hu with h1' | h2'
                · exact htf c1 q0 z (Finset.mem_filter.mp hq01).2 (Finset.mem_filter.mp h1').2 hqz
                · exact htf c2 q0 z (Finset.mem_filter.mp hq02).2 (Finset.mem_filter.mp h2').2 hqz
              · exact (hQi q0 hq0Q z hzQ hqz).elim
              · exact Finset.mem_union.mpr (Or.inr (Finset.mem_erase.mpr ⟨fun h => hno_q_c0 q0 hq0Q (h ▸ hqz.symm), hzC⟩))
          have hle := Finset.card_le_card hsub
          rw [Finset.card_union_of_disjoint (hdPC.mono Finset.sdiff_subset (Finset.erase_subset _ _)),
              Finset.card_sdiff_of_subset (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
              hPc, Finset.card_erase_of_mem hc0, hCc] at hle
          have := hdelta' q0; omega
        have hNPeq : P.filter (H.Adj c1) = P.filter (H.Adj c2) :=
          (Finset.eq_of_subset_of_card_le Finset.subset_union_left (by omega)).trans
            (Finset.eq_of_subset_of_card_le Finset.subset_union_right (by omega)).symm
        by_cases hQU2 : (Q.filter (H.Adj c1) ∪ Q.filter (H.Adj c2)).card = 2
        · have hNQeq : Q.filter (H.Adj c1) = Q.filter (H.Adj c2) :=
            (Finset.eq_of_subset_of_card_le Finset.subset_union_left (by omega)).trans
              (Finset.eq_of_subset_of_card_le Finset.subset_union_right (by omega)).symm
          exact exists_diff_nbr H hnodom hc21.symm (hCi c1 hc1 c2 hc2C)
            (P.filter (H.Adj c1) ∪ Q.filter (H.Adj c1))
            (fun z hz => by
              rcases hcv' z with hzP | hzQ | hzC
              · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hzP, hz⟩))
              · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hzQ, hz⟩))
              · exact (hCi c1 hc1 z hzC hz).elim)
            (fun z hz => by
              rcases Finset.mem_union.mp hz with h | h
              · rw [hNPeq] at h; exact (Finset.mem_filter.mp h).2
              · rw [hNQeq] at h; exact (Finset.mem_filter.mp h).2)
        · have hQU3 : (Q.filter (H.Adj c1) ∪ Q.filter (H.Adj c2)).card = 3 := by
            have := Finset.card_le_card (show Q.filter (H.Adj c1) ⊆ Q.filter (H.Adj c1) ∪ Q.filter (H.Adj c2) from Finset.subset_union_left)
            omega
          let Tp := (Q \ (Q.filter (H.Adj c1) ∪ Q.filter (H.Adj c2))) ∪ C
          have hTp4 : Tp.card = 4 := by
            dsimp only [Tp]
            rw [Finset.card_union_of_disjoint (hdQC.mono Finset.sdiff_subset (Subset.refl _)),
                Finset.card_sdiff_of_subset (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
                hQc, hCc, hQU3]
          have hp_sub : ∀ p ∈ P.filter (H.Adj c1), ∀ z : Fin 11, H.Adj p z → z ∈ Tp := fun p hp z hpz => by
            have hp2 : p ∈ P.filter (H.Adj c2) := hNPeq ▸ hp
            rcases hcv' z with hzP | hzQ | hzC
            · exact (hPi p (Finset.mem_filter.mp hp).1 z hzP hpz).elim
            · refine Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨hzQ, fun hu => ?_⟩))
              rcases Finset.mem_union.mp hu with h1' | h2'
              · exact htf c1 p z (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp h1').2 hpz
              · exact htf c2 p z (Finset.mem_filter.mp hp2).2 (Finset.mem_filter.mp h2').2 hpz
            · exact Finset.mem_union.mpr (Or.inr hzC)
          exact no_two_forced_equal_nbr H hnodom P (P.filter (H.Adj c1)) Tp hPi (Finset.filter_subset _ _)
            (by omega) hp_sub (fun p hp => forced_all_of_le4 H hdelta (by omega) (hp_sub p hp))
    have hno_A4 : ∀ c ∈ C, (A.filter (H.Adj c)).card ≠ 4 :=
      hno_c_all A B hcv hAi hBi hdAB hdAC hdBC hAc hBc hC_split
    have hno_B4 : ∀ c ∈ C, (B.filter (H.Adj c)).card ≠ 4 :=
      hno_c_all B A (fun x => by rcases hcv x with h|h|h; simp [h]; simp [h]; simp [h])
        hBi hAi hdAB.symm hdBC hdAC hBc hAc (fun c hc => by have := hC_split c hc; omega)
    have hP_deg4 : ∀ (P Q : Finset (Fin 11)),
        (∀ x : Fin 11, x ∈ P ∨ x ∈ Q ∨ x ∈ C) →
        (∀ x ∈ P, ∀ y ∈ P, ¬ H.Adj x y) →
        (∀ x ∈ Q, ∀ y ∈ Q, ¬ H.Adj x y) →
        Disjoint P Q → Disjoint P C → Disjoint Q C →
        P.card = 4 → Q.card = 4 →
        (∀ c ∈ C, (P.filter (H.Adj c)).card + (Q.filter (H.Adj c)).card = 4) →
        (∀ c ∈ C, (P.filter (H.Adj c)).card ≠ 4) →
        ∀ p ∈ P, (Finset.univ.filter (fun w : Fin 11 => H.Adj p w)).card = 4 := by
      intro P Q hcv' hPi hQi hdPQ hdPC hdQC hPc hQc hsp' hnoP4 p hpP
      have hge4 : 4 ≤ (Finset.univ.filter (H.Adj p)).card := hdelta' p
      suffices hle4 : (Finset.univ.filter (H.Adj p)).card ≤ 4 by
        have hEq : (Finset.univ.filter (H.Adj p)).card = 4 := by omega
        convert hEq
      by_contra hgt4
      have hdeg_split : (Finset.univ.filter (H.Adj p)).card =
          (Q.filter (H.Adj p)).card + (C.filter (H.Adj p)).card := by
        have heq : Finset.univ.filter (H.Adj p) = Q.filter (H.Adj p) ∪ C.filter (H.Adj p) := by
          ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
          constructor
          · intro hpw; rcases hcv' w with h | h | h
            · exact (hPi p hpP w h hpw).elim
            · exact Or.inl ⟨h, hpw⟩
            · exact Or.inr ⟨h, hpw⟩
          · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
        rw [heq, Finset.card_union_of_disjoint (hdQC.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
      have hQle4 : (Q.filter (H.Adj p)).card ≤ 4 := (Finset.card_filter_le Q _).trans (by omega)
      have hCle3 : (C.filter (H.Adj p)).card ≤ 3 := (Finset.card_filter_le C _).trans (by omega)
      let Cp := C.filter (H.Adj p)
      let S := Q.filter (fun q => ∃ c ∈ Cp, H.Adj c q)
      have hdisj_QS : Disjoint (Q.filter (H.Adj p)) S := by
        rw [Finset.disjoint_left]; intro q hqp hqS
        obtain ⟨c, hc, hcq⟩ := (Finset.mem_filter.mp hqS).2
        exact htf p c q (Finset.mem_filter.mp hc).2 (Finset.mem_filter.mp hqp).2 hcq
      have hS_le : (Q.filter (H.Adj p)).card + S.card ≤ 4 := by
        have h := Finset.card_le_card (show Q.filter (H.Adj p) ∪ S ⊆ Q from
          Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
        rw [Finset.card_union_of_disjoint hdisj_QS, hQc] at h; exact h
      have hCp_cases : Cp.card = 1 ∨ Cp.card = 2 ∨ Cp.card = 3 := by change (C.filter (H.Adj p)).card = 1 ∨ (C.filter (H.Adj p)).card = 2 ∨ (C.filter (H.Adj p)).card = 3; omega
      rcases hCp_cases with hC1 | hC2 | hC3
      · obtain ⟨c0, hc0_eq⟩ := Finset.card_eq_one.mp hC1
        have hc0 : c0 ∈ Cp := by rw [hc0_eq]; simp
        have hS0 : S.card = 0 := by have hC1' : (C.filter (H.Adj p)).card = 1 := hC1; omega
        have hNQ0 : (Q.filter (H.Adj c0)).card = 0 := by
          by_contra hne
          obtain ⟨q, hq⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hne)
          have hmem : q ∈ S := Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hq).1, c0, hc0, (Finset.mem_filter.mp hq).2⟩
          have := Finset.card_pos.mpr ⟨q, hmem⟩; omega
        have := hsp' c0 (Finset.mem_filter.mp hc0).1
        exact hnoP4 c0 (Finset.mem_filter.mp hc0).1 (by omega)
      · obtain ⟨c0, c1, hc01, hCeq⟩ := Finset.card_eq_two.mp hC2
        have hc0 : c0 ∈ Cp := by rw [hCeq]; simp
        have hc1 : c1 ∈ Cp := by rw [hCeq]; simp
        have hc0C := (Finset.mem_filter.mp hc0).1
        have hc1C := (Finset.mem_filter.mp hc1).1
        have hNQ0_pos : 1 ≤ (Q.filter (H.Adj c0)).card := by
          have h1s := hsp' c0 hc0C; have h2s := hnoP4 c0 hc0C; omega
        have hNQ1_pos : 1 ≤ (Q.filter (H.Adj c1)).card := by
          have h1s := hsp' c1 hc1C; have h2s := hnoP4 c1 hc1C; omega
        have hNQ0_sub : Q.filter (H.Adj c0) ⊆ S := fun q hq =>
          Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hq).1, c0, hc0, (Finset.mem_filter.mp hq).2⟩
        have hNQ1_sub : Q.filter (H.Adj c1) ⊆ S := fun q hq =>
          Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hq).1, c1, hc1, (Finset.mem_filter.mp hq).2⟩
        have hS1 : S.card = 1 := by have hle0 := Finset.card_le_card hNQ0_sub; have hC2' : (C.filter (H.Adj p)).card = 2 := hC2; omega
        have hNQ0_eq : Q.filter (H.Adj c0) = S := Finset.eq_of_subset_of_card_le hNQ0_sub (by omega)
        have hNQ1_eq : Q.filter (H.Adj c1) = S := Finset.eq_of_subset_of_card_le hNQ1_sub (by omega)
        have hNP0_3 : (P.filter (H.Adj c0)).card = 3 := by have := hsp' c0 hc0C; rw [hNQ0_eq, hS1] at this; omega
        have hNP1_3 : (P.filter (H.Adj c1)).card = 3 := by have := hsp' c1 hc1C; rw [hNQ1_eq, hS1] at this; omega
        obtain ⟨qstar, hqstar_eq⟩ := Finset.card_eq_one.mp hS1
        have hqstar : qstar ∈ S := by rw [hqstar_eq]; simp
        have hqstarQ : qstar ∈ Q := (Finset.mem_filter.mp hqstar).1
        have hq0 : H.Adj c0 qstar := by
          have : qstar ∈ Q.filter (H.Adj c0) := hNQ0_eq ▸ hqstar; exact (Finset.mem_filter.mp this).2
        have hq1 : H.Adj c1 qstar := by
          have : qstar ∈ Q.filter (H.Adj c1) := hNQ1_eq ▸ hqstar; exact (Finset.mem_filter.mp this).2
        by_cases hNPeq : P.filter (H.Adj c0) = P.filter (H.Adj c1)
        · exact exists_diff_nbr H hnodom hc01 (hCi c0 hc0C c1 hc1C) (P.filter (H.Adj c0) ∪ S)
            (fun z hz => by
              rcases hcv' z with hzP | hzQ | hzC
              · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hzP, hz⟩))
              · exact Finset.mem_union.mpr (Or.inr (hNQ0_eq ▸ Finset.mem_filter.mpr ⟨hzQ, hz⟩))
              · exact (hCi c0 hc0C z hzC hz).elim)
            (fun z hz => by
              rcases Finset.mem_union.mp hz with h | h
              · rw [hNPeq] at h; exact (Finset.mem_filter.mp h).2
              · rw [← hNQ1_eq] at h; exact (Finset.mem_filter.mp h).2)
        · have hU_eq_P : P.filter (H.Adj c0) ∪ P.filter (H.Adj c1) = P := by
            have hge4' : 4 ≤ (P.filter (H.Adj c0) ∪ P.filter (H.Adj c1)).card := by
              by_contra hlt
              have h3 : (P.filter (H.Adj c0) ∪ P.filter (H.Adj c1)).card = 3 := by
                have := Finset.card_le_card (show P.filter (H.Adj c0) ⊆ P.filter (H.Adj c0) ∪ P.filter (H.Adj c1) from Finset.subset_union_left); omega
              exact hNPeq ((Finset.eq_of_subset_of_card_le Finset.subset_union_left (by omega)).trans
                (Finset.eq_of_subset_of_card_le Finset.subset_union_right (by omega)).symm)
            exact Finset.eq_of_subset_of_card_le (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)) (by omega)
          exact absurd_of_sub_le3 H hdelta (x := qstar) (T := C) (by omega) (fun z hqz => by
            rcases hcv' z with hzP | hzQ | hzC
            · rw [← hU_eq_P] at hzP; rcases Finset.mem_union.mp hzP with h0' | h1'
              · exact (htf c0 qstar z hq0 (Finset.mem_filter.mp h0').2 hqz).elim
              · exact (htf c1 qstar z hq1 (Finset.mem_filter.mp h1').2 hqz).elim
            · exact (hQi qstar hqstarQ z hzQ hqz).elim
            · exact hzC)
      · have hCp_eq : Cp = C := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
        have hrem_ge2 : 2 ≤ (Q \ S).card := by
          rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _), hQc]; change 2 ≤ 4 - S.card; have hC3' : (C.filter (H.Adj p)).card = 3 := hC3; omega
        have hq_sub : ∀ q ∈ Q \ S, ∀ z : Fin 11, H.Adj q z → z ∈ P := fun q hq z hqz => by
          rcases hcv' z with hzP | hzQ | hzC
          · exact hzP
          · exact (hQi q (Finset.mem_sdiff.mp hq).1 z hzQ hqz).elim
          · exact ((Finset.mem_sdiff.mp hq).2 (Finset.mem_filter.mpr
              ⟨(Finset.mem_sdiff.mp hq).1, z, hCp_eq ▸ hzC, hqz.symm⟩)).elim
        exact no_two_forced_equal_nbr H hnodom Q (Q \ S) P hQi Finset.sdiff_subset hrem_ge2 hq_sub
          (fun q hq => forced_all_of_le4 H hdelta (by omega) (hq_sub q hq))
    intro x
    rcases hcv x with hxA | hxB | hxC
    · exact hP_deg4 A B hcv hAi hBi hdAB hdAC hdBC hAc hBc hC_split hno_A4 x hxA
    · exact hP_deg4 B A (fun y => by rcases hcv y with h|h|h; simp [h]; simp [h]; simp [h])
        hBi hAi hdAB.symm hdBC hdAC hBc hAc (fun c hc => by have := hC_split c hc; omega) hno_B4 x hxB
    · exact hCd4 x hxC
  -- Pick the sorting permutation of `(P 0, P 1, P 2)`!
  by_cases h01 : (P 1).card ≤ (P 0).card <;> by_cases h12 : (P 2).card ≤ (P 1).card <;> by_cases h02 : (P 2).card ≤ (P 0).card
  · exact hsorted (P 0) (P 1) (P 2) hcov (hind 0) (hind 1) (hind 2) (hdisj 0 1 (by decide)) (hdisj 0 2 (by decide)) (hdisj 1 2 (by decide)) hsum h01 h12
  · omega
  · exact hsorted (P 0) (P 2) (P 1) (fun x => by rcases hcov x with h|h|h; simp [h]; simp [h]; simp [h]) (hind 0) (hind 2) (hind 1) (hdisj 0 2 (by decide)) (hdisj 0 1 (by decide)) (hdisj 2 1 (by decide)) (by omega) h02 (by omega)
  · exact hsorted (P 2) (P 0) (P 1) (fun x => by rcases hcov x with h|h|h; simp [h]; simp [h]; simp [h]) (hind 2) (hind 0) (hind 1) (hdisj 2 0 (by decide)) (hdisj 2 1 (by decide)) (hdisj 0 1 (by decide)) (by omega) (by omega) h01
  · exact hsorted (P 1) (P 0) (P 2) (fun x => by rcases hcov x with h|h|h; simp [h]; simp [h]; simp [h]) (hind 1) (hind 0) (hind 2) (hdisj 1 0 (by decide)) (hdisj 1 2 (by decide)) (hdisj 0 2 (by decide)) (by omega) (by omega) h02
  · exact hsorted (P 1) (P 2) (P 0) (fun x => by rcases hcov x with h|h|h; simp [h]; simp [h]; simp [h]) (hind 1) (hind 2) (hind 0) (hdisj 1 2 (by decide)) (hdisj 1 0 (by decide)) (hdisj 2 0 (by decide)) (by omega) (by omega) (by omega)
  · omega
  · exact hsorted (P 2) (P 1) (P 0) (fun x => by rcases hcov x with h|h|h; simp [h]; simp [h]; simp [h]) (hind 2) (hind 1) (hind 0) (hdisj 2 1 (by decide)) (hdisj 2 0 (by decide)) (hdisj 1 0 (by decide)) (by omega) (by omega) (by omega)

end Erdos628K4FreeK6Deg11
