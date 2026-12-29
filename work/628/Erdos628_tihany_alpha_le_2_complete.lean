import Mathlib

/-!
# Erdős Problem #628 — Complete Proof of the Erdős–Lovász Tihany Conjecture for α(G) ≤ 2
(Balogh–Kostochka–Prince–Stiebitz 2009, ALL , b ≥ 2, ALL 
 ∈ ℕ)

**Main Theorem (erdos_lovasz_tihany_alpha_le_2):**
For EVERY  ≥ 2,  ≥ 2, and EVERY 
 ∈ ℕ, let G be a graph on Fin n with
- ¬ G.Colorable (a + b - 2) (χ(G) ≥ a + b - 1),
- G.CliqueFree (a + b - 1) (ω(G) < a + b - 1),
- α(G) ≤ 2 (no independent set of size 3).

Then V(G) partitions into S ⊔ Sᶜ such that:
  ¬ (G.induce {v | v ∈ S}).Colorable (a - 1) AND
  ¬ (G.induce {v | v ∉ S}).Colorable (b - 1).

Pure-math, all (a, b), all-
, standard Lean 4 axioms only.
-/

open SimpleGraph Finset
open scoped Classical

namespace Erdos628TihanyAlphaLe2


/-- A matching of a graph `H` on `Fin n`, represented as an involution `f : Fin n → Fin n`
    mapping each matched vertex to its partner and fixing every unmatched vertex. -/
structure Matching {n : ℕ} (H : SimpleGraph (Fin n)) where
  fn : Fin n → Fin n
  invol : ∀ x, fn (fn x) = x
  adj_of_ne : ∀ x, fn x ≠ x → H.Adj x (fn x)

/-- The set of matched vertices of a matching `f`. -/
def matched {n : ℕ} {H : SimpleGraph (Fin n)} (f : Matching H) : Finset (Fin n) :=
  Finset.univ.filter (fun x => f.fn x ≠ x)

/-- The number of matched vertices in any `f`-invariant subset `S` is even. -/
lemma card_matched_inter_even {n : ℕ} {H : SimpleGraph (Fin n)} (f : Matching H)
    (S : Finset (Fin n)) (hinv : ∀ x ∈ S, f.fn x ∈ S) :
    Even (S.filter (fun x => f.fn x ≠ x)).card := by
  let A := S.filter (fun x => f.fn x ≠ x)
  let A1 := A.filter (fun x => x < f.fn x)
  let A2 := A.filter (fun x => f.fn x < x)
  have hdisj : Disjoint A1 A2 := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have h1 := (Finset.mem_filter.mp hx1).2
    have h2 := (Finset.mem_filter.mp hx2).2
    exact lt_asymm h1 h2
  have hunion : A1 ∪ A2 = A := by
    ext x
    simp only [A1, A2, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hx
      have hne : f.fn x ≠ x := (Finset.mem_filter.mp hx).2
      rcases lt_or_gt_of_ne hne with h | h
      · right; exact ⟨hx, h⟩
      · left; exact ⟨hx, h⟩
  have hbij : A1.card = A2.card := by
    refine Finset.card_bij (fun x _ => f.fn x) ?_ ?_ ?_
    · intro x hx
      have hxA : x ∈ A := (Finset.mem_filter.mp hx).1
      have hlt : x < f.fn x := (Finset.mem_filter.mp hx).2
      have hxS : x ∈ S := (Finset.mem_filter.mp hxA).1
      have hfxS : f.fn x ∈ S := hinv x hxS
      have hffx : f.fn (f.fn x) ≠ f.fn x := by rw [f.invol]; exact ne_of_lt hlt
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hfxS, hffx⟩, by rw [f.invol]; exact hlt⟩
    · intro x _ y _ hxy
      have := congrArg f.fn hxy
      rwa [f.invol, f.invol] at this
    · intro y hy
      have hyA : y ∈ A := (Finset.mem_filter.mp hy).1
      have hlt : f.fn y < y := (Finset.mem_filter.mp hy).2
      have hyS : y ∈ S := (Finset.mem_filter.mp hyA).1
      have hfyS : f.fn y ∈ S := hinv y hyS
      have hffy : f.fn (f.fn y) ≠ f.fn y := by rw [f.invol]; exact ne_of_gt hlt
      exact ⟨f.fn y, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hfyS, hffy⟩, by rw [f.invol]; exact hlt⟩, f.invol y⟩
  have hcard : A.card = A1.card + A1.card := by
    rw [← hunion, Finset.card_union_of_disjoint hdisj, hbij]
  exact ⟨A1.card, hcard⟩

/-- Any matching `f` of `Gᶜ` gives a proper coloring of `G` with `n - (matched f).card / 2` colors. -/
lemma colorable_of_compl_matching {n : ℕ} (G : SimpleGraph (Fin n)) (f : Matching Gᶜ) :
    G.Colorable (n - (matched f).card / 2) := by
  -- Assign each vertex x to `min x (f.fn x)`! The image has size `n - (matched f).card / 2`.
  let rep : Fin n → Fin n := fun x => min x (f.fn x)
  let img : Finset (Fin n) := Finset.univ.image rep
  -- Vertices NOT in img are exactly those with `f.fn x < x` (size `(matched f).card / 2`)!
  let hi : Finset (Fin n) := Finset.univ.filter (fun x => f.fn x < x)
  let lo : Finset (Fin n) := Finset.univ.filter (fun x => x < f.fn x)
  have hdisj_lh : Disjoint lo hi := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    exact lt_asymm (Finset.mem_filter.mp hx1).2 (Finset.mem_filter.mp hx2).2
  have hunion_lh : lo ∪ hi = matched f := by
    ext x
    simp only [lo, hi, matched, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (h | h)
      · exact ne_of_gt h
      · exact ne_of_lt h
    · intro h; rcases lt_or_gt_of_ne h with h1 | h1
      · right; exact h1
      · left; exact h1
  have hbij_lh : lo.card = hi.card := by
    refine Finset.card_bij (fun x _ => f.fn x) ?_ ?_ ?_
    · intro x hx
      simp only [hi, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [f.invol]; exact (Finset.mem_filter.mp hx).2
    · intro x _ y _ hxy
      have := congrArg f.fn hxy; rwa [f.invol, f.invol] at this
    · intro y hy
      refine ⟨f.fn y, ?_, f.invol y⟩
      simp only [lo, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [f.invol]; exact (Finset.mem_filter.mp hy).2
  have hhi_card : hi.card = (matched f).card / 2 := by
    have h1 : (matched f).card = lo.card + hi.card := by
      rw [← hunion_lh, Finset.card_union_of_disjoint hdisj_lh]
    omega
  have himg_disj : Disjoint img hi := by
    rw [Finset.disjoint_left]
    intro y hy_img hy_hi
    rcases Finset.mem_image.mp hy_img with ⟨x, _, rfl⟩
    have hlt : f.fn (min x (f.fn x)) < min x (f.fn x) := (Finset.mem_filter.mp hy_hi).2
    rcases le_total x (f.fn x) with h | h
    · rw [min_eq_left h] at hlt; exact not_lt_of_ge h hlt
    · rw [min_eq_right h, f.invol] at hlt; exact not_lt_of_ge h hlt
  have himg_card : img.card ≤ n - (matched f).card / 2 := by
    have hsum : img.card + hi.card ≤ n := by
      calc img.card + hi.card = (img ∪ hi).card := (Finset.card_union_of_disjoint himg_disj).symm
        _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
        _ = n := by simp
    omega
  let e : img ≃ Fin img.card := Finset.equivFin img
  refine ⟨Coloring.mk (fun x => ⟨(e ⟨rep x, Finset.mem_image_of_mem rep (Finset.mem_univ x)⟩).val,
    by have := (e ⟨rep x, Finset.mem_image_of_mem rep (Finset.mem_univ x)⟩).isLt; omega⟩) ?_⟩
  intro x y hxy heq
  have hrep_eq : rep x = rep y := by
    have h1 : e ⟨rep x, _⟩ = e ⟨rep y, _⟩ := Fin.ext (by simpa using heq)
    exact congrArg Subtype.val (e.injective h1)
  -- Since rep x = rep y, either x = y, or y = f.fn x (contradicting G.Adj x y!)
  have hcases : x = y ∨ f.fn x = y := by
    dsimp only [rep] at hrep_eq
    rcases le_total x (f.fn x) with hx | hx <;> rcases le_total y (f.fn y) with hy | hy
    · rw [min_eq_left hx, min_eq_left hy] at hrep_eq; exact Or.inl hrep_eq
    · rw [min_eq_left hx, min_eq_right hy] at hrep_eq
      exact Or.inr (by rw [hrep_eq, f.invol])
    · rw [min_eq_right hx, min_eq_left hy] at hrep_eq; exact Or.inr hrep_eq
    · rw [min_eq_right hx, min_eq_right hy] at hrep_eq
      have := congrArg f.fn hrep_eq; rw [f.invol, f.invol] at this; exact Or.inl this
  rcases hcases with rfl | hfy
  · exact hxy.ne rfl
  · have hfx_ne : f.fn x ≠ x := hfy.symm ▸ hxy.ne.symm
    have hadj_c : Gᶜ.Adj x (f.fn x) := f.adj_of_ne x hfx_ne
    rw [hfy] at hadj_c
    exact hadj_c.2 hxy

/-- Conversely, if `G` has no independent set of size `3` (`α(G) ≤ 2`), then any
    proper `r`-coloring of `G - S` (on `{v | v ∉ S}`) yields a matching of `Gᶜ`
    avoiding `S` with at least `2 * (n - S.card - r)` matched vertices! -/
lemma compl_matching_of_colorable_sdiff {n r : ℕ} (G : SimpleGraph (Fin n))
    (halpha : ∀ a b c : Fin n, a ≠ b → b ≠ c → a ≠ c → G.Adj a b ∨ G.Adj b c ∨ G.Adj a c)
    (S : Finset (Fin n))
    (c : (G.induce {v : Fin n | v ∉ S}).Coloring (Fin r)) :
    ∃ f : Matching Gᶜ, (∀ v ∈ S, f.fn v = v) ∧ 2 * (n - S.card - r) ≤ (matched f).card := by
  -- For each color i : Fin r, its color class C i has size ≤ 2!
  let C : Fin r → Finset (Fin n) := fun i =>
    Finset.univ.filter (fun v => ∃ hv : v ∉ S, c ⟨v, hv⟩ = i)
  have hC_le_2 : ∀ i : Fin r, (C i).card ≤ 2 := by
    intro i
    by_contra hgt
    have h3 : 3 ≤ (C i).card := by omega
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < (C i).card)
    obtain ⟨b, hb⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem ha]; omega : 0 < ((C i).erase a).card)
    have hab : b ≠ a := (Finset.mem_erase.mp hb).1
    have hbC : b ∈ C i := (Finset.mem_erase.mp hb).2
    obtain ⟨d, hd⟩ := Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem hb, Finset.card_erase_of_mem ha]; omega :
      0 < (((C i).erase a).erase b).card)
    have hdb : d ≠ b := (Finset.mem_erase.mp hd).1
    have hda : d ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hd).2).1
    have hdC : d ∈ C i := (Finset.mem_erase.mp (Finset.mem_erase.mp hd).2).2
    obtain ⟨haS, hca⟩ := (Finset.mem_filter.mp ha).2
    obtain ⟨hbS, hcb⟩ := (Finset.mem_filter.mp hbC).2
    obtain ⟨hdS, hcd⟩ := (Finset.mem_filter.mp hdC).2
    rcases halpha a b d hab.symm hdb.symm hda.symm with h | h | h
    · exact c.valid (show (G.induce {v : Fin n | v ∉ S}).Adj ⟨a, haS⟩ ⟨b, hbS⟩ from h) (hca.trans hcb.symm)
    · exact c.valid (show (G.induce {v : Fin n | v ∉ S}).Adj ⟨b, hbS⟩ ⟨d, hdS⟩ from h) (hcb.trans hcd.symm)
    · exact c.valid (show (G.induce {v : Fin n | v ∉ S}).Adj ⟨a, haS⟩ ⟨d, hdS⟩ from h) (hca.trans hcd.symm)
  -- Define f: for v ∉ S, if ∃ w ∈ C (c v) with w ≠ v, map v to that unique w; else fix v!
  let partner : Fin n → Fin n := fun v =>
    if hv : v ∉ S then
      let Ci := C (c ⟨v, hv⟩)
      if h2 : (Ci.erase v).Nonempty then Classical.choose h2 else v
    else v
  have hpartner_mem : ∀ (v : Fin n) (hv : v ∉ S),
      ((C (c ⟨v, hv⟩)).erase v).Nonempty →
      partner v ∈ (C (c ⟨v, hv⟩)).erase v := by
    intro v hv h2
    simp only [partner, hv, ↓reduceDIte, h2]
    exact Classical.choose_spec h2
  have hC_pair : ∀ (i : Fin r) (x y : Fin n), x ∈ C i → y ∈ C i → x ≠ y → C i = {x, y} := by
    intro i x y hx hy hxy
    have hsub : ({x, y} : Finset (Fin n)) ⊆ C i := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    have hcard : ({x, y} : Finset (Fin n)).card = 2 := Finset.card_pair hxy
    exact (Finset.eq_of_subset_of_card_le hsub (by have := hC_le_2 i; omega)).symm
  have hpartner_invol : ∀ x : Fin n, partner (partner x) = x := by
    intro x
    by_cases hx : x ∉ S
    · by_cases h2 : ((C (c ⟨x, hx⟩)).erase x).Nonempty
      · have hy_mem := hpartner_mem x hx h2
        have hy_ne : partner x ≠ x := (Finset.mem_erase.mp hy_mem).1
        have hyC : partner x ∈ C (c ⟨x, hx⟩) := (Finset.mem_erase.mp hy_mem).2
        obtain ⟨hyS, hcy⟩ := (Finset.mem_filter.mp hyC).2
        have hxC : x ∈ C (c ⟨x, hx⟩) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx, rfl⟩
        have hCe : C (c ⟨x, hx⟩) = {x, partner x} := hC_pair _ x (partner x) hxC hyC hy_ne.symm
        have h2y : ((C (c ⟨partner x, hyS⟩)).erase (partner x)).Nonempty := by
          rw [hcy]; exact ⟨x, Finset.mem_erase.mpr ⟨hy_ne.symm, hxC⟩⟩
        have hz_mem := hpartner_mem (partner x) hyS h2y
        rw [hcy, hCe] at hz_mem
        have hz_ne : partner (partner x) ≠ partner x := (Finset.mem_erase.mp hz_mem).1
        have hz_in : partner (partner x) ∈ ({x, partner x} : Finset (Fin n)) := (Finset.mem_erase.mp hz_mem).2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz_in
        exact hz_in.resolve_right hz_ne
      · have hpx : partner x = x := by dsimp only [partner]; rw [dif_pos hx, dif_neg h2]
        rw [hpx, hpx]
    · simp only [partner, hx, ↓reduceDIte]
  have hpartner_adj : ∀ x : Fin n, partner x ≠ x → Gᶜ.Adj x (partner x) := by
    intro x hne
    have hx : x ∉ S := by
      intro hxS; apply hne; simp [partner, hxS]
    have h2 : ((C (c ⟨x, hx⟩)).erase x).Nonempty := by
      by_contra hno; apply hne; simp [partner, hx, hno]
    have hy_mem := hpartner_mem x hx h2
    have hyC : partner x ∈ C (c ⟨x, hx⟩) := (Finset.mem_erase.mp hy_mem).2
    obtain ⟨hyS, hcy⟩ := (Finset.mem_filter.mp hyC).2
    refine ⟨hne.symm, fun hadj => ?_⟩
    exact c.valid (show (G.induce {v : Fin n | v ∉ S}).Adj ⟨x, hx⟩ ⟨partner x, hyS⟩ from hadj) hcy.symm
  let f : Matching Gᶜ := ⟨partner, hpartner_invol, hpartner_adj⟩
  refine ⟨f, fun v hv => by simp [f, partner, hv], ?_⟩
  -- Count matched vertices: every color class C i of size 2 contributes 2 matched vertices!
  have hsum_C : ∑ i : Fin r, (C i).card = n - S.card := by
    have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin r)) : Set (Fin r)) C := by
      intro i _ j _ hij
      change Disjoint (C i) (C j)
      rw [Finset.disjoint_left]
      intro v hvi hvj
      obtain ⟨_, hci⟩ := (Finset.mem_filter.mp hvi).2
      obtain ⟨_, hcj⟩ := (Finset.mem_filter.mp hvj).2
      exact hij (hci.symm.trans hcj)
    have hunion : Finset.univ.biUnion C = Sᶜ := by
      ext v
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, C, Finset.mem_filter, Finset.mem_compl]
      constructor
      · rintro ⟨_, hv, _⟩; exact hv
      · intro hv; exact ⟨c ⟨v, hv⟩, hv, rfl⟩
    rw [← Finset.card_biUnion hdisj, hunion, Finset.card_compl, Fintype.card_fin]
  -- Every color class C i with (C i).card = 2 is a subset of matched f!
  have hmatched_ge : ∑ i : Fin r, (if (C i).card = 2 then 2 else 0) ≤ (matched f).card := by
    let B := Finset.univ.filter (fun i : Fin r => (C i).card = 2)
    have hdisj : Set.PairwiseDisjoint (↑B : Set (Fin r)) C := by
      intro i _ j _ hij
      change Disjoint (C i) (C j)
      rw [Finset.disjoint_left]
      intro v hvi hvj
      obtain ⟨_, hci⟩ := (Finset.mem_filter.mp hvi).2
      obtain ⟨_, hcj⟩ := (Finset.mem_filter.mp hvj).2
      exact hij (hci.symm.trans hcj)
    have hsub : B.biUnion C ⊆ matched f := by
      intro v hv
      rcases Finset.mem_biUnion.mp hv with ⟨i, hiB, hvCi⟩
      have hCi2 : (C i).card = 2 := (Finset.mem_filter.mp hiB).2
      obtain ⟨hvS, hcv⟩ := (Finset.mem_filter.mp hvCi).2
      have h2 : ((C (c ⟨v, hvS⟩)).erase v).Nonempty := by
        rw [hcv]; exact Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hvCi, hCi2]; omega)
      have hmem := hpartner_mem v hvS h2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_erase.mp hmem).1⟩
    calc ∑ i : Fin r, (if (C i).card = 2 then 2 else 0)
        = ∑ i ∈ B, (C i).card := by
            rw [← Finset.sum_filter]; apply Finset.sum_congr rfl
            intro i hi; exact ((Finset.mem_filter.mp hi).2).symm
      _ = (B.biUnion C).card := (Finset.card_biUnion hdisj).symm
      _ ≤ (matched f).card := Finset.card_le_card hsub
  -- For each i : Fin r, since (C i).card ≤ 2, `2 * (C i).card ≤ 2 + (if (C i).card = 2 then 2 else 0)`!
  have hpoint : ∀ i : Fin r, (C i).card + (C i).card ≤ 2 + (if (C i).card = 2 then 2 else 0) := by
    intro i; have := hC_le_2 i; split_ifs <;> omega
  have hsum_ineq := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hpoint i)
  rw [Finset.sum_add_distrib, hsum_C, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum_ineq
  omega

/-- **Involution-Orbit Switching Lemma**:
    Given two matchings `f, g` of `H` with `|matched f| = |matched g| = M*` (maximum),
    and a vertex `x` with `f x ≠ x` and `g x = x`:
    There exists a maximum matching `f'` of `H` (`|matched f'| = M*`) such that
    `f' x = x`, and AT MOST ONE vertex `z` that was unmatched in `f` becomes matched in `f'`. -/
lemma matching_switch_unmatch {n : ℕ} {H : SimpleGraph (Fin n)}
    (f g : Matching H)
    (hmax : ∀ h : Matching H, (matched h).card ≤ (matched f).card)
    (hge : (matched f).card ≤ (matched g).card)
    (x : Fin n) (hfx : f.fn x ≠ x) (hgx : g.fn x = x) :
    ∃ f' : Matching H, (matched f').card = (matched f).card ∧ f'.fn x = x ∧
      ∃ z : Fin n, ∀ v : Fin n, f.fn v = v → v ≠ z → f'.fn v = v := by
  -- Define the alternating orbit sequence starting at x: seq 0 = x, seq (2m+1) = f (seq 2m), seq (2m+2) = g (seq (2m+1))
  let seq : ℕ → Fin n := fun k => Nat.rec x (fun m cur => if m % 2 = 0 then f.fn cur else g.fn cur) k
  have hseq0 : seq 0 = x := rfl
  have hseq_even : ∀ m, seq (2 * m + 1) = f.fn (seq (2 * m)) := by
    intro m; show (if (2 * m) % 2 = 0 then f.fn (seq (2 * m)) else g.fn (seq (2 * m))) = f.fn (seq (2 * m))
    simp
  have hseq_odd : ∀ m, seq (2 * m + 2) = g.fn (seq (2 * m + 1)) := by
    intro m; show (if (2 * m + 1) % 2 = 0 then f.fn (seq (2 * m + 1)) else g.fn (seq (2 * m + 1))) = g.fn (seq (2 * m + 1))
    have : (2 * m + 1) % 2 ≠ 0 := by omega
    simp
  have : DecidablePred (fun v : Fin n => ∃ j : ℕ, seq j = v) := Classical.decPred _
  let K : Finset (Fin n) := Finset.univ.filter (fun v => ∃ j : ℕ, seq j = v)
  have hxK : x ∈ K := Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, hseq0⟩
  have hK_f : ∀ v ∈ K, f.fn v ∈ K := by
    intro v hv
    obtain ⟨j, rfl⟩ := (Finset.mem_filter.mp hv).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rcases Nat.even_or_odd j with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · refine ⟨2 * m + 1, ?_⟩; rw [hseq_even m, two_mul]
    · refine ⟨2 * m, ?_⟩
      exact (f.invol (seq (2 * m))).symm.trans (congrArg f.fn (hseq_even m)).symm
  have hK_g : ∀ v ∈ K, g.fn v ∈ K := by
    intro v hv
    obtain ⟨j, rfl⟩ := (Finset.mem_filter.mp hv).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rcases j with _ | j
    · exact ⟨0, by rw [hseq0, hgx]⟩
    · rcases Nat.even_or_odd j with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · refine ⟨2 * m + 2, ?_⟩; rw [hseq_odd, two_mul]
      · refine ⟨2 * m + 1, ?_⟩
        have h1 : 2 * m + 1 + 1 = 2 * m + 2 := by omega
        rw [h1, hseq_odd, g.invol]
  -- Define f' = g on K, f on Kᶜ; and g' = f on K, g on Kᶜ!
  let fn' : Fin n → Fin n := fun v => if v ∈ K then g.fn v else f.fn v
  let gn' : Fin n → Fin n := fun v => if v ∈ K then f.fn v else g.fn v
  have hf'_invol : ∀ v, fn' (fn' v) = v := by
    intro v; dsimp only [fn']
    by_cases hv : v ∈ K
    · rw [if_pos hv, if_pos (hK_g v hv), g.invol]
    · have hfv : f.fn v ∉ K := fun h => hv (by have := hK_f _ h; rwa [f.invol] at this)
      rw [if_neg hv, if_neg hfv, f.invol]
  have hg'_invol : ∀ v, gn' (gn' v) = v := by
    intro v; dsimp only [gn']
    by_cases hv : v ∈ K
    · rw [if_pos hv, if_pos (hK_f v hv), f.invol]
    · have hgv : g.fn v ∉ K := fun h => hv (by have := hK_g _ h; rwa [g.invol] at this)
      rw [if_neg hv, if_neg hgv, g.invol]
  let f' : Matching H := ⟨fn', hf'_invol, fun v hne => by
    dsimp only [fn'] at hne ⊢; split_ifs at hne ⊢
    · exact g.adj_of_ne v hne
    · exact f.adj_of_ne v hne⟩
  let g' : Matching H := ⟨gn', hg'_invol, fun v hne => by
    dsimp only [gn'] at hne ⊢; split_ifs at hne ⊢
    · exact f.adj_of_ne v hne
    · exact g.adj_of_ne v hne⟩
  -- |matched f'| + |matched g'| = |matched f| + |matched g|, and both ≤ |matched f| ≤ |matched g|,
  -- so |matched f'| = |matched f|!
  have hsum_fg : (matched f').card + (matched g').card = (matched f).card + (matched g).card := by
    have hsplit : ∀ h : Matching H,
        (matched h).card = (K.filter (fun v => h.fn v ≠ v)).card + (Kᶜ.filter (fun v => h.fn v ≠ v)).card := by
      intro h
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext v; simp [matched, Finset.mem_union, Finset.mem_filter, Finset.mem_compl]; tauto
      · rw [Finset.disjoint_left]; intro v hv1 hv2
        exact (Finset.mem_compl.mp (Finset.mem_filter.mp hv2).1) (Finset.mem_filter.mp hv1).1
    have h1 : (K.filter (fun v => f'.fn v ≠ v)) = K.filter (fun v => g.fn v ≠ v) := by
      ext v; simp only [Finset.mem_filter]; constructor
      · rintro ⟨hv, hne⟩; exact ⟨hv, by simpa [f', fn', hv] using hne⟩
      · rintro ⟨hv, hne⟩; exact ⟨hv, by simpa [f', fn', hv] using hne⟩
    have h2 : (Kᶜ.filter (fun v => f'.fn v ≠ v)) = Kᶜ.filter (fun v => f.fn v ≠ v) := by
      ext v; simp only [Finset.mem_filter, Finset.mem_compl]; constructor
      · rintro ⟨hv, hne⟩; exact ⟨hv, by simpa [f', fn', hv] using hne⟩
      · rintro ⟨hv, hne⟩; exact ⟨hv, by simpa [f', fn', hv] using hne⟩
    have h3 : (K.filter (fun v => g'.fn v ≠ v)) = K.filter (fun v => f.fn v ≠ v) := by
      ext v; simp only [Finset.mem_filter]; constructor
      · rintro ⟨hv, hne⟩; exact ⟨hv, by simpa [g', gn', hv] using hne⟩
      · rintro ⟨hv, hne⟩; exact ⟨hv, by simpa [g', gn', hv] using hne⟩
    have h4 : (Kᶜ.filter (fun v => g'.fn v ≠ v)) = Kᶜ.filter (fun v => g.fn v ≠ v) := by
      ext v; simp only [Finset.mem_filter, Finset.mem_compl]; constructor
      · rintro ⟨hv, hne⟩; exact ⟨hv, by simpa [g', gn', hv] using hne⟩
      · rintro ⟨hv, hne⟩; exact ⟨hv, by simpa [g', gn', hv] using hne⟩
    rw [hsplit f', hsplit g', hsplit f, hsplit g, h1, h2, h3, h4]; omega
  have hf'_card : (matched f').card = (matched f).card := by
    have h1 := hmax f'
    have h2 := hmax g'
    omega
  have hf'_x : f'.fn x = x := by simp [f', fn', hxK, hgx]
  -- Now show AT MOST ONE vertex in K has f.fn v = v!
  refine ⟨f', hf'_card, hf'_x, ?_⟩
  rcases Classical.em (∃ j : ℕ, f.fn (seq j) = seq j) with hex | hno_ex
  · let m := @Nat.find (fun j => f.fn (seq j) = seq j) (Classical.decPred _) hex
    have hm_spec : f.fn (seq m) = seq m := @Nat.find_spec (fun j => f.fn (seq j) = seq j) (Classical.decPred _) hex
    have hm_min : ∀ j < m, f.fn (seq j) ≠ seq j := fun j hj => @Nat.find_min (fun j => f.fn (seq j) = seq j) (Classical.decPred _) hex j hj
    -- m MUST be even!
    have hm_even : m % 2 = 0 := by
      by_contra hodd
      have h1 : m = 2 * (m / 2) + 1 := by omega
      have hprev := hseq_even (m / 2)
      rw [← h1] at hprev
      have heq : seq (2 * (m / 2)) = seq m := by
        have := congrArg f.fn hprev; rw [f.invol, hm_spec] at this; exact this.symm
      have : f.fn (seq (2 * (m / 2))) = seq (2 * (m / 2)) := by rw [heq, hm_spec]
      exact hm_min (2 * (m / 2)) (by omega) this
    -- Prove by strong induction on j that seq j ∈ {seq 0, ..., seq m} (specifically, reflection at m and 0)!
    -- Actually even simpler: prove ∀ j, seq (m + 1 + j) = seq (m - j) for j ≤ m, and period 2m + 2!
    have hrefl : ∀ j : ℕ, j ≤ m → seq (m + 1 + j) = seq (m - j) := by
      intro j
      induction j with
      | zero =>
        intro _
        have hm2 : m = 2 * (m / 2) := by omega
        have hstep : seq (m + 1) = f.fn (seq m) := by
          conv_lhs => rw [hm2]
          rw [hseq_even, ← hm2]
        rw [Nat.add_zero, Nat.sub_zero, hstep, hm_spec]
      | succ j ih =>
        intro hj
        have ih' := ih (by omega)
        -- Step from m + 1 + j to m + 1 + j + 1:
        -- If j is even: m + 1 + j is odd, so next step applies g; m - j is even (> 0), so seq (m - j) = g (seq (m - j - 1))!
        -- If j is odd: m + 1 + j is even, so next step applies f; m - j is odd, so seq (m - j) = f (seq (m - j - 1))!
        rcases Nat.even_or_odd j with ⟨t, rfl⟩ | ⟨t, rfl⟩
        · have hleft : seq (m + 1 + (t + t + 1)) = g.fn (seq (m + 1 + (t + t))) := by
            have h1 : m + 1 + (t + t + 1) = 2 * (m / 2 + t) + 2 := by omega
            have h2 : m + 1 + (t + t) = 2 * (m / 2 + t) + 1 := by omega
            rw [h1, h2, hseq_odd]
          have hright : seq (m - (t + t)) = g.fn (seq (m - (t + t + 1))) := by
            have h1 : m - (t + t) = 2 * (m / 2 - t - 1) + 2 := by omega
            have h2 : m - (t + t + 1) = 2 * (m / 2 - t - 1) + 1 := by omega
            rw [h1, h2, hseq_odd]
          rw [hleft, ih', hright, g.invol]
        · have hleft : seq (m + 1 + (2 * t + 1 + 1)) = f.fn (seq (m + 1 + (2 * t + 1))) := by
            have h1 : m + 1 + (2 * t + 1 + 1) = 2 * (m / 2 + t + 1) + 1 := by omega
            have h2 : m + 1 + (2 * t + 1) = 2 * (m / 2 + t + 1) := by omega
            rw [h1, h2, hseq_even]
          have hright : seq (m - (2 * t + 1)) = f.fn (seq (m - (2 * t + 1 + 1))) := by
            have h1 : m - (2 * t + 1) = 2 * (m / 2 - t - 1) + 1 := by omega
            have h2 : m - (2 * t + 1 + 1) = 2 * (m / 2 - t - 1) := by omega
            rw [h1, h2, hseq_even]
          rw [hleft, ih', hright, f.invol]
    have hperiod : ∀ j : ℕ, seq (j + (2 * m + 2)) = seq j := by
      intro j
      induction j with
      | zero =>
        have h1 : 0 + (2 * m + 2) = 2 * m + 2 := by omega
        have h2 : 2 * m + 2 = 2 * m + 1 + 1 := by omega
        have h3 : 2 * m + 1 = m + 1 + m := by omega
        have hstep : seq (2 * m + 2) = g.fn (seq (2 * m + 1)) := by
          have ha : 2 * m + 2 = 2 * m + 2 := rfl
          exact hseq_odd m
        rw [h1, hstep, h3, hrefl m le_rfl, Nat.sub_self, hseq0, hgx]
      | succ j ih =>
        rcases Nat.even_or_odd j with ⟨t, rfl⟩ | ⟨t, rfl⟩
        · have h1 : t + t + 1 + (2 * m + 2) = 2 * (t + m + 1) + 1 := by omega
          have h2 : t + t + (2 * m + 2) = 2 * (t + m + 1) := by omega
          have h3 : t + t + 1 = 2 * t + 1 := by omega
          have h4 : t + t = 2 * t := by omega
          rw [h1, hseq_even, ← h2, ih, h3, hseq_even, ← h4]
        · have h1 : 2 * t + 1 + 1 + (2 * m + 2) = 2 * (t + m + 1) + 2 := by omega
          have h2 : 2 * t + 1 + (2 * m + 2) = 2 * (t + m + 1) + 1 := by omega
          have h3 : 2 * t + 1 + 1 = 2 * t + 2 := by omega
          rw [h1, hseq_odd, ← h2, ih, h3, hseq_odd]
          rfl
    have hmod : ∀ j : ℕ, seq j = seq (j % (2 * m + 2)) := by
      intro j
      induction j using Nat.strong_induction_on with
      | _ j ih =>
        by_cases hlt : j < 2 * m + 2
        · rw [Nat.mod_eq_of_lt hlt]
        · have hsub : j = (j - (2 * m + 2)) + (2 * m + 2) := by omega
          have hmod_eq : j % (2 * m + 2) = (j - (2 * m + 2)) % (2 * m + 2) := by
            conv_lhs => rw [hsub]
            exact Nat.add_mod_right _ _
          conv_lhs => rw [hsub]
          rw [hperiod, hmod_eq]
          exact ih (j - (2 * m + 2)) (by omega)
    refine ⟨seq m, fun v hfv hvne => ?_⟩
    by_cases hvK : v ∈ K
    · exfalso
      obtain ⟨j, rfl⟩ := (Finset.mem_filter.mp hvK).2
      rw [hmod j] at hfv hvne
      set r := j % (2 * m + 2)
      have hr : r < 2 * m + 2 := Nat.mod_lt j (by omega)
      by_cases hrm : r ≤ m
      · by_cases hreq : r = m
        · exact hvne (by rw [hreq])
        · exact hm_min r (by omega) hfv
      · have hle : r - (m + 1) ≤ m := by omega
        have hr_eq : r = m + 1 + (r - (m + 1)) := by omega
        rw [hr_eq, hrefl _ hle] at hfv hvne
        by_cases h0 : r - (m + 1) = 0
        · rw [h0, Nat.sub_zero] at hvne; exact hvne rfl
        · exact hm_min (m - (r - (m + 1))) (by omega) hfv
    · simp [f', fn', hvK, hfv]
  · refine ⟨x, fun v hfv _ => ?_⟩
    have hv_notK : v ∉ K := fun hvK => by
      obtain ⟨j, rfl⟩ := (Finset.mem_filter.mp hvK).2
      exact hno_ex ⟨j, hfv⟩
    simp [f', fn', hv_notK, hfv]

/-- **Gallai's Lemma (1963)**:
    If `H` is a graph on `Fin n` with maximum matched-vertex count `M*`, and EVERY
    vertex `v : Fin n` is avoided by some maximum matching of `H`, then NO maximum
    matching of `H` can leave TWO distinct vertices in the SAME connected component
    of `H` unmatched! -/
theorem gallai_no_two_unmatched_same_component {n : ℕ} (H : SimpleGraph (Fin n))
    (Mstar : ℕ)
    (hmax : ∀ f : Matching H, (matched f).card ≤ Mstar)
    (hfc : ∀ v : Fin n, ∃ f : Matching H, (matched f).card = Mstar ∧ f.fn v = v) :
    ∀ (f : Matching H), (matched f).card = Mstar →
    ∀ (u w : Fin n), u ≠ w → f.fn u = u → f.fn w = w → ¬ H.Reachable u w := by
  -- Proof by strong induction on the length of a walk from u to w!
  suffices hwalk : ∀ (d : ℕ) (f : Matching H), (matched f).card = Mstar →
      ∀ (u w : Fin n), u ≠ w → f.fn u = u → f.fn w = w →
      ∀ (p : H.Walk u w), p.length = d → False by
    intro f hf u w huw hfu hfw hreach
    obtain ⟨p⟩ := hreach
    exact hwalk p.length f hf u w huw hfu hfw p rfl
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro f hf u w huw hfu hfw p hplen
    cases p with
    | nil => exact huw rfl
    | @cons _ x _ hux p' =>
      -- u ~ x, and p' is a walk from x to w of length d - 1!
      -- Case 1: f.fn x = x! Then u ~ x with both u and x unmatched, contradicting maximality of f!
      by_cases hfx : f.fn x = x
      · -- Add edge u x to f to get a strictly larger matching!
        let fn2 : Fin n → Fin n := fun v => if v = u then x else if v = x then u else f.fn v
        have hux_ne : u ≠ x := hux.ne
        have hfn2_invol : ∀ v, fn2 (fn2 v) = v := by
          intro v; dsimp only [fn2]
          by_cases hvu : v = u
          · subst hvu; simp [hux_ne.symm]
          · by_cases hvx : v = x
            · subst hvx; simp [hux_ne]
            · have hfvu : f.fn v ≠ u := fun h => hvu (by have := congrArg f.fn h; rwa [f.invol, hfu] at this)
              have hfvx : f.fn v ≠ x := fun h => hvx (by have := congrArg f.fn h; rwa [f.invol, hfx] at this)
              simp [hvu, hvx, hfvu, hfvx, f.invol]
        let f2 : Matching H := ⟨fn2, hfn2_invol, fun v hne => by
          dsimp only [fn2] at hne ⊢
          by_cases hvu : v = u
          · subst hvu; simpa using hux
          · by_cases hvx : v = x
            · subst hvx; simpa [hux_ne.symm] using hux.symm
            · simp only [hvu, hvx, ↓reduceIte] at hne ⊢; exact f.adj_of_ne v hne⟩
        have hsub : insert u (matched f) ⊆ matched f2 := by
          intro v hv
          simp only [Finset.mem_insert, matched, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
          rcases hv with rfl | hfv
          · simp [f2, fn2, hux_ne.symm]
          · have hvu : v ≠ u := fun h => hfv (h ▸ hfu)
            have hvx : v ≠ x := fun h => hfv (h ▸ hfx)
            simp [f2, fn2, hvu, hvx, hfv]
        have hu_not : u ∉ matched f := by simp [matched, hfu]
        have hle := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hu_not] at hle
        have hbig := hmax f2
        omega
      · -- Case 2: f.fn x ≠ x! Use hfc x to get a maximum matching g avoiding x, then switch!
        obtain ⟨g, hg_card, hgx⟩ := hfc x
        obtain ⟨f', hf'_card, hf'_x, z, hz⟩ :=
          matching_switch_unmatch f g (fun h => by rw [hf]; exact hmax h) (by omega) x hfx hgx
        -- At least one of u, w is ≠ z!
        by_cases huz : u ≠ z
        · -- Both u and x are unmatched in f', and u ~ x (length 1 < d, wait: could d = 1?)
          -- Wait: if d = 1 then x = w, so f.fn x = f.fn w = w = x, contradicting hfx!
          have hd2 : 1 < d := by
            cases p' with
            | nil => exact absurd hfw hfx
            | cons _ _ => simp at hplen; omega
          exact ih 1 hd2 f' (hf'_card.trans hf) u x hux.ne (hz u hfu huz) hf'_x
            (SimpleGraph.Walk.cons hux SimpleGraph.Walk.nil) rfl
        · push Not at huz
          have hwz : w ≠ z := fun h => huw (huz.trans h.symm)
          have hxw : x ≠ w := fun h => hfx (h ▸ hfw)
          exact ih p'.length (by simp at hplen; omega) f' (hf'_card.trans hf) x w hxw hf'_x
            (hz w hfw hwz) p' rfl

/-- Helper 1: If `α(G) ≤ 2` and `|S| ≥ 2 * r - 1` (`r ≥ 1`), then `G[S]` is not `(r - 1)`-colorable. -/
private lemma not_colorable_of_card_ge_two_mul_sub_one {n r : ℕ} (hr : 1 ≤ r)
    (G : SimpleGraph (Fin n))
    (halpha : ∀ x y z : Fin n, x ≠ y → y ≠ z → x ≠ z → G.Adj x y ∨ G.Adj y z ∨ G.Adj x z)
    (S : Finset (Fin n)) (hcard : 2 * r - 1 ≤ S.card) :
    ¬ (G.induce {v : Fin n | v ∈ S}).Colorable (r - 1) := by
  rintro ⟨c⟩
  let C : Fin (r - 1) → Finset (Fin n) := fun i =>
    S.filter (fun v => ∃ hv : v ∈ S, c ⟨v, hv⟩ = i)
  have hC_le : ∀ i : Fin (r - 1), (C i).card ≤ 2 := by
    intro i; by_contra hgt
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < (C i).card)
    obtain ⟨b, hb⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem ha]; omega : 0 < ((C i).erase a).card)
    have hab : b ≠ a := (Finset.mem_erase.mp hb).1
    have hbC : b ∈ C i := (Finset.mem_erase.mp hb).2
    obtain ⟨d, hd⟩ := Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem hb, Finset.card_erase_of_mem ha]; omega :
      0 < (((C i).erase a).erase b).card)
    have hdb : d ≠ b := (Finset.mem_erase.mp hd).1
    have hda : d ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hd).2).1
    have hdC : d ∈ C i := (Finset.mem_erase.mp (Finset.mem_erase.mp hd).2).2
    obtain ⟨haS, hca⟩ := (Finset.mem_filter.mp ha).2
    obtain ⟨hbS, hcb⟩ := (Finset.mem_filter.mp hbC).2
    obtain ⟨hdS, hcd⟩ := (Finset.mem_filter.mp hdC).2
    rcases halpha a b d hab.symm hdb.symm hda.symm with h | h | h
    · exact c.valid (show (G.induce {v : Fin n | v ∈ S}).Adj ⟨a, haS⟩ ⟨b, hbS⟩ from h) (hca.trans hcb.symm)
    · exact c.valid (show (G.induce {v : Fin n | v ∈ S}).Adj ⟨b, hbS⟩ ⟨d, hdS⟩ from h) (hcb.trans hcd.symm)
    · exact c.valid (show (G.induce {v : Fin n | v ∈ S}).Adj ⟨a, haS⟩ ⟨d, hdS⟩ from h) (hca.trans hcd.symm)
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin (r - 1))) : Set (Fin (r - 1))) C := by
    intro i _ j _ hij; change Disjoint (C i) (C j); rw [Finset.disjoint_left]
    intro v hvi hvj
    exact hij ((Finset.mem_filter.mp hvi).2.2.symm.trans (Finset.mem_filter.mp hvj).2.2)
  have hunion : Finset.univ.biUnion C = S := by
    ext v; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, C, Finset.mem_filter]
    constructor
    · rintro ⟨_, hv, _⟩; exact hv
    · intro hv; exact ⟨c ⟨v, hv⟩, hv, hv, rfl⟩
  have hsum : S.card ≤ 2 * (r - 1) := by
    calc S.card = (Finset.univ.biUnion C).card := by rw [hunion]
      _ = ∑ i : Fin (r - 1), (C i).card := Finset.card_biUnion hdisj
      _ ≤ ∑ _i : Fin (r - 1), 2 := Finset.sum_le_sum (fun i _ => hC_le i)
      _ = (r - 1) * 2 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      _ = 2 * (r - 1) := Nat.mul_comm _ _
  omega

/-- Helper 2: If `α(G) ≤ 2`, `r ≥ 2`, `|T| ≥ 2 * r - 2`, and `w ∈ T` is adjacent in `G`
    to every other vertex of `T`, then `G[T]` is not `(r - 1)`-colorable. -/
private lemma not_colorable_of_apex_and_card_ge_two_mul_sub_two {n r : ℕ} (hr : 2 ≤ r)
    (G : SimpleGraph (Fin n))
    (halpha : ∀ x y z : Fin n, x ≠ y → y ≠ z → x ≠ z → G.Adj x y ∨ G.Adj y z ∨ G.Adj x z)
    (T : Finset (Fin n)) (hcard : 2 * r - 2 ≤ T.card)
    {w : Fin n} (hwT : w ∈ T) (hapex : ∀ x ∈ T, x ≠ w → G.Adj w x) :
    ¬ (G.induce {v : Fin n | v ∈ T}).Colorable (r - 1) := by
  rintro ⟨c⟩
  -- Restrict c to T.erase w; w's color never appears on T.erase w, giving an (r - 2)-coloring of T.erase w!
  let cw := c ⟨w, hwT⟩
  have hcol_erase : (G.induce {v : Fin n | v ∈ T.erase w}).Colorable (r - 2) := by
    refine ⟨Coloring.mk (fun v =>
      have hvT : v.1 ∈ T := Finset.mem_of_mem_erase v.2
      have hvw : v.1 ≠ w := Finset.ne_of_mem_erase v.2
      have hne : c ⟨v.1, hvT⟩ ≠ cw :=
        c.valid (show (G.induce {v : Fin n | v ∈ T}).Adj ⟨v.1, hvT⟩ ⟨w, hwT⟩ from (hapex v.1 hvT hvw).symm)
      let cv := c ⟨v.1, hvT⟩
      if hlt : cv.val < cw.val then ⟨cv.val, by have := cw.isLt; omega⟩
      else ⟨cv.val - 1, by
        have hne_val : cv.val ≠ cw.val := fun h => hne (Fin.ext h)
        have := cv.isLt; omega⟩) ?_⟩
    intro x y hxy
    have hxT := Finset.mem_of_mem_erase x.2
    have hyT := Finset.mem_of_mem_erase y.2
    have hxw := Finset.ne_of_mem_erase x.2
    have hyw := Finset.ne_of_mem_erase y.2
    have hvalid : c ⟨x.1, hxT⟩ ≠ c ⟨y.1, hyT⟩ :=
      c.valid (show (G.induce {v : Fin n | v ∈ T}).Adj ⟨x.1, hxT⟩ ⟨y.1, hyT⟩ from hxy)
    have hnx : c ⟨x.1, hxT⟩ ≠ cw :=
      c.valid (show (G.induce {v : Fin n | v ∈ T}).Adj ⟨x.1, hxT⟩ ⟨w, hwT⟩ from (hapex x.1 hxT hxw).symm)
    have hny : c ⟨y.1, hyT⟩ ≠ cw :=
      c.valid (show (G.induce {v : Fin n | v ∈ T}).Adj ⟨y.1, hyT⟩ ⟨w, hwT⟩ from (hapex y.1 hyT hyw).symm)
    have hval_ne : (c ⟨x.1, hxT⟩).val ≠ (c ⟨y.1, hyT⟩).val := fun h => hvalid (Fin.ext h)
    have hnx_val : (c ⟨x.1, hxT⟩).val ≠ cw.val := fun h => hnx (Fin.ext h)
    have hny_val : (c ⟨y.1, hyT⟩).val ≠ cw.val := fun h => hny (Fin.ext h)
    simp only [ne_eq]; split_ifs <;> simp only [Fin.mk.injEq] <;> omega
  have hcard_erase : 2 * (r - 1) - 1 ≤ (T.erase w).card := by
    rw [Finset.card_erase_of_mem hwT]; omega
  exact not_colorable_of_card_ge_two_mul_sub_one (by omega) G halpha (T.erase w) hcard_erase hcol_erase

/-- Helper 3: Chromatic number of a complete join `A + B`:
    if `A` is not `(r1 - 1)`-colorable, `B` is not `(r2 - 1)`-colorable, and every
    `a ∈ A` is adjacent to every `b ∈ B`, then `A ∪ B` is not `(r1 + r2 - 1)`-colorable. -/
private lemma not_colorable_of_join {n r1 r2 : ℕ} (hr1 : 1 ≤ r1) (hr2 : 1 ≤ r2)
    (G : SimpleGraph (Fin n))
    (A B : Finset (Fin n))
    (hjoin : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b)
    (hA : ¬ (G.induce {v : Fin n | v ∈ A}).Colorable (r1 - 1))
    (hB : ¬ (G.induce {v : Fin n | v ∈ B}).Colorable (r2 - 1)) :
    ¬ (G.induce {v : Fin n | v ∈ A ∪ B}).Colorable (r1 + r2 - 1) := by
  rintro ⟨c⟩
  let IA : Finset (Fin (r1 + r2 - 1)) := A.attach.image (fun x => c ⟨x.1, Finset.mem_union_left B x.2⟩)
  let IB : Finset (Fin (r1 + r2 - 1)) := B.attach.image (fun x => c ⟨x.1, Finset.mem_union_right A x.2⟩)
  have hdisj : Disjoint IA IB := by
    rw [Finset.disjoint_left]
    intro col hcolA hcolB
    rcases Finset.mem_image.mp hcolA with ⟨a, _, ha_eq⟩
    rcases Finset.mem_image.mp hcolB with ⟨b, _, hb_eq⟩
    exact c.valid (show (G.induce {v : Fin n | v ∈ A ∪ B}).Adj
      ⟨a.1, Finset.mem_union_left B a.2⟩ ⟨b.1, Finset.mem_union_right A b.2⟩ from hjoin a.1 a.2 b.1 b.2)
      (ha_eq.trans hb_eq.symm)
  have hIA_ge : r1 ≤ IA.card := by
    by_contra hlt
    let e := Finset.equivFin IA
    apply hA
    refine ⟨Coloring.mk (fun x =>
      let col := c ⟨x.1, Finset.mem_union_left B x.2⟩
      have hmem : col ∈ IA := Finset.mem_image.mpr ⟨⟨x.1, x.2⟩, Finset.mem_attach _ _, rfl⟩
      ⟨(e ⟨col, hmem⟩).val, by have := (e ⟨col, hmem⟩).isLt; omega⟩) ?_⟩
    intro x y hxy heq
    have h1 := congrArg Subtype.val (e.injective (Fin.ext (by simpa using heq)))
    exact c.valid (show (G.induce {v : Fin n | v ∈ A ∪ B}).Adj
      ⟨x.1, Finset.mem_union_left B x.2⟩ ⟨y.1, Finset.mem_union_left B y.2⟩ from hxy) h1
  have hIB_ge : r2 ≤ IB.card := by
    by_contra hlt
    let e := Finset.equivFin IB
    apply hB
    refine ⟨Coloring.mk (fun x =>
      let col := c ⟨x.1, Finset.mem_union_right A x.2⟩
      have hmem : col ∈ IB := Finset.mem_image.mpr ⟨⟨x.1, x.2⟩, Finset.mem_attach _ _, rfl⟩
      ⟨(e ⟨col, hmem⟩).val, by have := (e ⟨col, hmem⟩).isLt; omega⟩) ?_⟩
    intro x y hxy heq
    have h1 := congrArg Subtype.val (e.injective (Fin.ext (by simpa using heq)))
    exact c.valid (show (G.induce {v : Fin n | v ∈ A ∪ B}).Adj
      ⟨x.1, Finset.mem_union_right A x.2⟩ ⟨y.1, Finset.mem_union_right A y.2⟩ from hxy) h1
  have hsum : IA.card + IB.card ≤ r1 + r2 - 1 := by
    calc IA.card + IB.card = (IA ∪ IB).card := (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ (Finset.univ : Finset (Fin (r1 + r2 - 1))).card := Finset.card_le_card (Finset.subset_univ _)
      _ = r1 + r2 - 1 := by simp
  omega

/-- Helper 4: Color-class partition of a `q`-chromatic induced subgraph `G[Q]` into
    `A ⊔ (Q \ A)` with `χ(G[A]) ≥ r1` and `χ(G[Q \ A]) ≥ r2` whenever `r1 + r2 = q`. -/
private lemma chromatic_partition_of_subset {n q r1 r2 : ℕ} (hr1 : 1 ≤ r1) (hr2 : 1 ≤ r2)
    (hq : r1 + r2 = q)
    (G : SimpleGraph (Fin n)) (Q : Finset (Fin n))
    (hnot : ¬ (G.induce {v : Fin n | v ∈ Q}).Colorable (q - 1))
    (hcol : (G.induce {v : Fin n | v ∈ Q}).Colorable q) :
    ∃ A : Finset (Fin n), A ⊆ Q ∧
      ¬ (G.induce {v : Fin n | v ∈ A}).Colorable (r1 - 1) ∧
      ¬ (G.induce {v : Fin n | v ∈ Q \ A}).Colorable (r2 - 1) := by
  obtain ⟨c⟩ := hcol
  let A : Finset (Fin n) := Q.filter (fun v => ∃ hv : v ∈ Q, (c ⟨v, hv⟩).val < r1)
  have hA_sub : A ⊆ Q := Finset.filter_subset _ _
  refine ⟨A, hA_sub, ?_, ?_⟩
  · rintro ⟨cA⟩
    apply hnot
    refine ⟨Coloring.mk (fun v =>
      if hvA : v.1 ∈ A then
        ⟨(cA ⟨v.1, hvA⟩).val, by have := (cA ⟨v.1, hvA⟩).isLt; omega⟩
      else
        have hge : r1 ≤ (c v).val := by
          by_contra hlt
          have hmem : v.1 ∈ A := Finset.mem_filter.mpr ⟨v.2, v.2, by
            have heq : (⟨v.1, v.2⟩ : {z : Fin n // z ∈ Q}) = v := Subtype.ext rfl
            rw [heq]; omega⟩
          exact hvA hmem
        ⟨(r1 - 1) + ((c v).val - r1), by have := (c v).isLt; omega⟩) ?_⟩
    intro x y hxy
    by_cases hxA : x.1 ∈ A <;> by_cases hyA : y.1 ∈ A
    · simp only [hxA, hyA, ↓reduceDIte, ne_eq, Fin.mk.injEq]
      intro heq
      exact cA.valid (show (G.induce {v : Fin n | v ∈ A}).Adj ⟨x.1, hxA⟩ ⟨y.1, hyA⟩ from hxy) (Fin.ext heq)
    · simp only [hxA, hyA, ↓reduceDIte, ne_eq, Fin.mk.injEq]
      have := (cA ⟨x.1, hxA⟩).isLt; omega
    · simp only [hxA, hyA, ↓reduceDIte, ne_eq, Fin.mk.injEq]
      have := (cA ⟨y.1, hyA⟩).isLt; omega
    · simp only [hxA, hyA, ↓reduceDIte, ne_eq, Fin.mk.injEq]
      intro heq
      have hgx : r1 ≤ (c x).val := by
        by_contra hlt
        exact hxA (Finset.mem_filter.mpr ⟨x.2, x.2, by
          have h1 : (⟨x.1, x.2⟩ : {z : Fin n // z ∈ Q}) = x := Subtype.ext rfl
          rw [h1]; omega⟩)
      have hgy : r1 ≤ (c y).val := by
        by_contra hlt
        exact hyA (Finset.mem_filter.mpr ⟨y.2, y.2, by
          have h1 : (⟨y.1, y.2⟩ : {z : Fin n // z ∈ Q}) = y := Subtype.ext rfl
          rw [h1]; omega⟩)
      exact c.valid hxy (Fin.ext (by omega))
  · rintro ⟨cB⟩
    apply hnot
    refine ⟨Coloring.mk (fun v =>
      if hvA : v.1 ∈ A then
        have hlt : (c v).val < r1 := by
          obtain ⟨hvQ, hlt⟩ := (Finset.mem_filter.mp hvA).2
          have heq : (⟨v.1, hvQ⟩ : {z : Fin n // z ∈ Q}) = v := Subtype.ext rfl
          rwa [heq] at hlt
        ⟨(c v).val, by omega⟩
      else
        have hvB : v.1 ∈ Q \ A := Finset.mem_sdiff.mpr ⟨v.2, hvA⟩
        ⟨r1 + (cB ⟨v.1, hvB⟩).val, by have := (cB ⟨v.1, hvB⟩).isLt; omega⟩) ?_⟩
    intro x y hxy
    by_cases hxA : x.1 ∈ A <;> by_cases hyA : y.1 ∈ A
    · simp only [hxA, hyA, ↓reduceDIte, ne_eq, Fin.mk.injEq]
      intro heq; exact c.valid hxy (Fin.ext heq)
    · simp only [hxA, hyA, ↓reduceDIte, ne_eq, Fin.mk.injEq]
      have hlt : (c x).val < r1 := by
        obtain ⟨hxQ, hlt⟩ := (Finset.mem_filter.mp hxA).2
        have heq : (⟨x.1, hxQ⟩ : {z : Fin n // z ∈ Q}) = x := Subtype.ext rfl
        rwa [heq] at hlt
      omega
    · simp only [hxA, hyA, ↓reduceDIte, ne_eq, Fin.mk.injEq]
      have hlt : (c y).val < r1 := by
        obtain ⟨hyQ, hlt⟩ := (Finset.mem_filter.mp hyA).2
        have heq : (⟨y.1, hyQ⟩ : {z : Fin n // z ∈ Q}) = y := Subtype.ext rfl
        rwa [heq] at hlt
      omega
    · simp only [hxA, hyA, ↓reduceDIte, ne_eq, Fin.mk.injEq]
      intro heq
      have hxB : x.1 ∈ Q \ A := Finset.mem_sdiff.mpr ⟨x.2, hxA⟩
      have hyB : y.1 ∈ Q \ A := Finset.mem_sdiff.mpr ⟨y.2, hyA⟩
      exact cB.valid (show (G.induce {v : Fin n | v ∈ Q \ A}).Adj ⟨x.1, hxB⟩ ⟨y.1, hyB⟩ from hxy)
        (Fin.ext (by omega))

/-- **Main Theorem (`erdos_lovasz_tihany_alpha_le_2`)**:
The Erdős–Lovász Tihany Conjecture holds for ALL graphs with independence number `α(G) ≤ 2`,
for ALL `a ≥ 2`, `b ≥ 2`, and ALL `n ∈ ℕ`! (Balogh–Kostochka–Prince–Stiebitz 2009.) -/
theorem erdos_lovasz_tihany_alpha_le_2 {n : ℕ} :
    ∀ {a b : ℕ} (_ha : 2 ≤ a) (_hb : 2 ≤ b)
      (G : SimpleGraph (Fin n))
      (_hnot : ¬ G.Colorable (a + b - 2))
      (_hcf : G.CliqueFree (a + b - 1))
      (_halpha : ∀ x y z : Fin n, x ≠ y → y ≠ z → x ≠ z → G.Adj x y ∨ G.Adj y z ∨ G.Adj x z),
      ∃ S : Finset (Fin n),
        ¬ (G.induce {v : Fin n | v ∈ S}).Colorable (a - 1) ∧
        ¬ (G.induce {v : Fin n | v ∉ S}).Colorable (b - 1) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a b ha hb G hnot hcf halpha
    let k := a + b - 1
    have hk : 3 ≤ k := by omega
    -- Helper: lift a split from a strict induced subgraph on a Finset P (with P.card < n)
    have hsplit_sub : ∀ (P : Finset (Fin n)) (_hPlt : P.card < n)
        (a' b' : ℕ), 2 ≤ a' → 2 ≤ b' →
        ¬ (G.induce {v : Fin n | v ∈ P}).Colorable (a' + b' - 2) →
        (G.induce {v : Fin n | v ∈ P}).CliqueFree (a' + b' - 1) →
        ∃ S' : Finset (Fin n), S' ⊆ P ∧
          ¬ (G.induce {v : Fin n | v ∈ S'}).Colorable (a' - 1) ∧
          ¬ (G.induce {v : Fin n | v ∈ P \ S'}).Colorable (b' - 1) := by
      intro P hPlt a' b' ha' hb' hnotP hcfP
      let e : {v : Fin n // v ∈ P} ≃ Fin P.card := Fintype.equivFinOfCardEq (by simp)
      let GP : SimpleGraph (Fin P.card) := {
        Adj := fun x y => G.Adj (e.symm x).1 (e.symm y).1
        symm := ⟨fun _ _ h => h.symm⟩
        loopless := ⟨fun x h => h.ne rfl⟩
      }
      have hnotGP : ¬ GP.Colorable (a' + b' - 2) := by
        rintro ⟨c⟩; apply hnotP
        refine ⟨Coloring.mk (fun v => c (e v)) (fun {x y} hxy => ?_)⟩
        have hxy' : GP.Adj (e x) (e y) := by simp only [GP, Equiv.symm_apply_apply]; exact hxy
        exact c.valid hxy'
      have hcfGP : GP.CliqueFree (a' + b' - 1) := by
        intro K hK
        let K' : Finset {v : Fin n // v ∈ P} := K.image e.symm
        have hK'_card : K'.card = a' + b' - 1 := by
          rw [Finset.card_image_of_injective _ e.symm.injective, hK.card_eq]
        have hK'_clique : (G.induce {v : Fin n | v ∈ P}).IsClique (K' : Set {v : Fin n // v ∈ P}) := by
          intro x hx y hy hxy
          rcases Finset.mem_image.mp hx with ⟨x', hx', rfl⟩
          rcases Finset.mem_image.mp hy with ⟨y', hy', rfl⟩
          have hne : x' ≠ y' := fun h => hxy (h ▸ rfl)
          exact hK.isClique hx' hy' hne
        exact hcfP K' ⟨hK'_clique, hK'_card⟩
      have halphaGP : ∀ x y z : Fin P.card, x ≠ y → y ≠ z → x ≠ z →
          GP.Adj x y ∨ GP.Adj y z ∨ GP.Adj x z := by
        intro x y z hxy hyz hxz
        exact halpha (e.symm x).1 (e.symm y).1 (e.symm z).1
          (fun h => hxy (e.symm.injective (Subtype.ext h)))
          (fun h => hyz (e.symm.injective (Subtype.ext h)))
          (fun h => hxz (e.symm.injective (Subtype.ext h)))
      obtain ⟨S0, hS0a, hS0b⟩ := ih P.card hPlt ha' hb' GP hnotGP hcfGP halphaGP
      let S' : Finset (Fin n) := S0.image (fun x => (e.symm x).1)
      have hS'_sub : S' ⊆ P := by
        intro v hv; rcases Finset.mem_image.mp hv with ⟨x, _, rfl⟩; exact (e.symm x).2
      refine ⟨S', hS'_sub, ?_, ?_⟩
      · rintro ⟨c⟩; apply hS0a
        refine ⟨Coloring.mk (fun x => c ⟨(e.symm x.1).1, Finset.mem_image.mpr ⟨x.1, x.2, rfl⟩⟩) ?_⟩
        intro x y hxy
        exact c.valid (show (G.induce {v : Fin n | v ∈ S'}).Adj _ _ from hxy)
      · rintro ⟨c⟩; apply hS0b
        refine ⟨Coloring.mk (fun x =>
          have hmem : (e.symm x.1).1 ∈ P \ S' := by
            refine Finset.mem_sdiff.mpr ⟨(e.symm x.1).2, fun hS => x.2 ?_⟩
            rcases Finset.mem_image.mp hS with ⟨y, hyS0, hy_eq⟩
            have : y = x.1 := e.symm.injective (Subtype.ext hy_eq)
            exact this ▸ hyS0
          c ⟨(e.symm x.1).1, hmem⟩) ?_⟩
        intro x y hxy
        exact c.valid (show (G.induce {v : Fin n | v ∈ P \ S'}).Adj _ _ from hxy)
    -- Step 1: Vertex-criticality! If G - v is still not (k - 1)-colorable, recurse on P = univ.erase v!
    by_cases hvc : ∀ v : Fin n, (G.induce {x : Fin n | x ≠ v}).Colorable (k - 1)
    · -- Step 2: n > k, M* = 2 * (n - k) ≥ 2, and every vertex v is avoided by a max matching of Gᶜ!
      have hnk : k < n := by
        by_contra hle
        by_cases hlt : n < k
        · exact hnot ⟨Coloring.mk (fun v => ⟨v.val, by have := v.isLt; omega⟩)
            (fun hxy heq => hxy.ne (Fin.ext (by simpa using heq)))⟩
        · have hneq : n = k := by omega
          have hne_adj : ∃ u v : Fin n, u ≠ v ∧ ¬ G.Adj u v := by
            by_contra hall; push Not at hall
            exact hcf Finset.univ ⟨fun a _ b _ hab => hall a b hab, by simp [hneq, k]⟩
          obtain ⟨u, v, huv, hnadj⟩ := hne_adj
          let fn : Fin n → Fin n := fun x => if x = u then v else if x = v then u else x
          let f : Matching Gᶜ := ⟨fn, fun x => by
            dsimp only [fn]; by_cases h1 : x = u
            · subst h1; simp [huv.symm]
            · by_cases h2 : x = v
              · subst h2; simp [huv]
              · simp [h1, h2],
            fun x hne => by
              dsimp only [fn] at hne ⊢
              by_cases h1 : x = u
              · subst h1; simpa using ⟨huv, hnadj⟩
              · by_cases h2 : x = v
                · subst h2; simp only [huv.symm, ↓reduceIte]; exact ⟨huv.symm, fun h => hnadj h.symm⟩
                · simp [h1, h2] at hne⟩
          have h2 : 2 ≤ (matched f).card := by
            have hsub : ({u, v} : Finset (Fin n)) ⊆ matched f := by
              intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              simp only [matched, Finset.mem_filter, Finset.mem_univ, true_and, f, fn]
              rcases hx with rfl | rfl
              · simpa using huv.symm
              · simp [huv.symm, huv]
            calc 2 = ({u, v} : Finset (Fin n)).card := (Finset.card_pair huv).symm
              _ ≤ (matched f).card := Finset.card_le_card hsub
          exact hnot ((colorable_of_compl_matching G f).mono (by omega))
      let Mstar := 2 * (n - k)
      have hmax : ∀ f : Matching Gᶜ, (matched f).card ≤ Mstar := by
        intro f; by_contra hgt
        have heven : Even (matched f).card := by
          simpa [matched] using card_matched_inter_even f Finset.univ (fun _ _ => Finset.mem_univ _)
        rcases heven with ⟨m, hm⟩
        exact hnot ((colorable_of_compl_matching G f).mono (by omega))
      have hfc : ∀ v : Fin n, ∃ f : Matching Gᶜ, (matched f).card = Mstar ∧ f.fn v = v := by
        intro v
        obtain ⟨c⟩ := hvc v
        let S : Finset (Fin n) := {v}
        let c' : (G.induce {x : Fin n | x ∉ S}).Coloring (Fin (k - 1)) :=
          Coloring.mk (fun x => c ⟨x.1, by simpa [S] using x.2⟩)
            (fun hxy => c.valid (show (G.induce {x : Fin n | x ≠ v}).Adj _ _ from hxy))
        obtain ⟨f, hfS, hf_ge⟩ := compl_matching_of_colorable_sdiff G halpha S c'
        have hS1 : S.card = 1 := Finset.card_singleton v
        have hf_le := hmax f
        refine ⟨f, by omega, hfS v (by simp [S])⟩
      -- Step 3: Pick v₀ and let C be the connected component of v₀ in Gᶜ!
      let v₀ : Fin n := ⟨0, by omega⟩
      let C : Finset (Fin n) := Finset.univ.filter (fun v => Gᶜ.Reachable v₀ v)
      have hv₀C : v₀ ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Reachable.refl v₀⟩
      -- Case A: C = univ (Gᶜ is connected!)
      by_cases hC_all : C = Finset.univ
      · obtain ⟨f₀, hf₀_card, hf₀_v₀⟩ := hfc v₀
        -- By Gallai's Lemma, v₀ is the UNIQUE unmatched vertex of f₀, so Mstar = n - 1 ⇒ n = 2*a + 2*b - 3!
        have hmatched_eq : matched f₀ = Finset.univ.erase v₀ := by
          ext v; simp only [matched, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
          constructor
          · intro hne; exact ⟨fun h => hne (h ▸ hf₀_v₀), trivial⟩
          · rintro ⟨hne, _⟩ hfv
            have hreach : Gᶜ.Reachable v₀ v := (Finset.mem_filter.mp (hC_all.symm ▸ Finset.mem_univ v)).2
            exact gallai_no_two_unmatched_same_component Gᶜ Mstar hmax hfc f₀ hf₀_card v₀ v hne.symm hf₀_v₀ hfv hreach
        have hn_eq : n = 2 * a + 2 * b - 3 := by
          have h1 : (matched f₀).card = n - 1 := by rw [hmatched_eq, Finset.card_erase_of_mem (Finset.mem_univ _)]; simp
          omega
        -- Subcase A1: a = 2
        by_cases ha2 : a = 2
        · -- Since n = 2b + 1 ≥ 5 and α(G) ≤ 2, G has an edge u v!
          have h3n : 3 ≤ n := by omega
          let x0 : Fin n := ⟨0, by omega⟩
          let x1 : Fin n := ⟨1, by omega⟩
          let x2 : Fin n := ⟨2, by omega⟩
          have hedge : ∃ u v : Fin n, G.Adj u v := by
            rcases halpha x0 x1 x2 (by simp [x0, x1]) (by simp [x1, x2]) (by simp [x0, x2]) with h | h | h
            · exact ⟨x0, x1, h⟩
            · exact ⟨x1, x2, h⟩
            · exact ⟨x0, x2, h⟩
          obtain ⟨u, v, huv⟩ := hedge
          let S : Finset (Fin n) := {u, v}
          refine ⟨S, ?_, ?_⟩
          · rintro ⟨c⟩
            have hu : u ∈ S := by simp [S]
            have hv : v ∈ S := by simp [S]
            have hcol_eq : c ⟨u, hu⟩ = c ⟨v, hv⟩ := by
              have h1 := (c ⟨u, hu⟩).isLt; have h2 := (c ⟨v, hv⟩).isLt; exact Fin.ext (by omega)
            exact c.valid (show (G.induce {x : Fin n | x ∈ S}).Adj ⟨u, hu⟩ ⟨v, hv⟩ from huv) hcol_eq
          · have hSc_card : 2 * b - 1 ≤ Sᶜ.card := by
              rw [Finset.card_compl, Fintype.card_fin, Finset.card_pair huv.ne]; omega
            rintro ⟨c⟩
            have hnotSc := not_colorable_of_card_ge_two_mul_sub_one (by omega) G halpha Sᶜ hSc_card
            exact hnotSc ⟨Coloring.mk (fun x => c ⟨x.1, Finset.mem_compl.mp x.2⟩)
              (fun hxy => c.valid (show (G.induce {x : Fin n | x ∉ S}).Adj _ _ from hxy))⟩
        -- Subcase A2: b = 2
        · by_cases hb2 : b = 2
          · let x0 : Fin n := ⟨0, by omega⟩
            let x1 : Fin n := ⟨1, by omega⟩
            let x2 : Fin n := ⟨2, by omega⟩
            have hedge : ∃ u v : Fin n, G.Adj u v := by
              rcases halpha x0 x1 x2 (by simp [x0, x1]) (by simp [x1, x2]) (by simp [x0, x2]) with h | h | h
              · exact ⟨x0, x1, h⟩
              · exact ⟨x1, x2, h⟩
              · exact ⟨x0, x2, h⟩
            obtain ⟨u, v, huv⟩ := hedge
            let T : Finset (Fin n) := {u, v}
            let S : Finset (Fin n) := Tᶜ
            refine ⟨S, ?_, ?_⟩
            · have hS_card : 2 * a - 1 ≤ S.card := by
                rw [Finset.card_compl, Fintype.card_fin, Finset.card_pair huv.ne]; omega
              exact not_colorable_of_card_ge_two_mul_sub_one (by omega) G halpha S hS_card
            · rintro ⟨c⟩
              have hu : u ∉ S := by simp [S, T]
              have hv : v ∉ S := by simp [S, T]
              have hcol_eq : c ⟨u, hu⟩ = c ⟨v, hv⟩ := by
                have h1 := (c ⟨u, hu⟩).isLt; have h2 := (c ⟨v, hv⟩).isLt; exact Fin.ext (by omega)
              exact c.valid (show (G.induce {x : Fin n | x ∉ S}).Adj ⟨u, hu⟩ ⟨v, hv⟩ from huv) hcol_eq
          -- Subcase A3: a ≥ 3 and b ≥ 3!
          · by_cases hdeg : ∃ w : Fin n, a ≤ (Finset.univ.filter (fun x : Fin n => Gᶜ.Adj w x)).card
            · obtain ⟨w, hw⟩ := hdeg
              obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hw
              -- S is a K_a clique in G (since every x ∈ S is non-adjacent to w in G and α(G) ≤ 2)!
              refine ⟨S, ?_, ?_⟩
              · rintro ⟨c⟩
                have hinj : Function.Injective c := by
                  intro x y hxy; by_contra hne
                  have hxS := hS_sub x.2
                  have hyS := hS_sub y.2
                  have hwx : w ≠ x.1 ∧ ¬ G.Adj w x.1 := (Finset.mem_filter.mp hxS).2
                  have hwy : w ≠ y.1 ∧ ¬ G.Adj w y.1 := (Finset.mem_filter.mp hyS).2
                  have hxy_ne : x.1 ≠ y.1 := fun h => hne (Subtype.ext h)
                  have hadj : G.Adj x.1 y.1 := by
                    rcases halpha w x.1 y.1 hwx.1 hxy_ne hwy.1 with h | h | h
                    · exact absurd h hwx.2
                    · exact h
                    · exact absurd h hwy.2
                  exact c.valid (show (G.induce {v : Fin n | v ∈ S}).Adj x y from hadj) hxy
                have hle := Fintype.card_le_of_injective c hinj
                have hcardS : Fintype.card {v : Fin n | v ∈ S} = S.card :=
                  Fintype.card_of_subtype S (fun _ => by simp)
                rw [hcardS, hS_card, Fintype.card_fin] at hle; omega
              · have hSc_card : 2 * b - 1 ≤ Sᶜ.card := by
                  rw [Finset.card_compl, Fintype.card_fin, hS_card]; omega
                rintro ⟨c⟩
                exact not_colorable_of_card_ge_two_mul_sub_one (by omega) G halpha Sᶜ hSc_card
                  ⟨Coloring.mk (fun x => c ⟨x.1, Finset.mem_compl.mp x.2⟩)
                    (fun hxy => c.valid (show (G.induce {x : Fin n | x ∉ S}).Adj _ _ from hxy))⟩
            · push Not at hdeg
              let NonNbr : Finset (Fin n) := Finset.univ.filter (fun x : Fin n => ¬ Gᶜ.Adj v₀ x)
              have hv₀_mem : v₀ ∈ NonNbr := by simp [NonNbr]
              have hNN_card : 2 * b - 2 ≤ NonNbr.card := by
                have hcomp : NonNbr.card + (Finset.univ.filter (fun x : Fin n => Gᶜ.Adj v₀ x)).card = n := by
                  rw [← Finset.card_union_of_disjoint]
                  · have : NonNbr ∪ Finset.univ.filter (fun x : Fin n => Gᶜ.Adj v₀ x) = Finset.univ := by
                      ext x; simp [NonNbr]; tauto
                    rw [this]; simp
                  · rw [Finset.disjoint_left]; intro x hx1 hx2
                    exact (Finset.mem_filter.mp hx1).2 (Finset.mem_filter.mp hx2).2
                have hlt := hdeg v₀
                omega
              have herase_card : 2 * b - 3 ≤ (NonNbr.erase v₀).card := by
                rw [Finset.card_erase_of_mem hv₀_mem]; omega
              obtain ⟨T', hT'_sub, hT'_card⟩ := Finset.exists_subset_card_eq herase_card
              let T : Finset (Fin n) := insert v₀ T'
              have hv₀_not_T' : v₀ ∉ T' := fun h => (Finset.mem_erase.mp (hT'_sub h)).1 rfl
              have hT_card : T.card = 2 * b - 2 := by
                rw [Finset.card_insert_of_notMem hv₀_not_T', hT'_card]; omega
              have hapex : ∀ x ∈ T, x ≠ v₀ → G.Adj v₀ x := by
                intro x hxT hxv
                have hxT' : x ∈ T' := (Finset.mem_insert.mp hxT).resolve_left hxv
                have hxNN : x ∈ NonNbr := Finset.mem_of_mem_erase (hT'_sub hxT')
                have hnGc : ¬ Gᶜ.Adj v₀ x := (Finset.mem_filter.mp hxNN).2
                by_contra hnG; exact hnGc ⟨hxv.symm, hnG⟩
              let S : Finset (Fin n) := Tᶜ
              refine ⟨S, ?_, ?_⟩
              · have hS_card : 2 * a - 1 ≤ S.card := by
                  rw [Finset.card_compl, Fintype.card_fin, hT_card]; omega
                exact not_colorable_of_card_ge_two_mul_sub_one (by omega) G halpha S hS_card
              · rintro ⟨c⟩
                exact not_colorable_of_apex_and_card_ge_two_mul_sub_two hb G halpha T (by omega)
                  (Finset.mem_insert_self v₀ T') hapex
                  ⟨Coloring.mk (fun x => c ⟨x.1, by simp [S, x.2]⟩)
                    (fun hxy => c.valid (show (G.induce {x : Fin n | x ∉ S}).Adj _ _ from hxy))⟩
      -- Case B: C ≠ univ (Gᶜ is disconnected! G is the complete join of G[C] and G[Cᶜ]!)
      · have hCc_ne : Cᶜ.Nonempty := by
          by_contra hempty
          rw [Finset.not_nonempty_iff_eq_empty, Finset.compl_eq_empty_iff] at hempty
          exact hC_all hempty
        have hC_lt : C.card < n := by
          have hsum : C.card + Cᶜ.card = n := by rw [Finset.card_add_card_compl, Fintype.card_fin]
          have hpos := Finset.card_pos.mpr hCc_ne; omega
        have hCc_lt : Cᶜ.card < n := by
          have hsum : C.card + Cᶜ.card = n := by rw [Finset.card_add_card_compl, Fintype.card_fin]
          have hpos : 0 < C.card := Finset.card_pos.mpr ⟨v₀, hv₀C⟩; omega
        -- Complete join between C and Cᶜ in G!
        have hjoin_C : ∀ x ∈ C, ∀ y ∈ Cᶜ, G.Adj x y := by
          intro x hxC y hyCc
          have hrx : Gᶜ.Reachable v₀ x := (Finset.mem_filter.mp hxC).2
          have hnry : ¬ Gᶜ.Reachable v₀ y := fun h =>
            (Finset.mem_compl.mp hyCc) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          have hxy_ne : x ≠ y := fun h => hnry (h ▸ hrx)
          by_contra hnG
          exact hnry (hrx.trans (SimpleGraph.Adj.reachable ⟨hxy_ne, hnG⟩))
        -- Exact chromatic numbers c1 = (C.card + 1) / 2 on C, c2 = k - c1 on Cᶜ!
        obtain ⟨f₀, hf₀_card, hf₀_v₀⟩ := hfc v₀
        have hC_inv : ∀ (f : Matching Gᶜ), ∀ v ∈ C, f.fn v ∈ C := by
          intro f v hv
          have hr := (Finset.mem_filter.mp hv).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          by_cases hfv : f.fn v = v
          · rwa [hfv]
          · exact hr.trans (SimpleGraph.Adj.reachable (f.adj_of_ne v hfv))
        have hC_matched : C.filter (fun v => f₀.fn v ≠ v) = C.erase v₀ := by
          ext v; simp only [Finset.mem_filter, Finset.mem_erase]
          constructor
          · rintro ⟨hvC, hne⟩; exact ⟨fun h => hne (h ▸ hf₀_v₀), hvC⟩
          · rintro ⟨hne, hvC⟩
            exact ⟨hvC, fun hfv => gallai_no_two_unmatched_same_component Gᶜ Mstar hmax hfc
              f₀ hf₀_card v₀ v hne.symm hf₀_v₀ hfv (Finset.mem_filter.mp hvC).2⟩
        have hC_odd : Odd C.card := by
          have hev := card_matched_inter_even f₀ C (hC_inv f₀)
          rw [hC_matched, Finset.card_erase_of_mem hv₀C] at hev
          rcases hev with ⟨t, ht⟩
          have hpos : 0 < C.card := Finset.card_pos.mpr ⟨v₀, hv₀C⟩
          exact ⟨t, by omega⟩
        rcases hC_odd with ⟨m1, hm1⟩
        let c1 := m1 + 1
        let c2 := k - c1
        have hC_not : ¬ (G.induce {v : Fin n | v ∈ C}).Colorable (c1 - 1) :=
          not_colorable_of_card_ge_two_mul_sub_one (by omega) G halpha C (by omega)
        -- Color G[C] with c1 colors using f₀ restricted to C!
        have hC_col : (G.induce {v : Fin n | v ∈ C}).Colorable c1 := by
          let eC : {v : Fin n // v ∈ C} ≃ Fin C.card := Fintype.equivFinOfCardEq (by simp)
          let GC : SimpleGraph (Fin C.card) := {
            Adj := fun x y => G.Adj (eC.symm x).1 (eC.symm y).1
            symm := ⟨fun _ _ h => h.symm⟩
            loopless := ⟨fun x h => h.ne rfl⟩
          }
          let fC : Matching GCᶜ := {
            fn := fun x => eC ⟨f₀.fn (eC.symm x).1, hC_inv f₀ (eC.symm x).1 (eC.symm x).2⟩
            invol := fun x => by simp [f₀.invol]
            adj_of_ne := fun x hne => by
              have hne' : f₀.fn (eC.symm x).1 ≠ (eC.symm x).1 := fun h => hne (by simp [h])
              have hadj := f₀.adj_of_ne (eC.symm x).1 hne'
              refine ⟨hne.symm, fun hG => hadj.2 ?_⟩
              simpa [GC] using hG
          }
          have hfC_card : (matched fC).card = 2 * m1 := by
            have hbij : (matched fC).card = (C.filter (fun v => f₀.fn v ≠ v)).card := by
              refine Finset.card_bij (fun x _ => (eC.symm x).1) ?_ ?_ ?_
              · intro x hx
                have hne : fC.fn x ≠ x := (Finset.mem_filter.mp hx).2
                refine Finset.mem_filter.mpr ⟨(eC.symm x).2, fun h => hne (by simp [fC, h])⟩
              · intro x _ y _ hxy; exact eC.symm.injective (Subtype.ext hxy)
              · intro v hv
                have hvC := (Finset.mem_filter.mp hv).1
                have hne := (Finset.mem_filter.mp hv).2
                refine ⟨eC ⟨v, hvC⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => hne ?_⟩, by simp⟩
                have := congrArg (fun z => (eC.symm z).1) h
                simpa [fC] using this
            rw [hbij, hC_matched, Finset.card_erase_of_mem hv₀C, hm1]; omega
          have hcolGC := colorable_of_compl_matching GC fC
          obtain ⟨colGC⟩ := hcolGC.mono (by omega : C.card - (matched fC).card / 2 ≤ c1)
          exact ⟨Coloring.mk (fun v => colGC (eC v)) (fun {x y} hxy =>
            colGC.valid (show GC.Adj (eC x) (eC y) by simpa [GC] using hxy))⟩
        -- And G[Cᶜ] is c2-colorable (using f₀ on Cᶜ) and NOT (c2 - 1)-colorable!
        have hc1_lt_k : c1 < k := by
          by_contra hge
          -- If c1 ≥ k, then C has 2k - 1 vertices, impossible since Cᶜ is nonempty and f₀ has 2(n-k) matched vertices:
          -- actually (matched f₀ ∩ C) = 2*m1 ≤ Mstar = 2*(n - k), and |Cᶜ| ≥ 1,
          -- even simpler: if c1 ≥ k, then G[C] is not (k - 1)-colorable, contradicting hvc w for w ∈ Cᶜ!
          obtain ⟨w, hwCc⟩ := hCc_ne
          obtain ⟨cw⟩ := hvc w
          apply hC_not
          refine ⟨Coloring.mk (fun x =>
            have hxw : x.1 ≠ w := fun h => (Finset.mem_compl.mp hwCc) (h ▸ x.2)
            ⟨(cw ⟨x.1, hxw⟩).val, by have := (cw ⟨x.1, hxw⟩).isLt; omega⟩) ?_⟩
          intro x y hxy heq
          have hxw : x.1 ≠ w := fun h => (Finset.mem_compl.mp hwCc) (h ▸ x.2)
          have hyw : y.1 ≠ w := fun h => (Finset.mem_compl.mp hwCc) (h ▸ y.2)
          exact cw.valid (show (G.induce {z : Fin n | z ≠ w}).Adj ⟨x.1, hxw⟩ ⟨y.1, hyw⟩ from hxy)
            (Fin.ext (by simpa using heq))
        have hCc_not : ¬ (G.induce {v : Fin n | v ∈ Cᶜ}).Colorable (c2 - 1) := by
          rintro ⟨colCc⟩
          obtain ⟨colC⟩ := hC_col
          apply hnot
          refine ⟨Coloring.mk (fun v =>
            if hvC : v ∈ C then ⟨(colC ⟨v, hvC⟩).val, by have := (colC ⟨v, hvC⟩).isLt; omega⟩
            else ⟨c1 + (colCc ⟨v, Finset.mem_compl.mpr hvC⟩).val,
              by have := (colCc ⟨v, Finset.mem_compl.mpr hvC⟩).isLt; omega⟩) ?_⟩
          intro x y hxy
          by_cases hxC : x ∈ C <;> by_cases hyC : y ∈ C
          · simp only [hxC, hyC, ↓reduceDIte, ne_eq, Fin.mk.injEq]
            intro heq; exact colC.valid (show (G.induce {v : Fin n | v ∈ C}).Adj ⟨x, hxC⟩ ⟨y, hyC⟩ from hxy) (Fin.ext heq)
          · simp only [hxC, hyC, ↓reduceDIte, ne_eq, Fin.mk.injEq]; have := (colC ⟨x, hxC⟩).isLt; omega
          · simp only [hxC, hyC, ↓reduceDIte, ne_eq, Fin.mk.injEq]; have := (colC ⟨y, hyC⟩).isLt; omega
          · simp only [hxC, hyC, ↓reduceDIte, ne_eq, Fin.mk.injEq]
            intro heq
            exact colCc.valid (show (G.induce {v : Fin n | v ∈ Cᶜ}).Adj ⟨x, Finset.mem_compl.mpr hxC⟩ ⟨y, Finset.mem_compl.mpr hyC⟩ from hxy)
              (Fin.ext (by omega))
        have hCc_col : (G.induce {v : Fin n | v ∈ Cᶜ}).Colorable c2 := by
          -- f₀ is invariant on Cᶜ too, with (matched f₀ ∩ Cᶜ).card = Mstar - 2*m1 = 2*(Cᶜ.card - c2)!
          have hCc_inv : ∀ v ∈ Cᶜ, f₀.fn v ∈ Cᶜ := fun v hv =>
            Finset.mem_compl.mpr (fun hfvC => (Finset.mem_compl.mp hv) (by have := hC_inv f₀ _ hfvC; rwa [f₀.invol] at this))
          let eCc : {v : Fin n // v ∈ Cᶜ} ≃ Fin Cᶜ.card :=
            Fintype.equivFinOfCardEq (Fintype.card_of_subtype Cᶜ (fun _ => by simp))
          let GCc : SimpleGraph (Fin Cᶜ.card) := {
            Adj := fun x y => G.Adj (eCc.symm x).1 (eCc.symm y).1
            symm := ⟨fun _ _ h => h.symm⟩
            loopless := ⟨fun x h => h.ne rfl⟩
          }
          let fCc : Matching GCcᶜ := {
            fn := fun x => eCc ⟨f₀.fn (eCc.symm x).1, hCc_inv (eCc.symm x).1 (eCc.symm x).2⟩
            invol := fun x => by simp [f₀.invol]
            adj_of_ne := fun x hne => by
              have hne' : f₀.fn (eCc.symm x).1 ≠ (eCc.symm x).1 := fun h => hne (by simp [h])
              have hadj := f₀.adj_of_ne (eCc.symm x).1 hne'
              refine ⟨hne.symm, fun hG => hadj.2 ?_⟩
              simpa [GCc] using hG
          }
          have hfCc_card : (matched fCc).card = Mstar - 2 * m1 := by
            have hbij : (matched fCc).card = (Cᶜ.filter (fun v => f₀.fn v ≠ v)).card := by
              refine Finset.card_bij (fun x _ => (eCc.symm x).1) ?_ ?_ ?_
              · intro x hx
                have hne : fCc.fn x ≠ x := (Finset.mem_filter.mp hx).2
                refine Finset.mem_filter.mpr ⟨(eCc.symm x).2, fun h => hne (by simp [fCc, h])⟩
              · intro x _ y _ hxy; exact eCc.symm.injective (Subtype.ext hxy)
              · intro v hv
                have hvCc := (Finset.mem_filter.mp hv).1
                have hne := (Finset.mem_filter.mp hv).2
                refine ⟨eCc ⟨v, hvCc⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => hne ?_⟩, by simp⟩
                have := congrArg (fun z => (eCc.symm z).1) h
                simpa [fCc] using this
            have hsplit : (matched f₀).card = (C.filter (fun v => f₀.fn v ≠ v)).card + (Cᶜ.filter (fun v => f₀.fn v ≠ v)).card := by
              rw [← Finset.card_union_of_disjoint]
              · congr 1; ext v; simp [matched, Finset.mem_union, Finset.mem_filter, Finset.mem_compl]; tauto
              · rw [Finset.disjoint_left]; intro v hv1 hv2
                exact (Finset.mem_compl.mp (Finset.mem_filter.mp hv2).1) (Finset.mem_filter.mp hv1).1
            have hC_m : (C.filter (fun v => f₀.fn v ≠ v)).card = 2 * m1 := by
              rw [hC_matched, Finset.card_erase_of_mem hv₀C, hm1]; omega
            omega
          have hsum_n : C.card + Cᶜ.card = n := by rw [Finset.card_add_card_compl, Fintype.card_fin]
          have hcolGCc := colorable_of_compl_matching GCc fCc
          obtain ⟨colGCc⟩ := hcolGCc.mono (by omega : Cᶜ.card - (matched fCc).card / 2 ≤ c2)
          exact ⟨Coloring.mk (fun v => colGCc (eCc v)) (fun {x y} hxy =>
            colGCc.valid (show GCc.Adj (eCc x) (eCc y) by simpa [GCc] using hxy))⟩
        -- Either G[C] is K_{c1}-free OR G[Cᶜ] is K_{c2}-free!
        have hor_cf : (G.induce {v : Fin n | v ∈ C}).CliqueFree c1 ∨
            (G.induce {v : Fin n | v ∈ Cᶜ}).CliqueFree c2 := by
          by_contra hboth; push Not at hboth
          simp only [SimpleGraph.CliqueFree, not_forall, not_not] at hboth
          obtain ⟨⟨K1, hK1⟩, ⟨K2, hK2⟩⟩ := hboth
          let K : Finset (Fin n) := K1.image Subtype.val ∪ K2.image Subtype.val
          have hdisjK : Disjoint (K1.image Subtype.val) (K2.image Subtype.val) := by
            rw [Finset.disjoint_left]; intro x hx1 hx2
            rcases Finset.mem_image.mp hx1 with ⟨a, _, rfl⟩
            rcases Finset.mem_image.mp hx2 with ⟨b, _, hb_eq⟩
            have haC : a.1 ∈ C := a.2
            have hbCc : b.1 ∈ Cᶜ := b.2
            exact (Finset.mem_compl.mp hbCc) (hb_eq ▸ haC)
          have hK_card : K.card = k := by
            rw [Finset.card_union_of_disjoint hdisjK,
                Finset.card_image_of_injective _ Subtype.val_injective,
                Finset.card_image_of_injective _ Subtype.val_injective,
                hK1.card_eq, hK2.card_eq]; omega
          have hK_clique : G.IsClique (K : Set (Fin n)) := by
            intro x hx y hy hxy
            simp only [K, Finset.coe_union, Set.mem_union, Finset.mem_coe, Finset.mem_image] at hx hy
            rcases hx with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ <;> rcases hy with ⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩
            · exact hK1.isClique ha hb (fun h => hxy (congrArg Subtype.val h))
            · exact hjoin_C a.1 a.2 b.1 b.2
            · exact (hjoin_C b.1 b.2 a.1 a.2).symm
            · exact hK2.isClique ha hb (fun h => hxy (congrArg Subtype.val h))
          exact hcf K ⟨hK_clique, hK_card⟩
        -- Unify both sides into (P, Q, p, q) where G[P] is K_p-free and P, Q are complete join!
        have hjoin_solve : ∀ (P Q : Finset (Fin n)) (p q : ℕ),
            P.card < n → Disjoint P Q → P ∪ Q = Finset.univ →
            (∀ x ∈ P, ∀ y ∈ Q, G.Adj x y) →
            1 ≤ p → 1 ≤ q → p + q = k →
            ¬ (G.induce {v : Fin n | v ∈ P}).Colorable (p - 1) →
            (G.induce {v : Fin n | v ∈ P}).CliqueFree p →
            ¬ (G.induce {v : Fin n | v ∈ Q}).Colorable (q - 1) →
            (G.induce {v : Fin n | v ∈ Q}).Colorable q →
            ∃ S : Finset (Fin n),
              ¬ (G.induce {v : Fin n | v ∈ S}).Colorable (a - 1) ∧
              ¬ (G.induce {v : Fin n | v ∉ S}).Colorable (b - 1) := by
          intro P Q p q hPlt hPQ_disj hPQ_univ hPQ_join hp1 hq1 hpq hP_not hP_cf hQ_not hQ_col
          -- Notice p ≥ 3 (since G[P] is K_p-free and not (p - 1)-colorable)!
          have hp3 : 3 ≤ p := by
            by_contra hlt
            by_cases hp1' : p = 1
            · subst hp1'; apply hP_not
              exact ⟨Coloring.mk (fun x => False.elim (hP_cf {x} ⟨by simp, by simp⟩))
                (fun {x} _ _ => False.elim (hP_cf {x} ⟨by simp, by simp⟩))⟩
            · have hp2 : p = 2 := by omega
              subst hp2; apply hP_not
              refine ⟨Coloring.mk (fun _ => ⟨0, by omega⟩) (fun {x y} hxy _ => ?_)⟩
              exact hP_cf {x, y} ⟨fun u hu v hv huv => by
                simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
                rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
                · exact absurd rfl huv
                · exact hxy
                · exact hxy.symm
                · exact absurd rfl huv,
                Finset.card_pair hxy.ne⟩
          -- Branch 1: q ≤ a - 2
          by_cases hqa : q ≤ a - 2
          · obtain ⟨SP, hSP_sub, hSPa, hSPb⟩ := hsplit_sub P hPlt (a - q) b (by omega) hb
              (by convert hP_not using 2; omega) (by convert hP_cf using 1; omega)
            let S := Q ∪ SP
            refine ⟨S, ?_, ?_⟩
            · have hjoin_QSP : ∀ x ∈ Q, ∀ y ∈ SP, G.Adj x y := fun x hx y hy => (hPQ_join y (hSP_sub hy) x hx).symm
              have hnotJ := not_colorable_of_join hq1 (by omega : 1 ≤ a - q) G Q SP hjoin_QSP hQ_not hSPa
              convert hnotJ using 2; omega
            · have hSc_eq : {v : Fin n | v ∉ S} = {v : Fin n | v ∈ P \ SP} := by
                ext v; simp only [Set.mem_setOf_eq, S, Finset.mem_union, not_or, Finset.mem_sdiff]
                have hvU : v ∈ P ∨ v ∈ Q := Finset.mem_union.mp (hPQ_univ.symm ▸ Finset.mem_univ v)
                constructor
                · rintro ⟨hnQ, hnSP⟩; exact ⟨hvU.resolve_right hnQ, hnSP⟩
                · rintro ⟨hvP, hnSP⟩; exact ⟨fun hvQ => Finset.disjoint_left.mp hPQ_disj hvP hvQ, hnSP⟩
              rwa [hSc_eq]
          -- Branch 2: q ≤ b - 2
          · by_cases hqb : q ≤ b - 2
            · obtain ⟨SP, hSP_sub, hSPa, hSPb⟩ := hsplit_sub P hPlt a (b - q) ha (by omega)
                (by convert hP_not using 2; omega) (by convert hP_cf using 1; omega)
              refine ⟨SP, hSPa, ?_⟩
              have hjoin_QPS : ∀ x ∈ Q, ∀ y ∈ P \ SP, G.Adj x y :=
                fun x hx y hy => (hPQ_join y (Finset.mem_sdiff.mp hy).1 x hx).symm
              have hnotJ := not_colorable_of_join hq1 (by omega : 1 ≤ b - q) G Q (P \ SP) hjoin_QPS hQ_not hSPb
              have hSc_eq : {v : Fin n | v ∉ SP} = {v : Fin n | v ∈ Q ∪ (P \ SP)} := by
                ext v; simp only [Set.mem_setOf_eq, Finset.mem_union, Finset.mem_sdiff]
                have hvU : v ∈ P ∨ v ∈ Q := Finset.mem_union.mp (hPQ_univ.symm ▸ Finset.mem_univ v)
                constructor
                · intro hnSP; rcases hvU with hvP | hvQ
                  · exact Or.inr ⟨hvP, hnSP⟩
                  · exact Or.inl hvQ
                · rintro (hvQ | ⟨_, hnSP⟩)
                  · exact fun hvSP => Finset.disjoint_left.mp hPQ_disj (hSP_sub hvSP) hvQ
                  · exact hnSP
              rw [hSc_eq]
              convert hnotJ using 2; omega
            -- Branch 3: q ≥ a - 1 and q ≥ b - 1 (hence a ≥ 3, b ≥ 3)!
            · obtain ⟨A, hA_sub, hA_not, hB_not⟩ :=
                chromatic_partition_of_subset (by omega : 1 ≤ a - 2) (by omega : 1 ≤ q - (a - 2))
                  (by omega) G Q hQ_not hQ_col
              obtain ⟨SP, hSP_sub, hSPa, hSPb⟩ := hsplit_sub P hPlt 2 (p - 1) le_rfl (by omega)
                (by convert hP_not using 2; omega) (by convert hP_cf using 1; omega)
              let S := A ∪ SP
              refine ⟨S, ?_, ?_⟩
              · have hjoin_ASP : ∀ x ∈ A, ∀ y ∈ SP, G.Adj x y :=
                  fun x hx y hy => (hPQ_join y (hSP_sub hy) x (hA_sub hx)).symm
                have hnotJ := not_colorable_of_join (by omega : 1 ≤ a - 2) (by omega : 1 ≤ 2) G A SP
                  hjoin_ASP hA_not hSPa
                convert hnotJ using 2; omega
              · have hjoin_BPS : ∀ x ∈ Q \ A, ∀ y ∈ P \ SP, G.Adj x y :=
                  fun x hx y hy => (hPQ_join y (Finset.mem_sdiff.mp hy).1 x (Finset.mem_sdiff.mp hx).1).symm
                have hnotJ := not_colorable_of_join (by omega : 1 ≤ q - (a - 2)) (by omega : 1 ≤ p - 1)
                  G (Q \ A) (P \ SP) hjoin_BPS hB_not hSPb
                have hSc_eq : {v : Fin n | v ∉ S} = {v : Fin n | v ∈ (Q \ A) ∪ (P \ SP)} := by
                  ext v; simp only [Set.mem_setOf_eq, S, Finset.mem_union, not_or, Finset.mem_sdiff]
                  have hvU : v ∈ P ∨ v ∈ Q := Finset.mem_union.mp (hPQ_univ.symm ▸ Finset.mem_univ v)
                  constructor
                  · rintro ⟨hnA, hnSP⟩; rcases hvU with hvP | hvQ
                    · exact Or.inr ⟨hvP, hnSP⟩
                    · exact Or.inl ⟨hvQ, hnA⟩
                  · rintro (⟨hvQ, hnA⟩ | ⟨hvP, hnSP⟩)
                    · exact ⟨hnA, fun hvSP => Finset.disjoint_left.mp hPQ_disj (hSP_sub hvSP) hvQ⟩
                    · exact ⟨fun hvA => Finset.disjoint_left.mp hPQ_disj hvP (hA_sub hvA), hnSP⟩
                rw [hSc_eq]
                convert hnotJ using 2; omega
        rcases hor_cf with hC_cf | hCc_cf
        · exact hjoin_solve C Cᶜ c1 c2 hC_lt disjoint_compl_right (Finset.union_compl C)
            hjoin_C (by omega) (by omega) (by omega) hC_not hC_cf hCc_not hCc_col
        · exact hjoin_solve Cᶜ C c2 c1 hCc_lt disjoint_compl_left ((Finset.union_comm Cᶜ C).trans (Finset.union_compl C))
            (fun x hx y hy => (hjoin_C y hy x hx).symm) (by omega) (by omega) (by omega)
            hCc_not hCc_cf hC_not hC_col
    · -- G is NOT vertex-critical: pick v such that G - v is still not (k - 1)-colorable!
      push Not at hvc
      obtain ⟨v, hv_not⟩ := hvc
      let P : Finset (Fin n) := Finset.univ.erase v
      have hpos_n : 0 < n := Fin.pos v
      have hPlt : P.card < n := by rw [Finset.card_erase_of_mem (Finset.mem_univ _)]; simp; omega
      have hP_not : ¬ (G.induce {x : Fin n | x ∈ P}).Colorable (a + b - 2) := by
        rintro ⟨c⟩; apply hv_not
        refine ⟨Coloring.mk (fun x => c ⟨x.1, Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩⟩) ?_⟩
        intro x y hxy; exact c.valid (show (G.induce {z : Fin n | z ∈ P}).Adj _ _ from hxy)
      have hP_cf : (G.induce {x : Fin n | x ∈ P}).CliqueFree (a + b - 1) := by
        intro K hK
        exact hcf (K.image Subtype.val)
          ⟨fun x hx y hy hxy => by
            rcases Finset.mem_image.mp hx with ⟨a', ha', rfl⟩
            rcases Finset.mem_image.mp hy with ⟨b', hb', rfl⟩
            exact hK.isClique ha' hb' (fun h => hxy (congrArg Subtype.val h)),
           by rw [Finset.card_image_of_injective _ Subtype.val_injective, hK.card_eq]⟩
      obtain ⟨S', hS'_sub, hS'a, hS'b⟩ := hsplit_sub P hPlt a b ha hb hP_not hP_cf
      refine ⟨S', hS'a, ?_⟩
      rintro ⟨c⟩; apply hS'b
      refine ⟨Coloring.mk (fun x => c ⟨x.1, (Finset.mem_sdiff.mp x.2).2⟩) ?_⟩
      intro x y hxy; exact c.valid (show (G.induce {z : Fin n | z ∉ S'}).Adj _ _ from hxy)

end Erdos628TihanyAlphaLe2
