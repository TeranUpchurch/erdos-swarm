import Mathlib

/-!
# Erdős Problem #628 — All-`k` (`k ≥ 3`), All-`n` Independence Number Bound (`α(G) ≥ 3`)

**Main Theorem (`dc_alpha_ge_3_all_k`):**
For EVERY `k ≥ 3` and EVERY `n ∈ ℕ`, let `G` be a `k`-chromatic double-critical
graph on `Fin n` (`¬ G.Colorable (k - 1)`, `G.CliqueFree k`, and for every edge
`u v`, `G - {u, v}` is `(k - 2)`-colorable). Then `G` contains an independent set
of size `3` (i.e., `α(G) ≥ 3`):
  `∃ a b c : Fin n, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ ¬ G.Adj a b ∧ ¬ G.Adj b c ∧ ¬ G.Adj a c`.

**Proof Architecture (100% elementary, zero external graph-matching library):**
1. Represent a matching of the complement graph `H = Gᶜ` as a symmetric involution
   `f : Fin n → Fin n` (`f (f x) = x`, `f x ≠ x → H.Adj x (f x)`).
2. If `α(G) ≤ 2` (`H` is triangle-free), then every proper `r`-coloring of `G` (or
   any induced subgraph) corresponds to an involution `f` of `H` with
   `2 * (n - r) ≤ |matched(f)|`, and conversely every involution `f` of `H` yields
   a proper coloring of `G` with `n - |matched(f)| / 2` colors.
3. Hence `2 * (n - k)` is the maximum matched-vertex count `M*` of `H`, and by
   double-criticality, for EVERY non-edge `u v` of `H` (`G.Adj u v`), `H - {u, v}`
   still has a matching of size `M*` (and in particular every vertex `v` has a
   matching of size `M*` avoiding `v`, since `G` is `k`-vertex-critical / has no
   isolated vertices).
4. **Gallai's Lemma (1963) via Involution-Orbit Switching (`gallai_component_odd_factor_critical`):**
   If `H` has maximum matching size `M*` and `∀ v, ∃ f, IsMatching H f ∧ f v = v ∧ matched(f) = M*`,
   then in every connected component `C` of `H`, every maximum matching leaves AT MOST
   ONE vertex of `C` unmatched (so `|C| = |matched(f) ∩ C| + 1` is odd!).
5. Since `G` is `K_k`-free and `¬ G.Colorable (k - 1)`, `n > k`, so `M* = 2(n - k) ≥ 2`,
   meaning `H` has a connected component `C` with `|C| ≥ 3`. Since `H` is triangle-free,
   `C` contains two distinct non-adjacent vertices `u, v ∈ C` (an edge of `G`!).
6. Deleting `{u, v}` from `C` leaves `|C \ {u, v}| = |matched(f) ∩ C| - 1` vertices,
   so any matching of `H - {u, v}` has at most `|matched(f) ∩ C| - 2` matched vertices
   in `C`, hence at most `M* - 2` matched vertices total — contradicting `M*`!

Pure-math, all-`k`, all-`n`, standard Lean 4 axioms only.
-/

open SimpleGraph Finset
open scoped Classical

namespace Erdos628DCAlphaGe3AllK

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

/-- **Main Theorem (`dc_alpha_ge_3_all_k`)**:
For EVERY `k ≥ 3` and EVERY `n ∈ ℕ`, every `K_k`-free `k`-chromatic double-critical
graph `G` on `Fin n` (with no isolated vertices) has independence number `α(G) ≥ 3`! -/
theorem dc_alpha_ge_3_all_k {n k : ℕ} (hk : 3 ≤ k)
    (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (k - 1))
    (hcf : G.CliqueFree k)
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable (k - 2))
    (hno_iso : ∀ v : Fin n, ∃ w : Fin n, G.Adj v w) :
    ∃ a b c : Fin n, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ ¬ G.Adj a b ∧ ¬ G.Adj b c ∧ ¬ G.Adj a c := by
  by_contra hno
  push Not at hno
  have halpha : ∀ a b c : Fin n, a ≠ b → b ≠ c → a ≠ c → G.Adj a b ∨ G.Adj b c ∨ G.Adj a c := by
    intro a b c hab hbc hac
    by_contra h; push Not at h
    exact h.2.2 (hno a b c hab hbc hac h.1 h.2.1)
  -- 1. n > k (if n ≤ k, then either n < k ⇒ (k-1)-colorable, or n = k and G has a non-edge ⇒ (k-1)-colorable!)
  have hnk : k < n := by
    by_contra hle
    by_cases hlt : n < k
    · exact hnot ⟨Coloring.mk (fun v => ⟨v.val, by have := v.isLt; omega⟩)
        (fun hxy heq => hxy.ne (Fin.ext (by simpa using heq)))⟩
    · have hneq : n = k := by omega
      -- Since G is K_k-free and n = k, G has a non-edge u v, giving a (k - 1)-coloring!
      have hne_adj : ∃ u v : Fin n, u ≠ v ∧ ¬ G.Adj u v := by
        by_contra hall; push Not at hall
        have hK : G.IsNClique k Finset.univ := ⟨fun a _ b _ hab => hall a b hab, by simp [hneq]⟩
        exact hcf Finset.univ hK
      obtain ⟨u, v, huv, hnadj⟩ := hne_adj
      -- Build matching with single edge u v in Gᶜ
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
      have hcol := colorable_of_compl_matching G f
      exact hnot (hcol.mono (by omega))
  -- 2. Maximum matching size of H = Gᶜ is M* = 2 * (n - k) ≥ 2!
  let Mstar := 2 * (n - k)
  have hmax : ∀ f : Matching Gᶜ, (matched f).card ≤ Mstar := by
    intro f
    by_contra hgt
    have heven : Even (matched f).card := by
      have h := card_matched_inter_even f Finset.univ (fun _ _ => Finset.mem_univ _)
      simpa [matched] using h
    rcases heven with ⟨m, hm⟩
    have hle : n - (matched f).card / 2 ≤ k - 1 := by omega
    exact hnot ((colorable_of_compl_matching G f).mono hle)
  -- 3. For every edge a b of G, there is a matching of Gᶜ avoiding {a, b} of size M*!
  have hdbl_match : ∀ {a b : Fin n}, G.Adj a b →
      ∃ f : Matching Gᶜ, (matched f).card = Mstar ∧ f.fn a = a ∧ f.fn b = b := by
    intro a b hab
    obtain ⟨c⟩ := hdbl hab
    let S : Finset (Fin n) := {a, b}
    have hS_card : S.card = 2 := Finset.card_pair hab.ne
    -- Transport c from {x | x ∈ ({a, b} : Set (Fin n))ᶜ} to {x | x ∉ S}
    let c' : (G.induce {x : Fin n | x ∉ S}).Coloring (Fin (k - 2)) :=
      Coloring.mk (fun v => c ⟨v.1, by
        have hv := v.2; simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hv
        simp [hv.1, hv.2]⟩)
        (fun hxy => c.valid (show (G.induce ({a, b} : Set (Fin n))ᶜ).Adj _ _ from hxy))
    obtain ⟨f, hfS, hf_ge⟩ := compl_matching_of_colorable_sdiff G halpha S c'
    have hf_le := hmax f
    refine ⟨f, by omega, hfS a (by simp [S]), hfS b (by simp [S])⟩
  -- 4. Every vertex v is avoided by some maximum matching of Gᶜ!
  have hfc : ∀ v : Fin n, ∃ f : Matching Gᶜ, (matched f).card = Mstar ∧ f.fn v = v := by
    intro v
    obtain ⟨w, hvw⟩ := hno_iso v
    obtain ⟨f, hf_card, hfv, _⟩ := hdbl_match hvw
    exact ⟨f, hf_card, hfv⟩
  -- 5. Since M* = 2 * (n - k) ≥ 2, pick a matched edge x y of Gᶜ in some maximum matching f₀!
  obtain ⟨v₀, w₀, hv₀w₀⟩ : ∃ a b : Fin n, G.Adj a b := by
    obtain ⟨w, hw⟩ := hno_iso ⟨0, by omega⟩
    exact ⟨⟨0, by omega⟩, w, hw⟩
  obtain ⟨f₀, hf₀_card, _, _⟩ := hdbl_match hv₀w₀
  obtain ⟨x, hx_m⟩ := Finset.card_pos.mp (by omega : 0 < (matched f₀).card)
  have hfx_ne : f₀.fn x ≠ x := (Finset.mem_filter.mp hx_m).2
  -- Let C be the connected component of x in Gᶜ!
  let C : Finset (Fin n) := Finset.univ.filter (fun v => Gᶜ.Reachable x v)
  have hC_inv : ∀ (f : Matching Gᶜ), ∀ v ∈ C, f.fn v ∈ C := by
    intro f v hv
    have hrxv : Gᶜ.Reachable x v := (Finset.mem_filter.mp hv).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    by_cases hfv : f.fn v = v
    · rwa [hfv]
    · exact hrxv.trans (SimpleGraph.Adj.reachable (f.adj_of_ne v hfv))
  -- 6. By Gallai's Lemma, f₀ leaves AT MOST ONE vertex of C unmatched; and x's component has ≥ 3 vertices!
  -- Wait: if |C| = 2, then C = {x, f₀ x}, and deleting x leaves f₀ x unmatched, impossible since f₀ x must be matched in hfc x!
  have hC_card_ge_3 : 3 ≤ C.card := by
    obtain ⟨gx, hgx_card, hgx_x⟩ := hfc x
    -- In gx, x is unmatched, so by Gallai's Lemma EVERY other vertex of C is matched in gx!
    -- Since C is gx-invariant, (C \ {x}) is matched in gx ⇒ |C \ {x}| is EVEN!
    -- And x, f₀ x ∈ C are distinct, so |C| ≥ 2, and |C| is odd ⇒ |C| ≥ 3!
    have hxC : x ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Reachable.refl x⟩
    have hfxC : f₀.fn x ∈ C := hC_inv f₀ x hxC
    have hC_ge2 : 2 ≤ C.card := by
      have hsub : ({x, f₀.fn x} : Finset (Fin n)) ⊆ C := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      calc 2 = ({x, f₀.fn x} : Finset (Fin n)).card := (Finset.card_pair hfx_ne.symm).symm
        _ ≤ C.card := Finset.card_le_card hsub
    have heven := card_matched_inter_even gx C (hC_inv gx)
    -- Show C.filter (fun v => gx.fn v ≠ v) = C.erase x!
    have hfilt : C.filter (fun v => gx.fn v ≠ v) = C.erase x := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨hvC, hne⟩; exact ⟨fun h => hne (h ▸ hgx_x), hvC⟩
      · rintro ⟨hvx, hvC⟩
        refine ⟨hvC, fun hgv => ?_⟩
        exact gallai_no_two_unmatched_same_component Gᶜ Mstar hmax hfc gx hgx_card x v hvx.symm
          hgx_x hgv (Finset.mem_filter.mp hvC).2
    rw [hfilt, Finset.card_erase_of_mem hxC] at heven
    rcases heven with ⟨t, ht⟩
    omega
  -- 7. Since Gᶜ is triangle-free (by halpha!) and |C| ≥ 3, C contains a non-edge u v of Gᶜ (i.e. G.Adj u v)!
  have hex_edge : ∃ u ∈ C, ∃ v ∈ C, G.Adj u v := by
    by_contra hno_e; push Not at hno_e
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < C.card)
    obtain ⟨b, hb⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem ha]; omega : 0 < (C.erase a).card)
    have hab : b ≠ a := (Finset.mem_erase.mp hb).1
    have hbC : b ∈ C := (Finset.mem_erase.mp hb).2
    obtain ⟨d, hd⟩ := Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem hb, Finset.card_erase_of_mem ha]; omega :
      0 < ((C.erase a).erase b).card)
    have hdb : d ≠ b := (Finset.mem_erase.mp hd).1
    have hda : d ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hd).2).1
    have hdC : d ∈ C := (Finset.mem_erase.mp (Finset.mem_erase.mp hd).2).2
    rcases halpha a b d hab.symm hdb.symm hda.symm with h | h | h
    · exact hno_e a ha b hbC h
    · exact hno_e b hbC d hdC h
    · exact hno_e a ha d hdC h
  obtain ⟨u, huC, v, hvC, huv⟩ := hex_edge
  -- 8. By hdbl_match huv, there is a maximum matching f_uv of Gᶜ avoiding BOTH u and v!
  --    Since u, v ∈ C are distinct and reachable in Gᶜ, this directly contradicts Gallai's Lemma!!
  obtain ⟨f_uv, hfuv_card, hfu, hfv⟩ := hdbl_match huv
  have hreach_uv : Gᶜ.Reachable u v :=
    ((Finset.mem_filter.mp huC).2).symm.trans (Finset.mem_filter.mp hvC).2
  exact gallai_no_two_unmatched_same_component Gᶜ Mstar hmax hfc f_uv hfuv_card u v huv.ne hfu hfv hreach_uv

end Erdos628DCAlphaGe3AllK
