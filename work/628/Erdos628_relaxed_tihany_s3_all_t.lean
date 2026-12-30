import Mathlib

/-!
# Erdős Problem #628 — Stiebitz's relaxed Erdős–Lovász Tihany theorem for `s = 3`, ALL `t`

**Main theorem (`nice_pair_2_q`, ALL `q ≥ 1`, ALL `n`)**: if `χ(G) ≥ q + 3` and `G` has no
`K_{q+3}`, then `G` has disjoint nonempty vertex sets `K, L` with `δ(G[K]) ≥ 2` and `δ(G[L]) ≥ q`.

**Corollary (`relaxed_tihany_3_t`, ALL `t ≥ 2`)**: if `χ(G) = t + 2 > ω(G)`, then `G` has disjoint
`A, B` with `χ(G[A]) ≥ 3` and `col(G[B]) ≥ t`, or `col(G[A]) ≥ 3` and `χ(G[B]) ≥ t`. This is
Stiebitz's relaxed Tihany theorem (2017) for `s = 3`. File #105 covers `s = 2`.

The proof is self-contained (we could not consult Stiebitz's paper). Take a `(q + 3)`-critical `T`
and assume no such pair exists.
* No low vertex: Stiebitz's decomposition (File #106) with `(2, q)` gives the pair.
* Low vertex `w` (degree `q + 2`). A forest `A` and a `(q − 1)`-degenerate complement would
  `(q + 2)`-colour `T`. Hence the complement of a maximal forest is a minimal `q`-nice set, and
  (★) a forest `X ∌ w` that sees `≥ 3` neighbours of `w` remains a forest after adding `w`.
* (★) fails. If `N(w)` has an edge, the edge plus a third neighbour forms a non-triangle triple.
  If `N(w)` is independent, take a shortest path (breadth-first layers in `T − w`) between two
  neighbours `x₁, x₂` of `w`, plus a third neighbour `z`. Reachability comes from a colour swap on
  a component.

Pure math, standard Lean 4 axioms only.
-/

open SimpleGraph Finset
open scoped Classical

namespace Erdos628RelaxedTihany3

variable {n : ℕ}

/-- `G[S]` has a proper colouring with colours `< k`. -/
def ColN (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (k : ℕ) : Prop :=
  ∃ c : Fin n → ℕ, (∀ v ∈ S, c v < k) ∧ ∀ a ∈ S, ∀ b ∈ S, G.Adj a b → c a ≠ c b

/-- `L` is nonempty and `G[L]` has minimum degree `≥ q` (so `col(G[L]) ≥ q + 1`). -/
def Nice (G : SimpleGraph (Fin n)) (q : ℕ) (L : Finset (Fin n)) : Prop :=
  L.Nonempty ∧ ∀ b ∈ L, q ≤ (L.filter (G.Adj b)).card

lemma colN_of_induce (G : SimpleGraph (Fin n)) {T : Set (Fin n)} {S : Finset (Fin n)}
    (hST : ∀ x ∈ S, x ∈ T) {k : ℕ} (h : (G.induce T).Colorable k) : ColN G S k := by
  obtain ⟨C⟩ := h
  refine ⟨fun v => if hv : v ∈ T then (C ⟨v, hv⟩).val else 0, ?_, ?_⟩
  · intro v hv
    simp only [dif_pos (hST v hv)]
    exact (C _).isLt
  · intro a ha b hb hab
    simp only [dif_pos (hST a ha), dif_pos (hST b hb)]
    intro e
    exact C.valid (show (G.induce T).Adj ⟨a, hST a ha⟩ ⟨b, hST b hb⟩ from hab) (Fin.ext e)

lemma colorable_of_colN_univ (G : SimpleGraph (Fin n)) {k : ℕ} (h : ColN G Finset.univ k) :
    G.Colorable k := by
  obtain ⟨c, hb, hp⟩ := h
  exact ⟨Coloring.mk (fun v => ⟨c v, hb v (Finset.mem_univ v)⟩)
    (fun {a b} hab e => hp a (Finset.mem_univ a) b (Finset.mem_univ b) hab (congrArg Fin.val e))⟩

/-- A minimal non-`m`-colourable subset (vertex-critical). -/
lemma exists_critical {G : SimpleGraph (Fin n)} {S : Finset (Fin n)} {m : ℕ}
    (h : ¬ ColN G S m) : ∃ T ⊆ S, ¬ ColN G T m ∧ ∀ v ∈ T, ColN G (T.erase v) m := by
  have hex : ∃ c, ∃ T ⊆ S, T.card = c ∧ ¬ ColN G T m := ⟨S.card, S, subset_refl _, rfl, h⟩
  obtain ⟨T, hTS, hTc, hT⟩ := Nat.find_spec hex
  refine ⟨T, hTS, hT, fun v hv => ?_⟩
  by_contra hv'
  have hlt : (T.erase v).card < Nat.find hex := by
    rw [Finset.card_erase_of_mem hv, ← hTc]
    have := Finset.card_pos.mpr ⟨v, hv⟩
    omega
  exact Nat.find_min hex hlt ⟨T.erase v, (Finset.erase_subset v T).trans hTS, rfl, hv'⟩

/-- Greedy step: a colouring of `S − v` extends to `S` if `v` has `< k` neighbours in `S − v`. -/
lemma colN_extend {G : SimpleGraph (Fin n)} {S : Finset (Fin n)} {v : Fin n} {k : ℕ}
    (_hv : v ∈ S) (h : ColN G (S.erase v) k) (hd : ((S.erase v).filter (G.Adj v)).card < k) :
    ColN G S k := by
  obtain ⟨c, hcb, hcp⟩ := h
  set U := ((S.erase v).filter (G.Adj v)).image c with hU
  have hUc : U.card < (Finset.range k).card := by
    rw [Finset.card_range, hU]
    exact lt_of_le_of_lt Finset.card_image_le hd
  obtain ⟨col, hcol, hcolU⟩ := Finset.exists_mem_notMem_of_card_lt_card hUc
  have hfree : ∀ b ∈ S.erase v, G.Adj v b → c b ≠ col := by
    intro b hb hvb e
    exact hcolU (Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨hb, hvb⟩, e⟩)
  refine ⟨Function.update c v col, ?_, ?_⟩
  · intro w hw
    by_cases hwv : w = v
    · rw [hwv, Function.update_self]; exact Finset.mem_range.mp hcol
    · rw [Function.update_of_ne hwv]
      exact hcb w (Finset.mem_erase.mpr ⟨hwv, hw⟩)
  · intro a ha b hb hab
    by_cases hav : a = v <;> by_cases hbv : b = v
    · exact absurd (hav.trans hbv.symm) hab.ne
    · rw [hav, Function.update_self, Function.update_of_ne hbv]
      exact fun e => hfree b (Finset.mem_erase.mpr ⟨hbv, hb⟩) (hav ▸ hab) e.symm
    · rw [hbv, Function.update_self, Function.update_of_ne hav]
      exact hfree a (Finset.mem_erase.mpr ⟨hav, ha⟩) (hbv ▸ hab.symm)
    · rw [Function.update_of_ne hav, Function.update_of_ne hbv]
      exact hcp a (Finset.mem_erase.mpr ⟨hav, ha⟩) b (Finset.mem_erase.mpr ⟨hbv, hb⟩) hab

/-- **Degeneracy colouring**: if every nonempty `L ⊆ S` has a vertex with `< q` neighbours in
`L`, then `G[S]` is `q`-colourable. -/
lemma colN_of_degen (G : SimpleGraph (Fin n)) (q : ℕ) : ∀ S : Finset (Fin n),
    (∀ L ⊆ S, L.Nonempty → ∃ b ∈ L, (L.filter (G.Adj b)).card < q) → ColN G S q := by
  intro S
  induction S using Finset.strongInduction with
  | H S ih =>
    intro hS
    rcases S.eq_empty_or_nonempty with hSe | hne
    · exact ⟨fun _ => 0, fun v hv => absurd (hSe ▸ hv) (Finset.notMem_empty v),
        fun a ha => absurd (hSe ▸ ha) (Finset.notMem_empty a)⟩
    · obtain ⟨b, hb, hbd⟩ := hS S (subset_refl _) hne
      have hcol := ih (S.erase b) (Finset.erase_ssubset hb)
        (fun L hL hLne => hS L (hL.trans (Finset.erase_subset b S)) hLne)
      refine colN_extend hb hcol (lt_of_le_of_lt ?_ hbd)
      exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset b S))

/-- A non-`q`-colourable set contains a nonempty subgraph of minimum degree `≥ q`. -/
lemma nice_of_not_colN (G : SimpleGraph (Fin n)) (q : ℕ) (S : Finset (Fin n))
    (hS : ¬ ColN G S q) : ∃ L ⊆ S, Nice G q L := by
  by_contra h
  push Not at h
  refine hS (colN_of_degen G q S (fun L hL hLne => ?_))
  by_contra h'
  push Not at h'
  exact h L hL ⟨hLne, h'⟩

/-! ## The general reduction -/

/-- Colourings of a set and its complement combine. -/
lemma colN_union_compl {G : SimpleGraph (Fin n)} {L : Finset (Fin n)} {a b : ℕ}
    (hA : ColN G (Finset.univ \ L) a) (hB : ColN G L b) : ColN G Finset.univ (a + b) := by
  obtain ⟨c1, hc1, hp1⟩ := hA
  obtain ⟨c2, hc2, hp2⟩ := hB
  refine ⟨fun v => if v ∈ L then a + c2 v else c1 v, ?_, ?_⟩
  · intro v _
    by_cases h : v ∈ L
    · simp only [h, if_true]; have := hc2 v h; omega
    · simp only [h, if_false]
      have := hc1 v (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, h⟩); omega
  · intro x _ y _ hxy
    by_cases hx : x ∈ L <;> by_cases hy : y ∈ L
    · simp only [hx, hy, if_true]
      have := hp2 x hx y hy hxy; omega
    · simp only [hx, hy, if_true, if_false]
      have := hc1 y (Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hy⟩); omega
    · simp only [hx, hy, if_true, if_false]
      have := hc1 x (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩); omega
    · simp only [hx, hy, if_false]
      exact hp1 x (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩) y
        (Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hy⟩) hxy

/-- **Stiebitz's mixed form from a pair of disjoint dense subgraphs (ALL `(s, t)`)**: if
`χ(G) ≥ s + t − 1` and `K, L` are disjoint with `δ(G[K]) ≥ s − 1`, `δ(G[L]) ≥ t − 1`, then there
are disjoint `A, B` with either `χ(G[A]) ≥ s` and `col(G[B]) ≥ t` (`B ⊇ L`), or `col(G[A]) ≥ s`
(`A ⊇ K`) and `χ(G[B]) ≥ t`. -/
theorem stiebitz_form_of_nice_pair {s t : ℕ} (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (s + t - 2)) (hs : 1 ≤ s) (ht : 1 ≤ t) (K L : Finset (Fin n))
    (hKL : Disjoint K L) (hK : Nice G (s - 1) K) (hL : Nice G (t - 1) L) :
    ∃ A B : Finset (Fin n), Disjoint A B ∧
      ((¬ (G.induce (A : Set (Fin n))).Colorable (s - 1) ∧ ∃ L' ⊆ B, Nice G (t - 1) L') ∨
       ((∃ K' ⊆ A, Nice G (s - 1) K') ∧ ¬ (G.induce (B : Set (Fin n))).Colorable (t - 1))) := by
  refine ⟨Finset.univ \ L, L, Finset.sdiff_disjoint, ?_⟩
  by_cases hA : (G.induce ((Finset.univ \ L : Finset (Fin n)) : Set (Fin n))).Colorable (s - 1)
  · right
    refine ⟨⟨K, fun x hx => Finset.mem_sdiff.mpr ⟨Finset.mem_univ x,
      Finset.disjoint_left.mp hKL hx⟩, hK⟩, fun hB => hnot ?_⟩
    have h1 : ColN G (Finset.univ \ L) (s - 1) := colN_of_induce G (fun x hx => hx) hA
    have h2 : ColN G L (t - 1) := colN_of_induce G (fun x hx => hx) hB
    have := colN_union_compl h1 h2
    exact colorable_of_colN_univ G (by rwa [show s - 1 + (t - 1) = s + t - 2 by omega] at this)
  · left
    exact ⟨hA, L, subset_refl _, hL⟩


/-! ## Stiebitz decomposition (from File #106) -/

/-- Degree of `v` into `S`. -/
noncomputable def dg (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (v : Fin n) : ℕ :=
  (S.filter (G.Adj v)).card

/-- Every vertex of `S` has `≥ f` neighbours in `S`. -/
def MinDeg (G : SimpleGraph (Fin n)) (f : ℕ) (S : Finset (Fin n)) : Prop :=
  ∀ v ∈ S, f ≤ dg G S v

/-- `G[S]` is `f`-degenerate: every nonempty `Y ⊆ S` has a vertex with `≤ f` neighbours in `Y`. -/
def Meager (G : SimpleGraph (Fin n)) (f : ℕ) (S : Finset (Fin n)) : Prop :=
  ∀ Y ⊆ S, Y.Nonempty → ∃ v ∈ Y, dg G Y v ≤ f

/-- Twice the number of edges of `G[S]`. -/
noncomputable def SD (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : ℕ := ∑ v ∈ S, dg G S v

variable {G : SimpleGraph (Fin n)}

lemma dg_mono {Y Z : Finset (Fin n)} (h : Y ⊆ Z) (v : Fin n) : dg G Y v ≤ dg G Z v :=
  Finset.card_le_card (Finset.filter_subset_filter _ h)

lemma dg_le_card (S : Finset (Fin n)) (v : Fin n) : dg G S v ≤ S.card :=
  Finset.card_le_card (Finset.filter_subset _ _)

lemma dg_insert_self (S : Finset (Fin n)) (y : Fin n) : dg G (insert y S) y = dg G S y := by
  unfold dg
  rw [Finset.filter_insert, if_neg (G.irrefl)]

lemma dg_insert_other {S : Finset (Fin n)} {y : Fin n} (hy : y ∉ S) (v : Fin n) :
    dg G (insert y S) v = dg G S v + if G.Adj v y then 1 else 0 := by
  unfold dg
  rw [Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (fun hm => hy (Finset.mem_filter.mp hm).1)]
  · rfl

lemma dg_insert_le (S : Finset (Fin n)) (y v : Fin n) : dg G (insert y S) v ≤ dg G S v + 1 := by
  by_cases hy : y ∈ S
  · rw [Finset.insert_eq_of_mem hy]; omega
  · rw [dg_insert_other hy]; split_ifs <;> omega

lemma dg_erase_self (S : Finset (Fin n)) (y : Fin n) : dg G (S.erase y) y = dg G S y := by
  unfold dg
  rw [Finset.filter_erase, Finset.erase_eq_of_notMem (fun h => G.irrefl (Finset.mem_filter.mp h).2)]

lemma SD_insert {S : Finset (Fin n)} {y : Fin n} (hy : y ∉ S) :
    SD G (insert y S) = SD G S + 2 * dg G S y := by
  unfold SD
  rw [Finset.sum_insert hy, dg_insert_self, Finset.sum_congr rfl (fun v _ => dg_insert_other hy v),
    Finset.sum_add_distrib, Finset.sum_boole]
  have : (S.filter (fun v => G.Adj v y)).card = dg G S y := by
    unfold dg
    congr 1
    ext v
    simp [G.adj_comm]
  simp only [Nat.cast_id] at *
  rw [this]
  ring

/-- Degrees split over a partition `A ⊆ U`, `U \ A`. -/
lemma dg_split {U A : Finset (Fin n)} (hA : A ⊆ U) (v : Fin n) :
    dg G A v + dg G (U \ A) v = dg G U v := by
  unfold dg
  rw [← Finset.card_filter_add_card_filter_not (s := U.filter (G.Adj v)) (fun x => x ∈ A)]
  congr 1
  · congr 1
    ext x
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hxA, hxv⟩; exact ⟨⟨hA hxA, hxv⟩, hxA⟩
    · rintro ⟨⟨_, hxv⟩, hxA⟩; exact ⟨hxA, hxv⟩
  · congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_sdiff]
    tauto

lemma meager_mono {f : ℕ} {S T : Finset (Fin n)} (h : Meager G f S) (hTS : T ⊆ S) :
    Meager G f T := fun Y hY hYne => h Y (hY.trans hTS) hYne

/-! ## Extending a feasible pair to a feasible partition -/

/-- **Extension**: with degrees `≥ s + t − 1` in `G[U]`, disjoint `A, B ⊆ U` with `δ(A) ≥ s`,
`δ(B) ≥ t` extend to a partition of `U`. -/
lemma extend {s t : ℕ} {U A B : Finset (Fin n)} (hd : ∀ v ∈ U, s + t ≤ dg G U v + 1)
    (hAU : A ⊆ U) (hBU : B ⊆ U) (hAB : Disjoint A B) (hA : MinDeg G s A) (hB : MinDeg G t B)
    (hAne : A.Nonempty) (hBne : B.Nonempty) :
    ∃ X ⊆ U, X.Nonempty ∧ (U \ X).Nonempty ∧ MinDeg G s X ∧ MinDeg G t (U \ X) := by
  set F := U.powerset.filter (fun X => A ⊆ X ∧ Disjoint X B ∧ MinDeg G s X) with hF
  have hAF : A ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hAU, subset_refl _, hAB, hA⟩
  obtain ⟨X, hXF, hXmax⟩ := Finset.exists_max_image F Finset.card ⟨A, hAF⟩
  obtain ⟨hXU', hAX, hXB, hXn⟩ := Finset.mem_filter.mp hXF
  have hXU := Finset.mem_powerset.mp hXU'
  have hBX : B ⊆ U \ X := fun b hb =>
    Finset.mem_sdiff.mpr ⟨hBU hb, fun h => Finset.disjoint_left.mp hXB h hb⟩
  refine ⟨X, hXU, hAne.mono hAX, hBne.mono hBX, hXn, ?_⟩
  intro v hv
  by_contra hlt
  push Not at hlt
  obtain ⟨hvU, hvX⟩ := Finset.mem_sdiff.mp hv
  have hvB : v ∉ B := fun hvB => by
    have := hB v hvB
    have := dg_mono (G := G) hBX v
    omega
  have hsplit := dg_split (G := G) hXU v
  have hdv := hd v hvU
  have hXv : s ≤ dg G X v := by omega
  have hmem : insert v X ∈ F := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hvU hXU),
      hAX.trans (Finset.subset_insert v X), ?_, ?_⟩
    · rw [Finset.disjoint_insert_left]; exact ⟨hvB, hXB⟩
    · intro a ha
      rcases Finset.mem_insert.mp ha with rfl | ha'
      · exact hXv.trans (dg_mono (Finset.subset_insert _ _) _)
      · exact (hXn a ha').trans (dg_mono (Finset.subset_insert _ _) _)
  have := hXmax _ hmem
  rw [Finset.card_insert_of_notMem hvX] at this
  omega

/-! ## No degenerate partition -/

/-- If `U` cannot be split into an `s`-degenerate and a `t`-degenerate part, a feasible
partition exists (degrees `≥ s + t`, `s, t ≥ 1`). -/
lemma pair_of_no_meager {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) {U : Finset (Fin n)} (hUne : U.Nonempty)
    (hd : ∀ v ∈ U, s + t ≤ dg G U v)
    (hno : ¬ ∃ A ⊆ U, A.Nonempty ∧ (U \ A).Nonempty ∧ Meager G s A ∧ Meager G t (U \ A)) :
    ∃ X ⊆ U, X.Nonempty ∧ (U \ X).Nonempty ∧ MinDeg G s X ∧ MinDeg G t (U \ X) := by
  set F := U.powerset.filter (fun A => A.Nonempty ∧ MinDeg G s A) with hF
  have hUF : U ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (subset_refl _), hUne,
    fun v hv => le_trans (by omega) (hd v hv)⟩
  obtain ⟨A, hAF, hAmin⟩ := Finset.exists_min_image F Finset.card ⟨U, hUF⟩
  obtain ⟨hAU', hAne, hAn⟩ := Finset.mem_filter.mp hAF
  have hAU := Finset.mem_powerset.mp hAU'
  -- `A` is a proper subset of `U`
  obtain ⟨u0, hu0⟩ := hUne
  have hUe : U.erase u0 ∈ F := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.erase_subset _ _), ?_, ?_⟩
    · obtain ⟨w, hw⟩ : (U.filter (G.Adj u0)).Nonempty :=
        Finset.card_pos.mp (by have := hd u0 hu0; unfold dg at this; omega)
      exact ⟨w, Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hw).2.ne.symm,
        (Finset.mem_filter.mp hw).1⟩⟩
    · intro v hv
      have h1 := hd v (Finset.mem_of_mem_erase hv)
      have h2 : dg G U v ≤ dg G (U.erase u0) v + 1 := by
        have := dg_insert_le (G := G) (U.erase u0) u0 v
        rwa [Finset.insert_erase hu0] at this
      omega
  have hAc : A.card < U.card := by
    have := hAmin _ hUe
    rw [Finset.card_erase_of_mem hu0] at this
    have := Finset.card_pos.mpr ⟨u0, hu0⟩
    omega
  have hUA : (U \ A).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff_of_subset hAU]; omega
  -- `A` is `s`-degenerate
  have hAm : Meager G s A := by
    intro Y hYA hYne
    by_cases hYeq : Y = A
    · subst hYeq
      obtain ⟨a, ha⟩ := hAne
      have hYne' : (Y.erase a).Nonempty := by
        obtain ⟨b, hb⟩ : (Y.filter (G.Adj a)).Nonempty :=
          Finset.card_pos.mp (by have := hAn a ha; unfold dg at this; omega)
        exact ⟨b, Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hb).2.ne.symm,
          (Finset.mem_filter.mp hb).1⟩⟩
      have hnot : ¬ MinDeg G s (Y.erase a) := fun hn => by
        have := hAmin _ (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
          ((Finset.erase_subset _ _).trans hAU), hYne', hn⟩)
        rw [Finset.card_erase_of_mem ha] at this
        have := Finset.card_pos.mpr ⟨a, ha⟩
        omega
      unfold MinDeg at hnot
      push Not at hnot
      obtain ⟨u, hu, hud⟩ := hnot
      refine ⟨u, Finset.mem_of_mem_erase hu, ?_⟩
      have := dg_insert_le (G := G) (Y.erase a) a u
      rw [Finset.insert_erase ha] at this
      omega
    · have hlt : Y.card < A.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hYA, hYeq⟩)
      have hnot : ¬ MinDeg G s Y := fun hn => by
        have := hAmin _ (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hYA.trans hAU), hYne, hn⟩)
        omega
      unfold MinDeg at hnot
      push Not at hnot
      obtain ⟨u, hu, hud⟩ := hnot
      exact ⟨u, hu, by omega⟩
  -- so `U \ A` is not `t`-degenerate
  have hnm : ¬ Meager G t (U \ A) := fun h => hno ⟨A, hAU, hAne, hUA, hAm, h⟩
  unfold Meager at hnm
  push Not at hnm
  obtain ⟨Y, hYsub, hYne, hYd⟩ := hnm
  exact extend (fun v hv => by have := hd v hv; omega) hAU (hYsub.trans Finset.sdiff_subset)
    (Finset.disjoint_of_subset_right hYsub Finset.disjoint_sdiff) hAn
    (fun v hv => (hYd v hv).le) hAne hYne

/-! ## The weight argument -/

/-- Degenerate partitions of `U`. -/
def P (G : SimpleGraph (Fin n)) (s t : ℕ) (U A : Finset (Fin n)) : Prop :=
  A ⊆ U ∧ A.Nonempty ∧ (U \ A).Nonempty ∧ Meager G s A ∧ Meager G t (U \ A)

/-- The weight `2 (e(A) + e(B) + t|A| + s|B|)`. -/
noncomputable def Phi (G : SimpleGraph (Fin n)) (s t : ℕ) (U A : Finset (Fin n)) : ℕ :=
  SD G A + SD G (U \ A) + 2 * t * A.card + 2 * s * (U \ A).card

/-- **Key step**: in a weight-maximal degenerate partition, `A` contains a nonempty `s`-nice set. -/
lemma key {s t : ℕ} (ht : 1 ≤ t) {U : Finset (Fin n)} (hd : ∀ v ∈ U, s + t + 1 ≤ dg G U v) {A : Finset (Fin n)}
    (hP : P G s t U A) (hmax : ∀ A', P G s t U A' → Phi G s t U A' ≤ Phi G s t U A) :
    ∃ K ⊆ A, K.Nonempty ∧ MinDeg G s K := by
  obtain ⟨hAU, hAne, hBne, hAm, hBm⟩ := hP
  by_contra hno
  push Not at hno
  -- `A` has no `s`-nice subset
  have hpoor : ∀ Y ⊆ A, Y.Nonempty → ∃ v ∈ Y, dg G Y v < s := by
    intro Y hY hYne
    by_contra h
    push Not at h
    exact hno Y hY hYne h
  set B := U \ A with hB
  -- `|B| ≥ 2`
  obtain ⟨x, hxA, hxd⟩ := hAm A (subset_refl _) hAne
  have hB2 : 2 ≤ B.card := by
    have h1 := dg_split (G := G) hAU x
    rw [← hB] at h1
    have h2 := hd x (hAU hxA)
    have h3 := dg_le_card (G := G) B x
    omega
  obtain ⟨y, hyB, hyd⟩ := hBm B (subset_refl _) hBne
  obtain ⟨hyU, hyA⟩ := Finset.mem_sdiff.mp hyB
  have hyA' : s + 1 ≤ dg G A y := by
    have h1 := dg_split (G := G) hAU y
    rw [← hB] at h1
    have h2 := hd y hyU
    omega
  -- the moved partition
  have hcompl : U \ insert y A = B.erase y := by rw [Finset.sdiff_insert]
  have hP' : P G s t U (insert y A) := by
    refine ⟨Finset.insert_subset hyU hAU, Finset.insert_nonempty _ _, ?_, ?_, ?_⟩
    · rw [hcompl, ← Finset.card_pos, Finset.card_erase_of_mem hyB]; omega
    · intro Y hY hYne
      by_cases hyY : y ∈ Y
      · by_cases hYy : Y = {y}
        · refine ⟨y, hyY, ?_⟩
          rw [hYy]; unfold dg
          rw [Finset.filter_singleton, if_neg (G.irrefl)]; simp
        · have hsub : Y.erase y ⊆ A := by
            intro z hz
            obtain ⟨hzy, hzY⟩ := Finset.mem_erase.mp hz
            rcases Finset.mem_insert.mp (hY hzY) with h | h
            · exact absurd h hzy
            · exact h
          have hne : (Y.erase y).Nonempty := by
            obtain ⟨z, hz⟩ := hYne
            by_contra hem
            rw [Finset.not_nonempty_iff_eq_empty] at hem
            apply hYy
            ext w
            simp only [Finset.mem_singleton]
            constructor
            · intro hw
              by_contra hwy
              have : w ∈ Y.erase y := Finset.mem_erase.mpr ⟨hwy, hw⟩
              rw [hem] at this
              exact Finset.notMem_empty w this
            · rintro rfl; exact hyY
          obtain ⟨v, hv, hvd⟩ := hpoor _ hsub hne
          refine ⟨v, Finset.mem_of_mem_erase hv, ?_⟩
          have := dg_insert_le (G := G) (Y.erase y) y v
          rw [Finset.insert_erase hyY] at this
          omega
      · have hsub : Y ⊆ A := by
          intro z hz
          rcases Finset.mem_insert.mp (hY hz) with h | h
          · exact absurd (h ▸ hz) hyY
          · exact h
        obtain ⟨v, hv, hvd⟩ := hpoor Y hsub hYne
        exact ⟨v, hv, hvd.le⟩
    · rw [hcompl]; exact meager_mono hBm (Finset.erase_subset _ _)
  have hle := hmax _ hP'
  unfold Phi at hle
  rw [hcompl, SD_insert hyA, Finset.card_insert_of_notMem hyA] at hle
  have hBsplit : SD G B = SD G (B.erase y) + 2 * dg G B y := by
    have := SD_insert (G := G) (S := B.erase y) (y := y) (Finset.notMem_erase y B)
    rw [Finset.insert_erase hyB, dg_erase_self] at this
    exact this
  rw [← hB, hBsplit] at hle
  have hc : (B.erase y).card + 1 = B.card := Finset.card_erase_add_one hyB
  rw [← hc] at hle
  rw [show 2 * t * (A.card + 1) = 2 * t * A.card + 2 * t by ring,
    show 2 * s * ((B.erase y).card + 1) = 2 * s * (B.erase y).card + 2 * s by ring] at hle
  generalize 2 * t * A.card = X at hle
  generalize 2 * s * (B.erase y).card = Y at hle
  omega

/-- **Stiebitz's decomposition theorem (1996), ALL `s, t`**: if `δ(G[U]) ≥ s + t + 1` (and `U`
nonempty), then `U` splits into nonempty parts with `δ(G[A]) ≥ s` and `δ(G[U \ A]) ≥ t`. -/
theorem stiebitz_decomposition {s t : ℕ} {U : Finset (Fin n)} (hUne : U.Nonempty)
    (hd : ∀ v ∈ U, s + t + 1 ≤ dg G U v) :
    ∃ A ⊆ U, A.Nonempty ∧ (U \ A).Nonempty ∧ MinDeg G s A ∧ MinDeg G t (U \ A) := by
  obtain ⟨u0, hu0⟩ := hUne
  -- removing one vertex keeps degrees `≥ s + t`
  have herase : ∀ v ∈ U.erase u0, s + t ≤ dg G (U.erase u0) v := by
    intro v hv
    have h1 := hd v (Finset.mem_of_mem_erase hv)
    have h2 : dg G U v ≤ dg G (U.erase u0) v + 1 := by
      have := dg_insert_le (G := G) (U.erase u0) u0 v
      rwa [Finset.insert_erase hu0] at this
    omega
  have hUe : (U.erase u0).Nonempty := by
    obtain ⟨w, hw⟩ : (U.filter (G.Adj u0)).Nonempty :=
      Finset.card_pos.mp (by have := hd u0 hu0; unfold dg at this; omega)
    exact ⟨w, Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hw).2.ne.symm,
      (Finset.mem_filter.mp hw).1⟩⟩
  have hsd : U \ {u0} = U.erase u0 := by ext; simp [and_comm]
  rcases Nat.eq_zero_or_pos s with hs0 | hs
  · refine ⟨{u0}, Finset.singleton_subset_iff.mpr hu0, Finset.singleton_nonempty _, ?_, ?_, ?_⟩
    · rw [hsd]; exact hUe
    · intro v _; omega
    · rw [hsd]; intro v hv; have := herase v hv; omega
  rcases Nat.eq_zero_or_pos t with ht0 | ht
  · refine ⟨U.erase u0, Finset.erase_subset _ _, hUe, ?_, ?_, ?_⟩
    · exact ⟨u0, Finset.mem_sdiff.mpr ⟨hu0, Finset.notMem_erase u0 U⟩⟩
    · intro v hv; have := herase v hv; omega
    · intro v _; omega
  by_cases hm : ∃ A ⊆ U, A.Nonempty ∧ (U \ A).Nonempty ∧ Meager G s A ∧ Meager G t (U \ A)
  · set F := U.powerset.filter (fun A => P G s t U A) with hF
    obtain ⟨A0, hA0U, hA0ne, hB0ne, hA0m, hB0m⟩ := hm
    have hA0F : A0 ∈ F :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hA0U, hA0U, hA0ne, hB0ne, hA0m, hB0m⟩
    obtain ⟨A, hAF, hAmax⟩ := Finset.exists_max_image F (Phi G s t U) ⟨A0, hA0F⟩
    have hPA : P G s t U A := (Finset.mem_filter.mp hAF).2
    have hmax : ∀ A', P G s t U A' → Phi G s t U A' ≤ Phi G s t U A := fun A' hA' =>
      hAmax A' (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hA'.1, hA'⟩)
    obtain ⟨K, hKA, hKne, hKn⟩ := key ht hd hPA hmax
    -- the swapped partition
    have hAU := hPA.1
    have hss : U \ (U \ A) = A := Finset.sdiff_sdiff_eq_self hAU
    have hPB : P G t s U (U \ A) := by
      obtain ⟨-, h1, h2, h3, h4⟩ := hPA
      exact ⟨Finset.sdiff_subset, h2, by rw [hss]; exact h1, h4, by rw [hss]; exact h3⟩
    have hmaxB : ∀ B', P G t s U B' → Phi G t s U B' ≤ Phi G t s U (U \ A) := by
      intro B' hB'
      have hss' : U \ (U \ B') = B' := Finset.sdiff_sdiff_eq_self hB'.1
      have hPB' : P G s t U (U \ B') := by
        obtain ⟨-, h1, h2, h3, h4⟩ := hB'
        exact ⟨Finset.sdiff_subset, h2, by rw [hss']; exact h1, h4, by rw [hss']; exact h3⟩
      have := hmax _ hPB'
      unfold Phi at this ⊢
      rw [hss'] at this
      rw [hss]
      generalize 2 * t * (U \ B').card = X1 at this ⊢
      generalize 2 * s * B'.card = X2 at this ⊢
      generalize 2 * t * A.card = X3 at this ⊢
      generalize 2 * s * (U \ A).card = X4 at this ⊢
      omega
    obtain ⟨L, hLB, hLne, hLn⟩ := key (s := t) (t := s) hs (fun v hv => by have := hd v hv; omega)
      hPB hmaxB
    exact extend (fun v hv => by have := hd v hv; omega) (hKA.trans hAU)
      (hLB.trans Finset.sdiff_subset)
      (Finset.disjoint_of_subset_left hKA (Finset.disjoint_of_subset_right hLB Finset.disjoint_sdiff))
      hKn hLn hKne hLne
  · exact pair_of_no_meager hs ht ⟨u0, hu0⟩ (fun v hv => by have := hd v hv; omega) hm

/-! ## New tools: meagre sets, colour swaps, breadth-first layers -/

lemma colN_extend_img {G : SimpleGraph (Fin n)} {S : Finset (Fin n)} {v : Fin n} {k : ℕ}
    (c : Fin n → ℕ) (hcb : ∀ u ∈ S.erase v, c u < k)
    (hcp : ∀ a ∈ S.erase v, ∀ b ∈ S.erase v, G.Adj a b → c a ≠ c b)
    (hd : (((S.erase v).filter (G.Adj v)).image c).card < k) : ColN G S k := by
  set U := ((S.erase v).filter (G.Adj v)).image c with hU
  have hUc : U.card < (Finset.range k).card := by rw [Finset.card_range]; exact hd
  obtain ⟨col, hcol, hcolU⟩ := Finset.exists_mem_notMem_of_card_lt_card hUc
  have hfree : ∀ b ∈ S.erase v, G.Adj v b → c b ≠ col := by
    intro b hb hvb e
    exact hcolU (Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨hb, hvb⟩, e⟩)
  refine ⟨Function.update c v col, ?_, ?_⟩
  · intro w hw
    by_cases hwv : w = v
    · rw [hwv, Function.update_self]; exact Finset.mem_range.mp hcol
    · rw [Function.update_of_ne hwv]
      exact hcb w (Finset.mem_erase.mpr ⟨hwv, hw⟩)
  · intro a ha b hb hab
    by_cases hav : a = v <;> by_cases hbv : b = v
    · exact absurd (hav.trans hbv.symm) hab.ne
    · rw [hav, Function.update_self, Function.update_of_ne hbv]
      exact fun e => hfree b (Finset.mem_erase.mpr ⟨hbv, hb⟩) (hav ▸ hab) e.symm
    · rw [hbv, Function.update_self, Function.update_of_ne hav]
      exact hfree a (Finset.mem_erase.mpr ⟨hav, ha⟩) (hbv ▸ hab.symm)
    · rw [Function.update_of_ne hav, Function.update_of_ne hbv]
      exact hcp a (Finset.mem_erase.mpr ⟨hav, ha⟩) b (Finset.mem_erase.mpr ⟨hbv, hb⟩) hab

lemma colN_union {G : SimpleGraph (Fin n)} {A B : Finset (Fin n)} {a b : ℕ}
    (hA : ColN G A a) (hB : ColN G B b) : ColN G (A ∪ B) (a + b) := by
  obtain ⟨c1, hc1, hp1⟩ := hA
  obtain ⟨c2, hc2, hp2⟩ := hB
  refine ⟨fun v => if v ∈ B then a + c2 v else c1 v, ?_, ?_⟩
  · intro v hv
    by_cases h : v ∈ B
    · simp only [h, if_true]; have := hc2 v h; omega
    · simp only [h, if_false]
      have := hc1 v ((Finset.mem_union.mp hv).resolve_right h); omega
  · intro x hx y hy hxy
    by_cases hxB : x ∈ B <;> by_cases hyB : y ∈ B
    · simp only [hxB, hyB, if_true]; have := hp2 x hxB y hyB hxy; omega
    · simp only [hxB, hyB, if_true, if_false]
      have := hc1 y ((Finset.mem_union.mp hy).resolve_right hyB); omega
    · simp only [hxB, hyB, if_true, if_false]
      have := hc1 x ((Finset.mem_union.mp hx).resolve_right hxB); omega
    · simp only [hxB, hyB, if_false]
      exact hp1 x ((Finset.mem_union.mp hx).resolve_right hxB) y
        ((Finset.mem_union.mp hy).resolve_right hyB) hxy

lemma colN_of_meager {S : Finset (Fin n)} {k : ℕ} (h : Meager G (k - 1) S) (hk : 1 ≤ k) :
    ColN G S k :=
  colN_of_degen G k S (fun L hL hLne => by
    obtain ⟨b, hb, hbd⟩ := h L hL hLne
    exact ⟨b, hb, by unfold dg at hbd; omega⟩)

lemma nice_of_not_meager {S : Finset (Fin n)} {f : ℕ} (h : ¬ Meager G f S) :
    ∃ Y ⊆ S, Nice G (f + 1) Y := by
  unfold Meager at h
  push Not at h
  obtain ⟨Y, hY, hYne, hYd⟩ := h
  exact ⟨Y, hY, hYne, fun b hb => by have := hYd b hb; unfold dg at this; omega⟩

lemma not_meager_of {f : ℕ} {S K : Finset (Fin n)} (hKS : K ⊆ S) (hKne : K.Nonempty)
    (h : ∀ v ∈ K, f + 1 ≤ dg G K v) : ¬ Meager G f S := fun hm => by
  obtain ⟨v, hv, hvd⟩ := hm K hKS hKne
  have := h v hv
  omega

lemma dg_le_erase (Y : Finset (Fin n)) (v : Fin n) : dg G Y v ≤ (Y.erase v).card := by
  unfold dg
  refine Finset.card_le_card (fun x hx => ?_)
  obtain ⟨hxY, hvx⟩ := Finset.mem_filter.mp hx
  exact Finset.mem_erase.mpr ⟨hvx.ne.symm, hxY⟩

lemma two_le_dg {K : Finset (Fin n)} {v a b : Fin n} (ha : a ∈ K) (hb : b ∈ K) (hab : a ≠ b)
    (hva : G.Adj v a) (hvb : G.Adj v b) : 2 ≤ dg G K v := by
  unfold dg
  have hsub : ({a, b} : Finset (Fin n)) ⊆ K.filter (G.Adj v) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Finset.mem_filter.mpr ⟨ha, hva⟩
    · exact Finset.mem_filter.mpr ⟨hb, hvb⟩
  have := Finset.card_le_card hsub
  rwa [Finset.card_pair hab] at this

lemma three_le_dg {K : Finset (Fin n)} {v a b c : Fin n} (ha : a ∈ K) (hb : b ∈ K) (hc : c ∈ K)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hva : G.Adj v a) (hvb : G.Adj v b) (hvc : G.Adj v c) : 3 ≤ dg G K v := by
  unfold dg
  have hsub : ({a, b, c} : Finset (Fin n)) ⊆ K.filter (G.Adj v) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact Finset.mem_filter.mpr ⟨ha, hva⟩
    · exact Finset.mem_filter.mpr ⟨hb, hvb⟩
    · exact Finset.mem_filter.mpr ⟨hc, hvc⟩
  have := Finset.card_le_card hsub
  have hanot : a ∉ ({b, c} : Finset (Fin n)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hab, hac⟩
  rwa [Finset.card_insert_of_notMem hanot, Finset.card_pair hbc] at this

/-- In a graph with an edge and a non-edge on `N`, some triple of `N` spans one or two edges. -/
lemma triple {N : Finset (Fin n)} {a b c d : Fin n} (ha : a ∈ N) (hb : b ∈ N) (hc : c ∈ N)
    (hd : d ∈ N) (hab : G.Adj a b) (hcd : c ≠ d) (hncd : ¬ G.Adj c d) :
    ∃ x ∈ N, ∃ y ∈ N, ∃ z ∈ N, x ≠ z ∧ y ≠ z ∧ G.Adj x y ∧ ¬ (G.Adj x z ∧ G.Adj y z) := by
  by_cases h1 : c ≠ a ∧ c ≠ b ∧ ¬ (G.Adj a c ∧ G.Adj b c)
  · exact ⟨a, ha, b, hb, c, hc, h1.1.symm, h1.2.1.symm, hab, h1.2.2⟩
  by_cases h2 : d ≠ a ∧ d ≠ b ∧ ¬ (G.Adj a d ∧ G.Adj b d)
  · exact ⟨a, ha, b, hb, d, hd, h2.1.symm, h2.2.1.symm, hab, h2.2.2⟩
  have hca : c ≠ a := by
    intro e
    subst e
    exact h2 ⟨hcd.symm, fun h => hncd (h ▸ hab), fun h => hncd h.1⟩
  have hcb : c ≠ b := by
    intro e
    subst e
    exact h2 ⟨fun h => hncd (h ▸ hab.symm), hcd.symm, fun h => hncd h.2⟩
  have hda : d ≠ a := by
    intro e
    subst e
    exact h1 ⟨hcd, fun h => hncd (h ▸ hab.symm), fun h => hncd h.1.symm⟩
  have hdb : d ≠ b := by
    intro e
    subst e
    exact h1 ⟨fun h => hncd (h ▸ hab), hcd, fun h => hncd h.2.symm⟩
  have hac : G.Adj a c := by
    by_contra h
    exact h1 ⟨hca, hcb, fun h' => h h'.1⟩
  exact ⟨a, ha, c, hc, d, hd, hda.symm, hcd, hac, fun h => hncd h.2⟩

/-- Breadth-first layers: vertices of `U` within distance `k` of `x` inside `G[U]`. -/
noncomputable def reach (G : SimpleGraph (Fin n)) (U : Finset (Fin n)) (x : Fin n) :
    ℕ → Finset (Fin n)
  | 0 => {x}
  | k + 1 => reach G U x k ∪ U.filter (fun v => ∃ y ∈ reach G U x k, G.Adj y v)

lemma reach_succ (U : Finset (Fin n)) (x : Fin n) (k : ℕ) :
    reach G U x (k + 1) = reach G U x k ∪ U.filter (fun v => ∃ y ∈ reach G U x k, G.Adj y v) :=
  rfl

lemma reach_zero (U : Finset (Fin n)) (x : Fin n) : reach G U x 0 = {x} := rfl

lemma reach_mono {U : Finset (Fin n)} {x : Fin n} {i j : ℕ} (h : i ≤ j) :
    reach G U x i ⊆ reach G U x j := by
  induction j, h using Nat.le_induction with
  | base => exact subset_refl _
  | succ m _ ih => exact ih.trans (by rw [reach_succ]; exact Finset.subset_union_left)

lemma reach_sub {U : Finset (Fin n)} {x : Fin n} (hx : x ∈ U) : ∀ k, reach G U x k ⊆ U
  | 0 => by rw [reach_zero]; exact Finset.singleton_subset_iff.mpr hx
  | k + 1 => by
    rw [reach_succ]
    exact Finset.union_subset (reach_sub hx k) (Finset.filter_subset _ _)

lemma reach_adj {U : Finset (Fin n)} {x : Fin n} {k : ℕ} {y v : Fin n}
    (hy : y ∈ reach G U x k) (hv : v ∈ U) (hyv : G.Adj y v) : v ∈ reach G U x (k + 1) := by
  rw [reach_succ]
  exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hv, y, hy, hyv⟩)

/-- `v` lies in layer `k` (distance exactly `k` from `x` in `G[U]`). -/
def Lay (G : SimpleGraph (Fin n)) (U : Finset (Fin n)) (x v : Fin n) (k : ℕ) : Prop :=
  v ∈ reach G U x k ∧ ∀ j < k, v ∉ reach G U x j

lemma lay_unique {U : Finset (Fin n)} {x v : Fin n} {i j : ℕ}
    (h1 : Lay G U x v i) (h2 : Lay G U x v j) : i = j := by
  rcases lt_trichotomy i j with h | h | h
  · exact absurd h1.1 (h2.2 i h)
  · exact h
  · exact absurd h2.1 (h1.2 j h)

lemma lay_adj {U : Finset (Fin n)} {x u v : Fin n} {i j : ℕ}
    (hu : Lay G U x u i) (hv : Lay G U x v j) (hvU : v ∈ U) (huv : G.Adj u v) : j ≤ i + 1 := by
  by_contra h
  push Not at h
  exact hv.2 (i + 1) h (reach_adj hu.1 hvU huv)

lemma lay_zero {U : Finset (Fin n)} {x v : Fin n} (h : Lay G U x v 0) : v = x := by
  have := h.1
  rw [reach_zero] at this
  exact Finset.mem_singleton.mp this

/-- A shortest path from `x` to a vertex in layer `d`, one vertex per layer. -/
lemma path_exists {U : Finset (Fin n)} {x : Fin n} (d : ℕ) : ∀ v, Lay G U x v d →
    ∃ g : ℕ → Fin n, g d = v ∧ (∀ j ≤ d, Lay G U x (g j) j) ∧ ∀ j < d, G.Adj (g j) (g (j + 1)) := by
  induction d with
  | zero =>
    intro v hv
    refine ⟨fun _ => v, rfl, fun j hj => ?_, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
    obtain rfl : j = 0 := by omega
    exact hv
  | succ d ih =>
    intro v hv
    have hv1 := hv.1
    rw [reach_succ] at hv1
    rcases Finset.mem_union.mp hv1 with h | h
    · exact absurd h (hv.2 d (Nat.lt_succ_self d))
    obtain ⟨hvU, y, hy, hyv⟩ := Finset.mem_filter.mp h
    have hly : Lay G U x y d :=
      ⟨hy, fun j hj hyj => hv.2 (j + 1) (by omega) (reach_adj hyj hvU hyv)⟩
    obtain ⟨g', hg'd, hg'l, hg'a⟩ := ih y hly
    refine ⟨fun j => if j = d + 1 then v else g' j, by simp, ?_, ?_⟩
    · intro j hj
      by_cases hjd : j = d + 1
      · simp only [hjd, if_true]; exact hv
      · simp only [hjd, if_false]; exact hg'l j (by omega)
    · intro j hj
      by_cases hjd : j = d
      · dsimp only
        rw [if_neg (show ¬ (j = d + 1) by omega), if_pos (show j + 1 = d + 1 by omega), hjd, hg'd]
        exact hyv
      · have h1 : j ≠ d + 1 := by omega
        have h2 : j + 1 ≠ d + 1 := by omega
        simp only [h1, h2, if_false]
        exact hg'a j (by omega)

/-! ## The relaxed Tihany theorem for `s = 3`, ALL `t` -/

/-- **Disjoint dense pair for `χ ≥ q + 3 > ω` (ALL `q ≥ 1`)**: a graph with no
`(q + 2)`-colouring and no `K_{q+3}` has disjoint nonempty `K, L` with `δ(G[K]) ≥ 2` (so `K`
contains a cycle) and `δ(G[L]) ≥ q`. -/
theorem nice_pair_2_q {q : ℕ} (hq : 1 ≤ q) (G : SimpleGraph (Fin n))
    (hnot : ¬ ColN G Finset.univ (q + 2)) (hcf : G.CliqueFree (q + 3)) :
    ∃ K L : Finset (Fin n), Disjoint K L ∧ Nice G 2 K ∧ Nice G q L := by
  by_contra hno
  have hno' : ∀ K L : Finset (Fin n), Disjoint K L → Nice G 2 K → Nice G q L → False :=
    fun K L h1 h2 h3 => hno ⟨K, L, h1, h2, h3⟩
  obtain ⟨T, -, hT, hmin⟩ := exists_critical hnot
  have hdeg : ∀ v ∈ T, q + 2 ≤ dg G T v := by
    intro v hv
    by_contra hlt
    push Not at hlt
    refine hT (colN_extend hv (hmin v hv) (lt_of_le_of_lt ?_ hlt))
    exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset v T))
  have hTne : T.Nonempty := by
    rcases T.eq_empty_or_nonempty with h | h
    · exact absurd ⟨fun _ => 0, fun v hv => absurd (h ▸ hv) (Finset.notMem_empty v),
        fun a ha => absurd (h ▸ ha) (Finset.notMem_empty a)⟩ hT
    · exact h
  -- a low vertex (else Stiebitz's decomposition gives the pair)
  obtain ⟨w, hwT, hwd⟩ : ∃ w ∈ T, dg G T w = q + 2 := by
    by_contra hlow
    push Not at hlow
    obtain ⟨A, -, hAne, hBne, hA2, hBq⟩ := stiebitz_decomposition (G := G) (s := 2) (t := q) hTne
      (fun v hv => by have := hdeg v hv; have := hlow v hv; omega)
    exact hno' A (T \ A) Finset.disjoint_sdiff ⟨hAne, hA2⟩ ⟨hBne, hBq⟩
  -- a forest and a `(q − 1)`-degenerate set never split `T`
  have hsplit : ∀ A ⊆ T, Meager G 1 A → Meager G (q - 1) (T \ A) → False := by
    intro A hAT h1 h2
    have c1 : ColN G A 2 := colN_of_meager h1 (by norm_num)
    have c2 : ColN G (T \ A) q := colN_of_meager h2 hq
    have := colN_union c1 c2
    rw [Finset.union_sdiff_of_subset hAT, show 2 + q = q + 2 by omega] at this
    exact hT this
  -- (★) a forest avoiding `w` that sees `≥ 3` neighbours of `w` stays a forest with `w`
  have star : ∀ X ⊆ T, w ∉ X → Meager G 1 X → 3 ≤ dg G X w → Meager G 1 (insert w X) := by
    intro X hXT hwX hXm hXw
    set F := T.powerset.filter (fun A => X ⊆ A ∧ Meager G 1 A) with hF
    have hXF : X ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hXT, subset_refl _, hXm⟩
    obtain ⟨A, hAF, hAmax⟩ := Finset.exists_max_image F Finset.card ⟨X, hXF⟩
    obtain ⟨hAT', hXA, hAm⟩ := Finset.mem_filter.mp hAF
    have hAT := Finset.mem_powerset.mp hAT'
    have hext : ∀ v ∈ T, v ∉ A → ¬ Meager G 1 (insert v A) := by
      intro v hvT hvA hm
      have := hAmax _ (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
        (Finset.insert_subset hvT hAT), hXA.trans (Finset.subset_insert v A), hm⟩)
      rw [Finset.card_insert_of_notMem hvA] at this
      omega
    obtain ⟨L, hLsub, hL⟩ := nice_of_not_meager (fun h => hsplit A hAT hAm h)
    have hL' : Nice G q L := by rwa [show q - 1 + 1 = q by omega] at hL
    have hall : ∀ v ∈ T \ A, v ∈ L := by
      intro v hv
      by_contra hvL
      obtain ⟨hvT, hvA⟩ := Finset.mem_sdiff.mp hv
      obtain ⟨K, hKsub, hK⟩ := nice_of_not_meager (hext v hvT hvA)
      refine hno' K L ?_ hK hL'
      rw [Finset.disjoint_left]
      intro k hk hkL
      rcases Finset.mem_insert.mp (hKsub hk) with rfl | hkA
      · exact hvL hkL
      · exact (Finset.mem_sdiff.mp (hLsub hkL)).2 hkA
    by_cases hwA : w ∈ A
    · exact meager_mono hAm (Finset.insert_subset hwA hXA)
    · exfalso
      have h1 : q ≤ dg G L w := hL'.2 w (hall w (Finset.mem_sdiff.mpr ⟨hwT, hwA⟩))
      have h2 := dg_split (G := G) hAT w
      have h3 : dg G L w ≤ dg G (T \ A) w := dg_mono hLsub w
      have h4 : dg G X w ≤ dg G A w := dg_mono hXA w
      omega
  set N := T.filter (G.Adj w) with hN
  have hNc : N.card = q + 2 := hwd
  have hwN : w ∉ N := fun h => G.irrefl (Finset.mem_filter.mp h).2
  have hNT : N ⊆ T := Finset.filter_subset _ _
  have hNadj : ∀ v ∈ N, G.Adj w v := fun v hv => (Finset.mem_filter.mp hv).2
  -- a non-edge in `N(w)`
  have hne : ∃ c ∈ N, ∃ d ∈ N, c ≠ d ∧ ¬ G.Adj c d := by
    by_contra h
    push Not at h
    apply hcf (insert w N)
    refine ⟨?_, by rw [Finset.card_insert_of_notMem hwN, hNc]⟩
    intro a ha b hb hab
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · exact absurd rfl hab
    · exact hNadj b hb
    · exact (hNadj a ha).symm
    · exact h a ha b hb hab
  by_cases hA : ∃ x ∈ N, ∃ y ∈ N, ∃ z ∈ N, x ≠ z ∧ y ≠ z ∧ G.Adj x y ∧ ¬ (G.Adj x z ∧ G.Adj y z)
  · -- Case A: a triple of `N(w)` with an edge that is not a triangle
    obtain ⟨x, hx, y, hy, z, hz, hxz, hyz, hxy, hnz⟩ := hA
    have hxy' : x ≠ y := hxy.ne
    have hXN : ({x, y, z} : Finset (Fin n)) ⊆ N := by
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      · exact hx
      · exact hy
      · exact hz
    have hXm : Meager G 1 ({x, y, z} : Finset (Fin n)) := by
      intro Y hYX hYne
      by_cases hzY : z ∈ Y
      · refine ⟨z, hzY, ?_⟩
        by_cases hxz' : G.Adj x z
        · have hsub : Y.filter (G.Adj z) ⊆ {x} := by
            intro u hu
            obtain ⟨huY, hzu⟩ := Finset.mem_filter.mp hu
            have hu' := hYX huY
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu'
            rcases hu' with rfl | rfl | rfl
            · exact Finset.mem_singleton_self _
            · exact absurd ⟨hxz', hzu.symm⟩ hnz
            · exact (G.irrefl hzu).elim
          unfold dg
          exact (Finset.card_le_card hsub).trans (Finset.card_singleton _).le
        · have hsub : Y.filter (G.Adj z) ⊆ {y} := by
            intro u hu
            obtain ⟨huY, hzu⟩ := Finset.mem_filter.mp hu
            have hu' := hYX huY
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu'
            rcases hu' with rfl | rfl | rfl
            · exact absurd hzu.symm hxz'
            · exact Finset.mem_singleton_self _
            · exact (G.irrefl hzu).elim
          unfold dg
          exact (Finset.card_le_card hsub).trans (Finset.card_singleton _).le
      · obtain ⟨v, hv⟩ := hYne
        refine ⟨v, hv, ?_⟩
        have hYxy : Y ⊆ {x, y} := by
          intro u hu
          have hu' := hYX hu
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu'
          rcases hu' with rfl | rfl | rfl
          · simp
          · simp
          · exact absurd hu hzY
        have h1 := Finset.card_le_card hYxy
        have h2 : ({x, y} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
        have h3 := dg_le_erase (G := G) Y v
        have h4 := Finset.card_erase_add_one hv
        omega
    have h3 : 3 ≤ dg G ({x, y, z} : Finset (Fin n)) w :=
      three_le_dg (by simp) (by simp) (by simp) hxy' hxz hyz (hNadj x hx) (hNadj y hy) (hNadj z hz)
    have hK : ¬ Meager G 1 (insert w ({x, y, z} : Finset (Fin n))) := by
      refine not_meager_of (K := {w, x, y}) ?_ ⟨w, by simp⟩ ?_
      · intro u hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu ⊢
        tauto
      · have hwx : w ≠ x := (hNadj x hx).ne
        have hwy : w ≠ y := (hNadj y hy).ne
        intro v hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl
        · exact two_le_dg (a := x) (b := y) (by simp) (by simp) hxy' (hNadj x hx) (hNadj y hy)
        · exact two_le_dg (a := w) (b := y) (by simp) (by simp) hwy (hNadj v hx).symm hxy
        · exact two_le_dg (a := w) (b := x) (by simp) (by simp) hwx (hNadj v hy).symm hxy.symm
    exact hK (star _ (hXN.trans hNT) (fun h => hwN (hXN h)) hXm h3)
  · -- Case B: `N(w)` is independent; use a shortest path between two neighbours of `w`
    have hind : ∀ a ∈ N, ∀ b ∈ N, ¬ G.Adj a b := by
      intro a ha b hb hab
      obtain ⟨c, hc, d, hd, hcd, hncd⟩ := hne
      exact hA (triple ha hb hc hd hab hcd hncd)
    obtain ⟨x1, hx1⟩ : N.Nonempty := by rw [← Finset.card_pos, hNc]; omega
    have hNU : ∀ v ∈ N, v ∈ T.erase w := fun v hv =>
      Finset.mem_erase.mpr ⟨(hNadj v hv).ne.symm, hNT hv⟩
    have hx1U := hNU x1 hx1
    -- another neighbour of `w` is reachable from `x1` in `G[T − w]`
    have hreach : ∃ k, ∃ v ∈ N, v ≠ x1 ∧ v ∈ reach G (T.erase w) x1 k := by
      by_contra hnr
      push Not at hnr
      obtain ⟨x2, hx2⟩ : (N.erase x1).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem hx1, hNc]; omega
      obtain ⟨hx21, hx2N⟩ := Finset.mem_erase.mp hx2
      set R := (T.erase w).filter (fun v => ∃ k, v ∈ reach G (T.erase w) x1 k) with hR
      have hRcl : ∀ a ∈ R, ∀ b ∈ T.erase w, G.Adj a b → b ∈ R := by
        intro a ha b hb hab
        obtain ⟨-, k, hk⟩ := Finset.mem_filter.mp ha
        exact Finset.mem_filter.mpr ⟨hb, k + 1, reach_adj hk hb hab⟩
      have hx1R : x1 ∈ R := Finset.mem_filter.mpr ⟨hx1U, 0, by rw [reach_zero]; simp⟩
      have hx2R : x2 ∉ R := fun h => by
        obtain ⟨-, k, hk⟩ := Finset.mem_filter.mp h
        exact hnr k x2 hx2N hx21 hk
      obtain ⟨c, hcb, hcp⟩ := hmin w hwT
      set σ := Equiv.swap (c x1) (c x2) with hσ
      set c' : Fin n → ℕ := fun v => if v ∈ R then σ (c v) else c v with hc'
      have hc'b : ∀ v ∈ T.erase w, c' v < q + 2 := by
        intro v hv
        simp only [hc']
        split_ifs
        · rw [hσ, Equiv.swap_apply_def]
          split_ifs
          · exact hcb x2 (hNU x2 hx2N)
          · exact hcb x1 hx1U
          · exact hcb v hv
        · exact hcb v hv
      have hc'p : ∀ a ∈ T.erase w, ∀ b ∈ T.erase w, G.Adj a b → c' a ≠ c' b := by
        intro a ha b hb hab
        simp only [hc']
        by_cases haR : a ∈ R
        · have hbR := hRcl a haR b hb hab
          rw [if_pos haR, if_pos hbR]
          exact fun e => hcp a ha b hb hab (σ.injective e)
        · have hbR : b ∉ R := fun h => haR (hRcl b h a ha hab.symm)
          rw [if_neg haR, if_neg hbR]
          exact hcp a ha b hb hab
      have hc'12 : c' x1 = c' x2 := by
        simp only [hc', if_pos hx1R, if_neg hx2R, hσ]
        exact Equiv.swap_apply_left _ _
      refine hT (colN_extend_img c' hc'b hc'p ?_)
      have hNe : (T.erase w).filter (G.Adj w) = N := by
        rw [Finset.filter_erase, ← hN, Finset.erase_eq_of_notMem hwN]
      rw [hNe]
      have hsub : N.image c' ⊆ (N.erase x1).image c' := by
        intro col hcol
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hcol
        by_cases hux : u = x1
        · rw [hux, hc'12]; exact Finset.mem_image_of_mem _ hx2
        · exact Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hux, hu⟩)
      have h1 := Finset.card_le_card hsub
      have h2 := Finset.card_image_le (s := N.erase x1) (f := c')
      have h3 := Finset.card_erase_add_one hx1
      omega
    -- the nearest other neighbour `x2`, at distance `d`
    obtain ⟨d, hd1, hd2⟩ : ∃ d, (∃ v ∈ N, v ≠ x1 ∧ v ∈ reach G (T.erase w) x1 d) ∧
        ∀ j < d, ¬ ∃ v ∈ N, v ≠ x1 ∧ v ∈ reach G (T.erase w) x1 j :=
      ⟨Nat.find hreach, Nat.find_spec hreach, fun j hj => Nat.find_min hreach hj⟩
    obtain ⟨x2, hx2N, hx21, hx2r⟩ := hd1
    have hlay2 : Lay G (T.erase w) x1 x2 d := ⟨hx2r, fun j hj h => hd2 j hj ⟨x2, hx2N, hx21, h⟩⟩
    have hd0 : 1 ≤ d := by
      rcases Nat.eq_zero_or_pos d with h | h
      · rw [h] at hlay2; exact absurd (lay_zero hlay2) hx21
      · exact h
    obtain ⟨g, hgd, hgl, hga⟩ := path_exists (G := G) (U := T.erase w) (x := x1) d x2 hlay2
    have hg0 : g 0 = x1 := lay_zero (hgl 0 (Nat.zero_le _))
    have hgU : ∀ j ≤ d, g j ∈ T.erase w := fun j hj => reach_sub hx1U j (hgl j hj).1
    have hgw : ∀ j ≤ d, g j ≠ w := fun j hj => (Finset.mem_erase.mp (hgU j hj)).1
    -- a third neighbour `z`
    obtain ⟨z, hz⟩ : ((N.erase x1).erase x2).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hx21, hx2N⟩),
        Finset.card_erase_of_mem hx1, hNc]
      omega
    obtain ⟨hz2, hz'⟩ := Finset.mem_erase.mp hz
    obtain ⟨hz1, hzN⟩ := Finset.mem_erase.mp hz'
    have hzU := hNU z hzN
    have hznb : ∀ j ≤ d, G.Adj z (g j) → j + 1 = d := by
      intro j hj hzg
      have hjd : j ≠ d := fun h => hind z hzN x2 hx2N (by rw [← hgd, ← h]; exact hzg)
      by_contra hne'
      exact hd2 (j + 1) (by omega) ⟨z, hzN, hz1, reach_adj (hgl j hj).1 hzU hzg.symm⟩
    obtain ⟨Pth, hP⟩ : ∃ Pth : Finset (Fin n), Pth = (Finset.range (d + 1)).image g := ⟨_, rfl⟩
    have hmemP : ∀ u, u ∈ Pth ↔ ∃ j ≤ d, g j = u := by
      intro u
      rw [hP, Finset.mem_image]
      constructor
      · rintro ⟨j, hj, e⟩; exact ⟨j, by have := Finset.mem_range.mp hj; omega, e⟩
      · rintro ⟨j, hj, e⟩; exact ⟨j, Finset.mem_range.mpr (by omega), e⟩
    have gP : ∀ j ≤ d, g j ∈ Pth := fun j hj => (hmemP _).mpr ⟨j, hj, rfl⟩
    have hzP : z ∉ Pth := by
      intro h
      obtain ⟨j, hj, hgz⟩ := (hmemP z).mp h
      have hl := hgl j hj
      rw [hgz] at hl
      rcases Nat.lt_or_ge j d with h' | h'
      · exact hd2 j h' ⟨z, hzN, hz1, hl.1⟩
      · have hjd : j = d := by omega
        rw [hjd, hgd] at hgz
        exact hz2 hgz.symm
    have hPT : Pth ⊆ T := fun u hu => by
      obtain ⟨j, hj, rfl⟩ := (hmemP u).mp hu
      exact Finset.mem_of_mem_erase (hgU j hj)
    have hwP : w ∉ Pth := fun h => by
      obtain ⟨j, hj, e⟩ := (hmemP w).mp h
      exact hgw j hj e
    have hXT : insert z Pth ⊆ T := Finset.insert_subset (hNT hzN) hPT
    have hwX : w ∉ insert z Pth := by
      intro h
      rcases Finset.mem_insert.mp h with h | h
      · exact hwN (h ▸ hzN)
      · exact hwP h
    have h3 : 3 ≤ dg G (insert z Pth) w := by
      refine three_le_dg (a := g 0) (b := g d) (c := z) (Finset.mem_insert_of_mem (gP 0 (by omega)))
        (Finset.mem_insert_of_mem (gP d le_rfl)) (Finset.mem_insert_self _ _) ?_ ?_ ?_ ?_ ?_ ?_
      · rw [hg0, hgd]; exact hx21.symm
      · rw [hg0]; exact hz1.symm
      · rw [hgd]; exact hz2.symm
      · rw [hg0]; exact hNadj x1 hx1
      · rw [hgd]; exact hNadj x2 hx2N
      · exact hNadj z hzN
    have hXm : Meager G 1 (insert z Pth) := by
      intro Y hYX hYne
      by_cases hzY : z ∈ Y
      · refine ⟨z, hzY, ?_⟩
        have hsub : Y.filter (G.Adj z) ⊆ {g (d - 1)} := by
          intro u hu
          obtain ⟨huY, hzu⟩ := Finset.mem_filter.mp hu
          rcases Finset.mem_insert.mp (hYX huY) with e | huP
          · rw [e] at hzu; exact (G.irrefl hzu).elim
          · obtain ⟨j, hj, e⟩ := (hmemP u).mp huP
            rw [← e] at hzu ⊢
            have := hznb j hj hzu
            rw [Finset.mem_singleton, show j = d - 1 by omega]
        unfold dg
        exact (Finset.card_le_card hsub).trans (Finset.card_singleton _).le
      · have hYP : Y ⊆ Pth := fun u hu => by
          rcases Finset.mem_insert.mp (hYX hu) with e | h
          · rw [e] at hu; exact absurd hu hzY
          · exact h
        set I := (Finset.range (d + 1)).filter (fun j => g j ∈ Y) with hI
        have hIne : I.Nonempty := by
          obtain ⟨u, hu⟩ := hYne
          obtain ⟨j, hj, e⟩ := (hmemP u).mp (hYP hu)
          exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), e ▸ hu⟩⟩
        obtain ⟨j0, hj0I, hj0max⟩ := Finset.exists_max_image I id hIne
        obtain ⟨hj0r, hj0Y⟩ := Finset.mem_filter.mp hj0I
        have hj0d : j0 ≤ d := by have := Finset.mem_range.mp hj0r; omega
        refine ⟨g j0, hj0Y, ?_⟩
        have hsub : Y.filter (G.Adj (g j0)) ⊆ {g (j0 - 1)} := by
          intro u hu
          obtain ⟨huY, hgu⟩ := Finset.mem_filter.mp hu
          obtain ⟨i, hi, e⟩ := (hmemP u).mp (hYP huY)
          rw [← e] at huY hgu ⊢
          have hiI : i ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), huY⟩
          have hij : i ≤ j0 := hj0max i hiI
          have h1 : j0 ≤ i + 1 := lay_adj (hgl i hi) (hgl j0 hj0d) (hgU j0 hj0d) hgu.symm
          have hne' : i ≠ j0 := fun h => by rw [h] at hgu; exact G.irrefl hgu
          rw [Finset.mem_singleton, show i = j0 - 1 by omega]
        unfold dg
        exact (Finset.card_le_card hsub).trans (Finset.card_singleton _).le
    have hK : ¬ Meager G 1 (insert w (insert z Pth)) := by
      refine not_meager_of (K := insert w Pth) (Finset.insert_subset_insert w
        (Finset.subset_insert z Pth)) ⟨w, Finset.mem_insert_self _ _⟩ ?_
      intro v hv
      rcases Finset.mem_insert.mp hv with e | hvP
      · rw [e]
        refine two_le_dg (a := g 0) (b := g d) (Finset.mem_insert_of_mem (gP 0 (by omega)))
          (Finset.mem_insert_of_mem (gP d le_rfl)) ?_ ?_ ?_
        · rw [hg0, hgd]; exact hx21.symm
        · rw [hg0]; exact hNadj x1 hx1
        · rw [hgd]; exact hNadj x2 hx2N
      · obtain ⟨j, hj, e⟩ := (hmemP v).mp hvP
        rw [← e]
        rcases Nat.eq_zero_or_pos j with hj0 | hj0
        · -- the end `x1`
          rw [hj0]
          refine two_le_dg (a := w) (b := g 1) (Finset.mem_insert_self _ _)
            (Finset.mem_insert_of_mem (gP 1 hd0)) (fun h => hgw 1 hd0 h.symm) ?_ (hga 0 (by omega))
          rw [hg0]; exact (hNadj x1 hx1).symm
        · by_cases hjd : j = d
          · -- the end `x2`
            rw [hjd]
            have hadj := hga (d - 1) (by omega)
            rw [show d - 1 + 1 = d by omega] at hadj
            refine two_le_dg (a := w) (b := g (d - 1)) (Finset.mem_insert_self _ _)
              (Finset.mem_insert_of_mem (gP (d - 1) (by omega))) (fun h => hgw (d - 1) (by omega) h.symm)
              ?_ hadj.symm
            rw [hgd]; exact (hNadj x2 hx2N).symm
          · -- an interior vertex
            have hadj := hga (j - 1) (by omega)
            rw [show j - 1 + 1 = j by omega] at hadj
            refine two_le_dg (a := g (j - 1)) (b := g (j + 1))
              (Finset.mem_insert_of_mem (gP (j - 1) (by omega)))
              (Finset.mem_insert_of_mem (gP (j + 1) (by omega))) ?_ hadj.symm (hga j (by omega))
            intro h
            have h1 := hgl (j - 1) (by omega)
            rw [h] at h1
            have := lay_unique h1 (hgl (j + 1) (by omega))
            omega
    exact hK (star _ hXT hwX hXm h3)

/-- **Stiebitz's relaxed Erdős–Lovász Tihany theorem for `s = 3`, ALL `t ≥ 2`**: if
`χ(G) ≥ t + 2 > ω(G)`, then `G` has disjoint `A, B` with `χ(G[A]) ≥ 3` and `col(G[B]) ≥ t`, or
`col(G[A]) ≥ 3` and `χ(G[B]) ≥ t`. -/
theorem relaxed_tihany_3_t {t : ℕ} (ht : 2 ≤ t) (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (t + 1)) (hcf : G.CliqueFree (t + 2)) :
    ∃ A B : Finset (Fin n), Disjoint A B ∧
      ((¬ (G.induce (A : Set (Fin n))).Colorable 2 ∧ ∃ L' ⊆ B, Nice G (t - 1) L') ∨
       ((∃ K' ⊆ A, Nice G 2 K') ∧ ¬ (G.induce (B : Set (Fin n))).Colorable (t - 1))) := by
  have hq : 1 ≤ t - 1 := by omega
  have hnot' : ¬ ColN G Finset.univ (t - 1 + 2) := fun h =>
    hnot (colorable_of_colN_univ G (by rwa [show t - 1 + 2 = t + 1 by omega] at h))
  obtain ⟨K, L, hKL, hK, hL⟩ :=
    nice_pair_2_q hq G hnot' (by rwa [show t - 1 + 3 = t + 2 by omega])
  exact stiebitz_form_of_nice_pair (s := 3) (t := t) G
    (by rwa [show 3 + t - 2 = t + 1 by omega]) (by norm_num) (by omega) K L hKL hK hL

end Erdos628RelaxedTihany3
