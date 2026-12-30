import Mathlib

/-!
# Erdős Problem #628 — Stiebitz's relaxed Erdős–Lovász Tihany theorem for claw-free graphs,
# ALL `(s, t)`

**Main theorem (`nice_pair_local`, ALL `p, q ≥ 1`, ALL `n`)**: suppose `χ(G) ≥ p + q + 1 > ω(G)`,
every independent set inside a neighbourhood has `≤ r` vertices, and `r (p − 1) < p + q`. Then
`G` has disjoint nonempty `K, L` with `δ(G[K]) ≥ p` and `δ(G[L]) ≥ q`.

**Corollaries**
* `relaxed_tihany_claw_free` (ALL `s, t ≥ 2`): a claw-free `G` with `χ(G) = s + t − 1 > ω(G)` has
  disjoint `A, B` with `χ(G[A]) ≥ s` and `col(G[B]) ≥ t`, or `col(G[A]) ≥ s` and `χ(G[B]) ≥ t`.
  This is Stiebitz's relaxed Tihany theorem (2017) for claw-free graphs.
* `relaxed_tihany_of_local_alpha`: the same whenever neighbourhoods have independence number
  `≤ r` and `r (s − 2) < s + t − 2`.

The proof is self-contained. Take a critical `T` and assume no pair exists.
* No low vertex: Stiebitz's decomposition (File #106).
* Low vertex `w`: (★) any `(p − 1)`-degenerate `X ∌ w` that sees `≥ p + 1` neighbours of `w`
  stays `(p − 1)`-degenerate with `w` added. Otherwise `T − X` contains a `q`-nice `L ∌ w`.
* (★) on `K_p ∪ {z} ⊆ N(w)` forces `N(w)` to be a clique once it contains a `K_p`. On a minimal
  subgraph of `N(w)` of minimum degree `≥ p − 1` it rules out such subgraphs entirely. So `N(w)`
  is `(p − 2)`-degenerate, hence `(p − 1)`-colourable, so some colour class has
  `≥ (p + q)/(p − 1) > r` vertices.

Pure math, standard Lean 4 axioms only.
-/

open SimpleGraph Finset
open scoped Classical

namespace Erdos628RelaxedTihanyClawFree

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

/-! ## The local lemma at a low vertex -/

/-- Claw-free: no vertex has three pairwise non-adjacent neighbours. -/
def ClawFree (G : SimpleGraph (Fin n)) : Prop :=
  ∀ v a b c : Fin n, G.Adj v a → G.Adj v b → G.Adj v c → a ≠ b → a ≠ c → b ≠ c →
    G.Adj a b ∨ G.Adj a c ∨ G.Adj b c

/-- **Disjoint dense pair from sparse neighbourhood independence (ALL `p, q ≥ 1`)**: if
`χ(G) ≥ p + q + 1 > ω(G)` and every independent set inside a neighbourhood has `≤ r` vertices,
where `r (p − 1) < p + q`, then `G` has disjoint nonempty `K, L` with `δ(G[K]) ≥ p`,
`δ(G[L]) ≥ q`. -/
theorem nice_pair_local {p q r : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (G : SimpleGraph (Fin n))
    (hnot : ¬ ColN G Finset.univ (p + q)) (hcf : G.CliqueFree (p + q + 1))
    (hα : ∀ v : Fin n, ∀ I : Finset (Fin n), (∀ x ∈ I, G.Adj v x) →
      (∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b) → I.card ≤ r)
    (hr : r * (p - 1) < p + q) :
    ∃ K L : Finset (Fin n), Disjoint K L ∧ Nice G p K ∧ Nice G q L := by
  by_contra hno
  have hno' : ∀ K L : Finset (Fin n), Disjoint K L → Nice G p K → Nice G q L → False :=
    fun K L h1 h2 h3 => hno ⟨K, L, h1, h2, h3⟩
  obtain ⟨T, -, hT, hmin⟩ := exists_critical hnot
  have hdeg : ∀ v ∈ T, p + q ≤ dg G T v := by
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
  obtain ⟨w, hwT, hwd⟩ : ∃ w ∈ T, dg G T w = p + q := by
    by_contra hlow
    push Not at hlow
    obtain ⟨A, -, hAne, hBne, hA2, hBq⟩ := stiebitz_decomposition (G := G) (s := p) (t := q) hTne
      (fun v hv => by have := hdeg v hv; have := hlow v hv; omega)
    exact hno' A (T \ A) Finset.disjoint_sdiff ⟨hAne, hA2⟩ ⟨hBne, hBq⟩
  have hsplit : ∀ A ⊆ T, Meager G (p - 1) A → Meager G (q - 1) (T \ A) → False := by
    intro A hAT h1 h2
    have c1 : ColN G A p := colN_of_meager h1 hp
    have c2 : ColN G (T \ A) q := colN_of_meager h2 hq
    have := colN_union c1 c2
    rw [Finset.union_sdiff_of_subset hAT] at this
    exact hT this
  -- (★) a `(p − 1)`-degenerate `X ∌ w` seeing `≥ p + 1` neighbours of `w` stays so with `w`
  have star : ∀ X ⊆ T, w ∉ X → Meager G (p - 1) X → p + 1 ≤ dg G X w →
      Meager G (p - 1) (insert w X) := by
    intro X hXT hwX hXm hXw
    by_contra hK
    obtain ⟨L, hLsub, hL⟩ := nice_of_not_meager (fun h => hsplit X hXT hXm h)
    have hL' : Nice G q L := by rwa [show q - 1 + 1 = q by omega] at hL
    have hwL : w ∉ L := by
      intro hwL
      have h1 : q ≤ dg G L w := hL'.2 w hwL
      have h2 := dg_split (G := G) hXT w
      have h3 : dg G L w ≤ dg G (T \ X) w := dg_mono hLsub w
      omega
    obtain ⟨K, hKsub, hK'⟩ := nice_of_not_meager hK
    have hK'' : Nice G p K := by rwa [show p - 1 + 1 = p by omega] at hK'
    refine hno' K L ?_ hK'' hL'
    rw [Finset.disjoint_left]
    intro k hk hkL
    rcases Finset.mem_insert.mp (hKsub hk) with e | hkX
    · exact hwL (e ▸ hkL)
    · exact (Finset.mem_sdiff.mp (hLsub hkL)).2 hkX
  set N := T.filter (G.Adj w) with hN
  have hNc : N.card = p + q := hwd
  have hwN : w ∉ N := fun h => G.irrefl (Finset.mem_filter.mp h).2
  have hNT : N ⊆ T := Finset.filter_subset _ _
  have hNadj : ∀ v ∈ N, G.Adj w v := fun v hv => (Finset.mem_filter.mp hv).2
  -- (A) every other neighbour of `w` is joined to all of a `p`-clique in `N(w)`
  have lemA : ∀ Q ⊆ N, Q.card = p → (∀ a ∈ Q, ∀ b ∈ Q, a ≠ b → G.Adj a b) →
      ∀ z ∈ N, z ∉ Q → ∀ c ∈ Q, G.Adj z c := by
    intro Q hQN hQc hQcl z hzN hzQ c hcQ
    by_contra hzc
    have hXN : insert z Q ⊆ N := Finset.insert_subset hzN hQN
    have hXc : (insert z Q).card = p + 1 := by rw [Finset.card_insert_of_notMem hzQ, hQc]
    have hXm : Meager G (p - 1) (insert z Q) := by
      intro Y hYX hYne
      by_cases hYeq : Y = insert z Q
      · refine ⟨z, by rw [hYeq]; exact Finset.mem_insert_self _ _, ?_⟩
        rw [hYeq]
        unfold dg
        have hsub : (insert z Q).filter (G.Adj z) ⊆ Q.erase c := by
          intro u hu
          obtain ⟨huX, hzu⟩ := Finset.mem_filter.mp hu
          rcases Finset.mem_insert.mp huX with e | huQ
          · rw [e] at hzu; exact (G.irrefl hzu).elim
          · exact Finset.mem_erase.mpr ⟨fun e => hzc (e ▸ hzu), huQ⟩
        have := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hcQ, hQc] at this
        exact this
      · obtain ⟨v, hv⟩ := hYne
        refine ⟨v, hv, ?_⟩
        have hlt : Y.card < (insert z Q).card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hYX, hYeq⟩)
        rw [hXc] at hlt
        have h1 := dg_le_erase (G := G) Y v
        have h2 := Finset.card_erase_add_one hv
        omega
    have h3 : p + 1 ≤ dg G (insert z Q) w := by
      unfold dg
      rw [Finset.filter_true_of_mem (fun x hx => hNadj x (hXN hx)), hXc]
    have hK : ¬ Meager G (p - 1) (insert w (insert z Q)) := by
      refine not_meager_of (K := insert w Q)
        (Finset.insert_subset_insert w (Finset.subset_insert z Q)) ⟨w, Finset.mem_insert_self _ _⟩ ?_
      intro v hv
      rcases Finset.mem_insert.mp hv with e | hvQ
      · rw [e]
        have hsub : Q ⊆ (insert w Q).filter (G.Adj w) := fun x hx =>
          Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem hx, hNadj x (hQN hx)⟩
        have := Finset.card_le_card hsub
        unfold dg
        omega
      · have hsub : insert w (Q.erase v) ⊆ (insert w Q).filter (G.Adj v) := by
          intro x hx
          rcases Finset.mem_insert.mp hx with e | hx'
          · rw [e]
            exact Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, (hNadj v (hQN hvQ)).symm⟩
          · obtain ⟨hxv, hxQ⟩ := Finset.mem_erase.mp hx'
            exact Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem hxQ, hQcl v hvQ x hxQ (Ne.symm hxv)⟩
        have h1 := Finset.card_le_card hsub
        have hwQ : w ∉ Q.erase v := fun h => hwN (hQN (Finset.mem_of_mem_erase h))
        rw [Finset.card_insert_of_notMem hwQ, Finset.card_erase_of_mem hvQ, hQc] at h1
        unfold dg
        omega
    exact hK (star _ (hXN.trans hNT) (fun h => hwN (hXN h)) hXm h3)
  -- (B) so `N(w)` contains no `p`-clique
  have lemB : ∀ Q ⊆ N, Q.card = p → (∀ a ∈ Q, ∀ b ∈ Q, a ≠ b → G.Adj a b) → False := by
    intro Q hQN hQc hQcl
    have hNcl : ∀ a ∈ N, ∀ b ∈ N, a ≠ b → G.Adj a b := by
      intro a ha b hb hab
      by_cases haQ : a ∈ Q <;> by_cases hbQ : b ∈ Q
      · exact hQcl a haQ b hbQ hab
      · exact (lemA Q hQN hQc hQcl b hb hbQ a haQ).symm
      · exact lemA Q hQN hQc hQcl a ha haQ b hbQ
      · obtain ⟨c, hc⟩ : Q.Nonempty := by rw [← Finset.card_pos, hQc]; omega
        have haQe : a ∉ Q.erase c := fun h => haQ (Finset.mem_of_mem_erase h)
        have hQ'N : insert a (Q.erase c) ⊆ N :=
          Finset.insert_subset ha ((Finset.erase_subset c Q).trans hQN)
        have hQ'c : (insert a (Q.erase c)).card = p := by
          rw [Finset.card_insert_of_notMem haQe, Finset.card_erase_of_mem hc, hQc]
          omega
        have hQ'cl : ∀ x ∈ insert a (Q.erase c), ∀ y ∈ insert a (Q.erase c), x ≠ y →
            G.Adj x y := by
          intro x hx y hy hxy
          rcases Finset.mem_insert.mp hx with ex | hx' <;>
            rcases Finset.mem_insert.mp hy with ey | hy'
          · exact absurd (ex.trans ey.symm) hxy
          · rw [ex]; exact lemA Q hQN hQc hQcl a ha haQ y (Finset.mem_of_mem_erase hy')
          · rw [ey]; exact (lemA Q hQN hQc hQcl a ha haQ x (Finset.mem_of_mem_erase hx')).symm
          · exact hQcl x (Finset.mem_of_mem_erase hx') y (Finset.mem_of_mem_erase hy') hxy
        have hbQ' : b ∉ insert a (Q.erase c) := by
          intro h
          rcases Finset.mem_insert.mp h with e | h'
          · exact hab e.symm
          · exact hbQ (Finset.mem_of_mem_erase h')
        exact (lemA _ hQ'N hQ'c hQ'cl b hb hbQ' a (Finset.mem_insert_self _ _)).symm
    apply hcf (insert w N)
    refine ⟨?_, by rw [Finset.card_insert_of_notMem hwN, hNc]⟩
    intro a ha b hb hab
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · exact absurd rfl hab
    · exact hNadj b hb
    · exact (hNadj a ha).symm
    · exact hNcl a ha b hb hab
  -- (C) `N(w)` has no nonempty subgraph of minimum degree `≥ p − 1`
  have lemC : ∀ Y ⊆ N, Y.Nonempty → (∀ v ∈ Y, p - 1 ≤ dg G Y v) → False := by
    intro Y0 hY0N hY0ne hY0d
    set F := N.powerset.filter (fun Y => Y.Nonempty ∧ ∀ v ∈ Y, p - 1 ≤ dg G Y v) with hF
    have hY0F : Y0 ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hY0N, hY0ne, hY0d⟩
    obtain ⟨C, hCF, hCmin⟩ := Finset.exists_min_image F Finset.card ⟨Y0, hY0F⟩
    obtain ⟨hCN', hCne, hCd⟩ := Finset.mem_filter.mp hCF
    have hCN := Finset.mem_powerset.mp hCN'
    have hsmall : ∀ Y ⊆ C, Y.Nonempty → Y.card < C.card → ∃ v ∈ Y, dg G Y v < p - 1 := by
      intro Y hYC hYne hYc
      by_contra h
      push Not at h
      have := hCmin Y (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hYC.trans hCN), hYne, h⟩)
      omega
    obtain ⟨v0, hv0⟩ := hCne
    have hCp : p ≤ C.card := by
      have h1 := hCd v0 hv0
      have h2 := dg_le_erase (G := G) C v0
      have h3 := Finset.card_erase_add_one hv0
      omega
    have hCm : Meager G (p - 1) C := by
      intro Y hYC hYne
      by_cases hYeq : Y = C
      · rw [hYeq]
        by_cases hce : (C.erase v0).Nonempty
        · obtain ⟨u, hu, hud⟩ := hsmall (C.erase v0) (Finset.erase_subset _ _) hce
            (by rw [Finset.card_erase_of_mem hv0]; omega)
          refine ⟨u, Finset.mem_of_mem_erase hu, ?_⟩
          have := dg_insert_le (G := G) (C.erase v0) v0 u
          rw [Finset.insert_erase hv0] at this
          omega
        · refine ⟨v0, hv0, ?_⟩
          have h2 := dg_le_erase (G := G) C v0
          rw [Finset.not_nonempty_iff_eq_empty] at hce
          rw [hce, Finset.card_empty] at h2
          omega
      · obtain ⟨v, hv, hvd⟩ := hsmall Y hYC hYne
          (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hYC, hYeq⟩))
        exact ⟨v, hv, by omega⟩
    have hwC : w ∉ C := fun h => hwN (hCN h)
    have hCw : ∀ v ∈ insert w C, p - 1 + 1 ≤ dg G (insert w C) v := by
      intro v hv
      rcases Finset.mem_insert.mp hv with e | hvC
      · rw [e]
        have hsub : C ⊆ (insert w C).filter (G.Adj w) := fun x hx =>
          Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem hx, hNadj x (hCN hx)⟩
        have := Finset.card_le_card hsub
        unfold dg
        omega
      · rw [dg_insert_other hwC, if_pos (hNadj v (hCN hvC)).symm]
        have := hCd v hvC
        omega
    have hCnm : ¬ Meager G (p - 1) (insert w C) :=
      not_meager_of (subset_refl _) ⟨w, Finset.mem_insert_self _ _⟩ hCw
    have hCc : C.card = p := by
      by_contra hne
      have h3 : p + 1 ≤ dg G C w := by
        unfold dg
        rw [Finset.filter_true_of_mem (fun x hx => hNadj x (hCN hx))]
        omega
      exact hCnm (star C (hCN.trans hNT) hwC hCm h3)
    refine lemB C hCN hCc (fun a ha b hb hab => ?_)
    by_contra hnab
    have h1 := hCd a ha
    have hsub : C.filter (G.Adj a) ⊆ (C.erase a).erase b := by
      intro x hx
      obtain ⟨hxC, hax⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_erase.mpr ⟨fun e => hnab (e ▸ hax), Finset.mem_erase.mpr ⟨hax.ne.symm, hxC⟩⟩
    have h2 := Finset.card_le_card hsub
    have hb' : b ∈ C.erase a := Finset.mem_erase.mpr ⟨Ne.symm hab, hb⟩
    have h3 := Finset.card_erase_add_one hb'
    have h4 := Finset.card_erase_add_one ha
    unfold dg at h1
    omega
  -- conclusion: `N(w)` is `(p − 1)`-colourable, so some colour class has `> r` vertices
  rcases Nat.lt_or_ge p 2 with hp1 | hp2
  · obtain ⟨x, hx⟩ : N.Nonempty := by rw [← Finset.card_pos, hNc]; omega
    exact lemC {x} (Finset.singleton_subset_iff.mpr hx) (Finset.singleton_nonempty x)
      (fun v _ => by omega)
  · have hNm : Meager G (p - 1 - 1) N := by
      intro Y hYN hYne
      by_contra h
      push Not at h
      exact lemC Y hYN hYne (fun v hv => by have := h v hv; omega)
    obtain ⟨c, hcb, hcp⟩ := colN_of_meager hNm (show 1 ≤ p - 1 by omega)
    have hle : N.card ≤ (p - 1) * r := by
      rw [Finset.card_eq_sum_card_fiberwise (f := c) (t := Finset.range (p - 1))
        (fun x hx => Finset.mem_range.mpr (hcb x hx))]
      refine le_trans (Finset.sum_le_sum (g := fun _ => r) ?_) ?_
      · intro i _
        apply hα w
        · intro x hx
          exact hNadj x (Finset.mem_filter.mp hx).1
        · intro a ha b hb hab
          obtain ⟨haN, hai⟩ := Finset.mem_filter.mp ha
          obtain ⟨hbN, hbi⟩ := Finset.mem_filter.mp hb
          exact hcp a haN b hbN hab (hai.trans hbi.symm)
      · rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    rw [hNc, Nat.mul_comm] at hle
    generalize r * (p - 1) = M at hle hr
    omega

/-! ## Claw-free graphs: ALL `(s, t)` -/

lemma indep_nbhd_le_two (hG : ClawFree G) (v : Fin n) (I : Finset (Fin n))
    (hI : ∀ x ∈ I, G.Adj v x) (hind : ∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b) : I.card ≤ 2 := by
  by_contra h
  push Not at h
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp h
  rcases hG v a b c (hI a ha) (hI b hb) (hI c hc) hab hac hbc with h | h | h
  · exact hind a ha b hb h
  · exact hind a ha c hc h
  · exact hind b hb c hc h

/-- **Claw-free dense pair, ALL `p, q ≥ 1`**: a claw-free graph with `χ ≥ p + q + 1` and no
`K_{p+q+1}` has disjoint nonempty `K, L` with `δ(G[K]) ≥ p` and `δ(G[L]) ≥ q`. -/
theorem nice_pair_claw_free {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (G : SimpleGraph (Fin n))
    (hG : ClawFree G) (hnot : ¬ ColN G Finset.univ (p + q)) (hcf : G.CliqueFree (p + q + 1)) :
    ∃ K L : Finset (Fin n), Disjoint K L ∧ Nice G p K ∧ Nice G q L := by
  rcases le_total p q with hpq | hqp
  · exact nice_pair_local hp hq G hnot hcf (indep_nbhd_le_two hG) (by omega)
  · obtain ⟨K, L, hKL, hK, hL⟩ := nice_pair_local (r := 2) hq hp G
      (by rwa [show q + p = p + q by omega]) (by rwa [show q + p + 1 = p + q + 1 by omega])
      (indep_nbhd_le_two hG) (by omega)
    exact ⟨L, K, hKL.symm, hL, hK⟩

/-- **Stiebitz's relaxed Erdős–Lovász Tihany theorem for claw-free graphs, ALL `(s, t)`**: if
`G` is claw-free and `χ(G) = s + t − 1 > ω(G)`, then `G` has disjoint `A, B` with
`χ(G[A]) ≥ s` and `col(G[B]) ≥ t`, or `col(G[A]) ≥ s` and `χ(G[B]) ≥ t`. -/
theorem relaxed_tihany_claw_free {s t : ℕ} (hs : 2 ≤ s) (ht : 2 ≤ t) (G : SimpleGraph (Fin n))
    (hG : ClawFree G) (hnot : ¬ G.Colorable (s + t - 2)) (hcf : G.CliqueFree (s + t - 1)) :
    ∃ A B : Finset (Fin n), Disjoint A B ∧
      ((¬ (G.induce (A : Set (Fin n))).Colorable (s - 1) ∧ ∃ L' ⊆ B, Nice G (t - 1) L') ∨
       ((∃ K' ⊆ A, Nice G (s - 1) K') ∧ ¬ (G.induce (B : Set (Fin n))).Colorable (t - 1))) := by
  have hnot' : ¬ ColN G Finset.univ (s - 1 + (t - 1)) := fun h =>
    hnot (colorable_of_colN_univ G (by rwa [show s - 1 + (t - 1) = s + t - 2 by omega] at h))
  obtain ⟨K, L, hKL, hK, hL⟩ := nice_pair_claw_free (p := s - 1) (q := t - 1) (by omega)
    (by omega) G hG hnot' (by rwa [show s - 1 + (t - 1) + 1 = s + t - 1 by omega])
  exact stiebitz_form_of_nice_pair G hnot (by omega) (by omega) K L hKL hK hL

/-- **Relaxed Tihany when neighbourhoods have small independence number**: if every independent
set inside a neighbourhood has `≤ r` vertices and `r (s − 2) < s + t − 2`, the relaxed
conclusion holds for `χ(G) = s + t − 1 > ω(G)`. For example, `K_{1,4}`-free graphs (`r = 3`) with
`t > 2s − 4`. -/
theorem relaxed_tihany_of_local_alpha {s t r : ℕ} (hs : 2 ≤ s) (ht : 2 ≤ t)
    (G : SimpleGraph (Fin n))
    (hα : ∀ v : Fin n, ∀ I : Finset (Fin n), (∀ x ∈ I, G.Adj v x) →
      (∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b) → I.card ≤ r)
    (hr : r * (s - 2) < s + t - 2)
    (hnot : ¬ G.Colorable (s + t - 2)) (hcf : G.CliqueFree (s + t - 1)) :
    ∃ A B : Finset (Fin n), Disjoint A B ∧
      ((¬ (G.induce (A : Set (Fin n))).Colorable (s - 1) ∧ ∃ L' ⊆ B, Nice G (t - 1) L') ∨
       ((∃ K' ⊆ A, Nice G (s - 1) K') ∧ ¬ (G.induce (B : Set (Fin n))).Colorable (t - 1))) := by
  have hnot' : ¬ ColN G Finset.univ (s - 1 + (t - 1)) := fun h =>
    hnot (colorable_of_colN_univ G (by rwa [show s - 1 + (t - 1) = s + t - 2 by omega] at h))
  obtain ⟨K, L, hKL, hK, hL⟩ := nice_pair_local (p := s - 1) (q := t - 1) (by omega) (by omega)
    G hnot' (by rwa [show s - 1 + (t - 1) + 1 = s + t - 1 by omega]) hα
    (by rwa [show s - 1 - 1 = s - 2 by omega, show s - 1 + (t - 1) = s + t - 2 by omega])
  exact stiebitz_form_of_nice_pair G hnot (by omega) (by omega) K L hKL hK hL

end Erdos628RelaxedTihanyClawFree
