import Mathlib

/-!
# Erdős Problem #628 — Stiebitz's decomposition theorem (ALL `(s, t)`) and the relaxed
# Erdős–Lovász Tihany theorem for graphs of colouring number `> χ`

**Main theorem (`stiebitz_decomposition`, ALL `n`, ALL `s, t ≥ 0`)** (Stiebitz 1996, conjectured
by Thomassen): if every vertex of `G[U]` has degree `≥ s + t + 1` in `G[U]`, then `U` splits into
nonempty `A, U \ A` with `δ(G[A]) ≥ s` and `δ(G[U \ A]) ≥ t`. This is the degree analogue of the
Erdős–Lovász Tihany conjecture.

**Corollary (`relaxed_tihany_of_dense`, ALL `(s, t)`)**: if `χ(G) ≥ s + t − 1` and `G` has a
nonempty subgraph of minimum degree `≥ s + t − 1` (i.e. `col(G) ≥ s + t`), then `G` has disjoint
`A, B` with `χ(G[A]) ≥ s` and `col(G[B]) ≥ t`, or `col(G[A]) ≥ s` and `χ(G[B]) ≥ t`. This is
Stiebitz's relaxed Tihany theorem (2017) in the case `col(G) > χ(G)`. With File #105 (`s = 2`), the
remaining case is an `(s + t − 1)`-critical graph with a vertex of degree `s + t − 2`.

Proof of the decomposition (following Schweser–Stiebitz, arXiv 1703.08502, specialised to simple
graphs):
* `extend`: a disjoint pair `δ(A) ≥ s, δ(B) ≥ t` extends to a partition once degrees are
  `≥ s + t − 1`. Grow `A` maximally away from `B`; whatever is left over has minimum degree `≥ t`.
* `pair_of_no_meager`: if no partition into an `s`-degenerate and a `t`-degenerate part exists,
  a minimal `s`-nice set is `s`-degenerate, so its complement contains a `t`-nice set.
* `key`: otherwise take a degenerate partition maximising `e(A) + e(B) + t|A| + s|B|`. If `A` had
  no `s`-nice subset, moving a low-degree vertex of `B` into `A` would raise the weight.

Pure math, standard Lean 4 axioms only.
-/

open SimpleGraph Finset
open scoped Classical

namespace Erdos628StiebitzDecomp

variable {n : ℕ}

/-- Degree of `v` into `S`. -/
noncomputable def dg (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (v : Fin n) : ℕ :=
  (S.filter (G.Adj v)).card

/-- Every vertex of `S` has `≥ f` neighbours in `S`. -/
def Nice (G : SimpleGraph (Fin n)) (f : ℕ) (S : Finset (Fin n)) : Prop :=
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
    (hAU : A ⊆ U) (hBU : B ⊆ U) (hAB : Disjoint A B) (hA : Nice G s A) (hB : Nice G t B)
    (hAne : A.Nonempty) (hBne : B.Nonempty) :
    ∃ X ⊆ U, X.Nonempty ∧ (U \ X).Nonempty ∧ Nice G s X ∧ Nice G t (U \ X) := by
  set F := U.powerset.filter (fun X => A ⊆ X ∧ Disjoint X B ∧ Nice G s X) with hF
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
    ∃ X ⊆ U, X.Nonempty ∧ (U \ X).Nonempty ∧ Nice G s X ∧ Nice G t (U \ X) := by
  set F := U.powerset.filter (fun A => A.Nonempty ∧ Nice G s A) with hF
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
      have hnot : ¬ Nice G s (Y.erase a) := fun hn => by
        have := hAmin _ (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
          ((Finset.erase_subset _ _).trans hAU), hYne', hn⟩)
        rw [Finset.card_erase_of_mem ha] at this
        have := Finset.card_pos.mpr ⟨a, ha⟩
        omega
      unfold Nice at hnot
      push Not at hnot
      obtain ⟨u, hu, hud⟩ := hnot
      refine ⟨u, Finset.mem_of_mem_erase hu, ?_⟩
      have := dg_insert_le (G := G) (Y.erase a) a u
      rw [Finset.insert_erase ha] at this
      omega
    · have hlt : Y.card < A.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hYA, hYeq⟩)
      have hnot : ¬ Nice G s Y := fun hn => by
        have := hAmin _ (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hYA.trans hAU), hYne, hn⟩)
        omega
      unfold Nice at hnot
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
    ∃ K ⊆ A, K.Nonempty ∧ Nice G s K := by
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
    ∃ A ⊆ U, A.Nonempty ∧ (U \ A).Nonempty ∧ Nice G s A ∧ Nice G t (U \ A) := by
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

/-! ## The relaxed Erdős–Lovász Tihany theorem when `col(G) > χ(G)` -/

/-- `G[S]` has a proper colouring with colours `< k`. -/
def ColN (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (k : ℕ) : Prop :=
  ∃ c : Fin n → ℕ, (∀ v ∈ S, c v < k) ∧ ∀ a ∈ S, ∀ b ∈ S, G.Adj a b → c a ≠ c b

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

lemma colN_union_compl {L : Finset (Fin n)} {a b : ℕ}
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

/-- **Relaxed Erdős–Lovász Tihany when `col(G) ≥ s + t` (ALL `(s, t)`)**: if `χ(G) ≥ s + t − 1`
and some nonempty `H` has `δ(G[H]) ≥ s + t − 1`, then `G` has disjoint `A, B` with
`χ(G[A]) ≥ s` and `B ⊇` a nonempty set of minimum degree `≥ t − 1`, or `A ⊇` a nonempty set of
minimum degree `≥ s − 1` and `χ(G[B]) ≥ t`. -/
theorem relaxed_tihany_of_dense {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (s + t - 2)) {H : Finset (Fin n)} (hHne : H.Nonempty)
    (hHd : ∀ v ∈ H, s + t - 1 ≤ dg G H v) :
    ∃ A B : Finset (Fin n), Disjoint A B ∧
      ((¬ (G.induce (A : Set (Fin n))).Colorable (s - 1) ∧
          ∃ L ⊆ B, L.Nonempty ∧ Nice G (t - 1) L) ∨
       ((∃ K ⊆ A, K.Nonempty ∧ Nice G (s - 1) K) ∧
          ¬ (G.induce (B : Set (Fin n))).Colorable (t - 1))) := by
  obtain ⟨K, hKH, hKne, hLne, hKn, hLn⟩ :=
    stiebitz_decomposition (G := G) (s := s - 1) (t := t - 1) hHne
      (fun v hv => by have := hHd v hv; omega)
  set L := H \ K with hL
  have hKL : Disjoint K L := Finset.disjoint_sdiff
  refine ⟨Finset.univ \ L, L, Finset.sdiff_disjoint, ?_⟩
  by_cases hA : (G.induce ((Finset.univ \ L : Finset (Fin n)) : Set (Fin n))).Colorable (s - 1)
  · right
    refine ⟨⟨K, fun x hx => Finset.mem_sdiff.mpr ⟨Finset.mem_univ x,
      Finset.disjoint_left.mp hKL hx⟩, hKne, hKn⟩, fun hB => hnot ?_⟩
    have h1 : ColN G (Finset.univ \ L) (s - 1) := colN_of_induce G (fun x hx => hx) hA
    have h2 : ColN G L (t - 1) := colN_of_induce G (fun x hx => hx) hB
    have := colN_union_compl h1 h2
    exact colorable_of_colN_univ G (by rwa [show s - 1 + (t - 1) = s + t - 2 by omega] at this)
  · left
    exact ⟨hA, L, subset_refl _, hLne, hLn⟩

end Erdos628StiebitzDecomp
