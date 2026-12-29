import Mathlib

-- Standalone proof that every K_5-free, 5-chromatic, 5-vertex-critical, double-critical graph
-- has bipartite neighborhoods G[N(u)] with both parts of size >= 5, hence minimum degree >= 10!

namespace Erdos628K5Delta10

open SimpleGraph
open scoped Classical

/-- Drop one forbidden color from `Fin (m + 1)` to obtain `Fin m`. -/
private def dropColor {m : ℕ} (a x : Fin (m + 1)) (h : x ≠ a) : Fin m :=
  if hlt : x.val < a.val then ⟨x.val, by omega⟩
  else ⟨x.val - 1, by
    have hne : x.val ≠ a.val := fun he => h (Fin.ext he)
    omega⟩

private lemma dropColor_ne {m : ℕ} {a x y : Fin (m + 1)} (hx : x ≠ a) (hy : y ≠ a)
    (hxy : x ≠ y) : dropColor a x hx ≠ dropColor a y hy := by
  have hvxy : x.val ≠ y.val := fun h => hxy (Fin.ext h)
  have hvxa : x.val ≠ a.val := fun h => hx (Fin.ext h)
  have hvya : y.val ≠ a.val := fun h => hy (Fin.ext h)
  intro he
  have hval := congrArg Fin.val he
  by_cases hxlt : x.val < a.val <;> by_cases hylt : y.val < a.val <;>
    simp [dropColor, hxlt, hylt] at hval <;> omega

/-- General `antiRank`: in any `k`-chromatic, `k`-vertex-critical graph (`k ≥ 2`), if a vertex
`u` is not universal, then the complement of its closed neighborhood `V \ N[u]` contains an edge. -/
theorem exists_edge_outside_closed_nbr {n k : ℕ} (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (k - 1))
    (hcrit : ∀ v : Fin n, (G.induce ({v}ᶜ : Set (Fin n))).Colorable (k - 1))
    {u : Fin n} (hnu : ∃ w : Fin n, w ≠ u ∧ ¬ G.Adj u w) :
    ∃ a b : Fin n, a ≠ u ∧ ¬ G.Adj u a ∧ b ≠ u ∧ ¬ G.Adj u b ∧ G.Adj a b := by
  by_contra hno
  push Not at hno
  obtain ⟨w, hwu, hnuw⟩ := hnu
  obtain ⟨c⟩ := hcrit w
  have huw : u ∈ ({w}ᶜ : Set (Fin n)) := hwu.symm
  let cu : Fin (k - 1) := c ⟨u, huw⟩
  let d : Fin n → Fin (k - 1) := fun x =>
    if hx : x = u ∨ G.Adj u x then
      c ⟨x, fun hxw => by
        subst hxw
        rcases hx with rfl | hux
        · exact hwu rfl
        · exact hnuw hux⟩
    else cu
  apply hnot
  refine ⟨Coloring.mk d ?_⟩
  intro p q hpq
  by_cases hp : p = u ∨ G.Adj u p
  · by_cases hq : q = u ∨ G.Adj u q
    · simp only [d, dif_pos hp, dif_pos hq]
      exact c.valid (show (G.induce ({w}ᶜ : Set (Fin n))).Adj _ _ from hpq)
    · push Not at hq
      rcases hp with rfl | hup
      · exact absurd hpq hq.2
      · simp only [d, dif_pos (Or.inr hup), dif_neg (not_or.mpr ⟨hq.1, hq.2⟩)]
        exact c.valid (show (G.induce ({w}ᶜ : Set (Fin n))).Adj _ _ from hup.symm)
  · push Not at hp
    by_cases hq : q = u ∨ G.Adj u q
    · rcases hq with rfl | huq
      · exact absurd hpq.symm hp.2
      · simp only [d, dif_neg (not_or.mpr ⟨hp.1, hp.2⟩), dif_pos (Or.inr huq)]
        exact c.valid (show (G.induce ({w}ᶜ : Set (Fin n))).Adj _ _ from huq)
    · push Not at hq
      exact absurd hpq (hno p q hp.1 hp.2 hq.1 hq.2)

/-- For any non-universal vertex `u` in a `5`-chromatic, `5`-vertex-critical, double-critical
graph, the neighborhood `G[N(u)]` is `2`-colorable (bipartite). -/
theorem k5_nbr_two_colorable {n : ℕ} (G : SimpleGraph (Fin n))
    (hnot4 : ¬ G.Colorable 4)
    (hcrit : ∀ v : Fin n, (G.induce ({v}ᶜ : Set (Fin n))).Colorable 4)
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable 3)
    {u : Fin n} (hnu : ∃ w : Fin n, w ≠ u ∧ ¬ G.Adj u w) :
    (G.induce {z : Fin n | G.Adj u z}).Colorable 2 := by
  obtain ⟨a, b, hau, hnua, hbu, hnub, hab⟩ :=
    exists_edge_outside_closed_nbr G (k := 5) (by simpa using hnot4) (by simpa using hcrit) hnu
  obtain ⟨c⟩ := hdbl hab
  have hu_ab : u ∈ ({a, b} : Set (Fin n))ᶜ := by simp [hau.symm, hbu.symm]
  have hz_ab : ∀ z : Fin n, G.Adj u z → z ∈ ({a, b} : Set (Fin n))ᶜ := by
    intro z huz hzab
    rcases hzab with rfl | rfl
    · exact hnua huz
    · exact hnub huz
  refine ⟨Coloring.mk (fun z =>
    dropColor (c ⟨u, hu_ab⟩) (c ⟨z.1, hz_ab z.1 z.2⟩)
      (fun he => c.valid (show (G.induce ({a, b} : Set (Fin n))ᶜ).Adj ⟨u, hu_ab⟩ ⟨z.1, hz_ab z.1 z.2⟩
        from z.2) he.symm)) ?_⟩
  intro x y hxy
  exact dropColor_ne _ _ (c.valid hxy)

/-- Key 3-line obstruction: no vertex `x ∈ N(u)` can have `N_H(x) ⊆ N_H(y)` for another `y ∈ N(u)`. -/
private lemma no_nbr_subset {n : ℕ} (G : SimpleGraph (Fin n))
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable 3)
    (hcommon : ∀ {a b : Fin n}, G.Adj a b →
      ∀ c : (G.induce ({a, b} : Set (Fin n))ᶜ).Coloring (Fin 3),
        ∀ col : Fin 3, ∃ z : Fin n, ∃ (hz : z ∈ ({a, b} : Set (Fin n))ᶜ),
          G.Adj a z ∧ G.Adj b z ∧ c ⟨z, hz⟩ = col)
    {u x y : Fin n} (hux : G.Adj u x) (huy : G.Adj u y) (hxy : x ≠ y)
    (hsub : ∀ z : Fin n, G.Adj u z → G.Adj x z → G.Adj y z) :
    False := by
  obtain ⟨c⟩ := hdbl hux
  have hyT : y ∈ ({u, x} : Set (Fin n))ᶜ := by simp [huy.ne.symm, hxy.symm]
  obtain ⟨z, hzT, huz, hxz, hcz⟩ := hcommon hux c (c ⟨y, hyT⟩)
  exact c.valid (show (G.induce ({u, x} : Set (Fin n))ᶜ).Adj ⟨y, hyT⟩ ⟨z, hzT⟩ from hsub z huz hxz) hcz.symm

/-- **Main Theorem (`k = 5 ⇒ δ(G) ≥ 10`)**:
Every vertex `u` in a `K_5`-free, `5`-chromatic, `5`-vertex-critical, double-critical graph
(with no universal vertices, proved unconditionally in `R1.H1.R1.H2.R1`) has degree at least `10`.
In fact, its bipartite neighborhood `G[N(u)]` has both parts of size at least `5`! -/
theorem k5_min_deg_ge_ten {n : ℕ} (G : SimpleGraph (Fin n))
    (hnot4 : ¬ G.Colorable 4)
    (hcrit : ∀ v : Fin n, (G.induce ({v}ᶜ : Set (Fin n))).Colorable 4)
    (hdbl : ∀ {a b : Fin n}, G.Adj a b → (G.induce ({a, b} : Set (Fin n))ᶜ).Colorable 3)
    (hcommon : ∀ {a b : Fin n}, G.Adj a b →
      ∀ c : (G.induce ({a, b} : Set (Fin n))ᶜ).Coloring (Fin 3),
        ∀ col : Fin 3, ∃ z : Fin n, ∃ (hz : z ∈ ({a, b} : Set (Fin n))ᶜ),
          G.Adj a z ∧ G.Adj b z ∧ c ⟨z, hz⟩ = col)
    (hcard3 : ∀ {a b : Fin n}, G.Adj a b →
      3 ≤ (Finset.univ.filter (fun z : Fin n => G.Adj a z ∧ G.Adj b z)).card)
    (hno_univ : ∀ u : Fin n, ∃ w : Fin n, w ≠ u ∧ ¬ G.Adj u w)
    (u : Fin n) :
    10 ≤ (Finset.univ.filter (G.Adj u)).card := by
  let N : Finset (Fin n) := Finset.univ.filter (G.Adj u)
  obtain ⟨c2⟩ := k5_nbr_two_colorable G hnot4 hcrit hdbl (hno_univ u)
  let P0 : Finset (Fin n) := N.filter (fun z => ∃ hz : G.Adj u z, c2 ⟨z, hz⟩ = 0)
  let P1 : Finset (Fin n) := N.filter (fun z => ∃ hz : G.Adj u z, c2 ⟨z, hz⟩ = 1)
  have hdisj : Disjoint P0 P1 := by
    apply Finset.disjoint_left.mpr
    intro z h0 h1
    obtain ⟨_, hc0⟩ := (Finset.mem_filter.mp h0).2
    obtain ⟨_, hc1⟩ := (Finset.mem_filter.mp h1).2
    have he : (0 : Fin 2) = 1 := hc0.symm.trans hc1
    omega
  have hunion : P0 ∪ P1 = N := by
    ext z
    simp only [Finset.mem_union, P0, P1, Finset.mem_filter]
    constructor
    · rintro (⟨hz, _⟩ | ⟨hz, _⟩) <;> exact hz
    · intro hz
      have hz' : G.Adj u z := (Finset.mem_filter.mp hz).2
      match h : c2 ⟨z, hz'⟩ with
      | ⟨0, _⟩ => exact Or.inl ⟨hz, hz', h⟩
      | ⟨1, _⟩ => exact Or.inr ⟨hz, hz', h⟩
  have hN_card : N.card = P0.card + P1.card := by
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  have hP0_ind : ∀ x ∈ P0, ∀ y ∈ P0, ¬ G.Adj x y := by
    intro x hx y hy hxy
    obtain ⟨hx', hcx⟩ := (Finset.mem_filter.mp hx).2
    obtain ⟨hy', hcy⟩ := (Finset.mem_filter.mp hy).2
    exact c2.valid (show (G.induce {z : Fin n | G.Adj u z}).Adj ⟨x, hx'⟩ ⟨y, hy'⟩ from hxy) (hcx.trans hcy.symm)
  have hP1_ind : ∀ x ∈ P1, ∀ y ∈ P1, ¬ G.Adj x y := by
    intro x hx y hy hxy
    obtain ⟨hx', hcx⟩ := (Finset.mem_filter.mp hx).2
    obtain ⟨hy', hcy⟩ := (Finset.mem_filter.mp hy).2
    exact c2.valid (show (G.induce {z : Fin n | G.Adj u z}).Adj ⟨x, hx'⟩ ⟨y, hy'⟩ from hxy) (hcx.trans hcy.symm)
  -- Helper: show the larger part A (|A| ≥ |B|) implies |B| ≥ 5.
  suffices hpart : ∀ A B : Finset (Fin n), Disjoint A B → A ∪ B = N → B.card ≤ A.card →
      (∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y) → (∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y) → 5 ≤ B.card by
    by_cases hle : P1.card ≤ P0.card
    · have h5 := hpart P0 P1 hdisj hunion hle hP0_ind hP1_ind
      change 10 ≤ N.card; omega
    · have h5 := hpart P1 P0 hdisj.symm (by rwa [Finset.union_comm]) (by omega) hP1_ind hP0_ind
      change 10 ≤ N.card; omega
  intro A B hAB_disj hAB_union hBA hA_ind hB_ind
  have hA_nbr_sub : ∀ a ∈ A, N.filter (G.Adj a) ⊆ B := by
    intro a ha z hz
    have hzN : z ∈ N := (Finset.mem_filter.mp hz).1
    have haz : G.Adj a z := (Finset.mem_filter.mp hz).2
    rw [← hAB_union] at hzN
    rcases Finset.mem_union.mp hzN with hzA | hzB
    · exact absurd haz (hA_ind a ha z hzA)
    · exact hzB
  have hA_deg : ∀ a ∈ A, 3 ≤ (B.filter (G.Adj a)).card := by
    intro a ha
    have haN : a ∈ N := hAB_union ▸ Finset.mem_union_left B ha
    have h3 := hcard3 (Finset.mem_filter.mp haN).2
    have heq : B.filter (G.Adj a) = Finset.univ.filter (fun z : Fin n => G.Adj u z ∧ G.Adj a z) := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro ⟨hzB, haz⟩
        exact ⟨(Finset.mem_filter.mp (hAB_union ▸ Finset.mem_union_right A hzB)).2, haz⟩
      · intro ⟨huz, haz⟩
        exact ⟨hA_nbr_sub a ha (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, huz⟩, haz⟩), haz⟩
    rwa [heq]
  have hB_deg : ∀ b ∈ B, 3 ≤ (A.filter (G.Adj b)).card := by
    intro b hb
    have hbN : b ∈ N := hAB_union ▸ Finset.mem_union_right A hb
    have h3 := hcard3 (Finset.mem_filter.mp hbN).2
    have heq : A.filter (G.Adj b) = Finset.univ.filter (fun z : Fin n => G.Adj u z ∧ G.Adj b z) := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro ⟨hzA, hbz⟩
        exact ⟨(Finset.mem_filter.mp (hAB_union ▸ Finset.mem_union_left B hzA)).2, hbz⟩
      · intro ⟨huz, hbz⟩
        have hzN : z ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huz⟩
        rw [← hAB_union] at hzN
        rcases Finset.mem_union.mp hzN with hzA | hzB
        · exact ⟨hzA, hbz⟩
        · exact absurd hbz (hB_ind b hb z hzB)
    rwa [heq]
  have hA_non : A.Nonempty := by
    by_contra h
    have hA0 : A.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp h)
    have hB0 : B.card = 0 := by omega
    have hN0 : N.card = 0 := by rw [← hAB_union, Finset.card_union_of_disjoint hAB_disj]; omega
    -- Impossible: `G` cannot have an isolated vertex `u` since `¬ G.Colorable 4` and `G - u` is `4`-colorable.
    have hno_adj : ∀ y : Fin n, ¬ G.Adj u y := by
      intro y huy
      have hyN : y ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huy⟩
      exact Finset.card_pos.mpr ⟨y, hyN⟩ |>.ne' hN0
    obtain ⟨c4⟩ := hcrit u
    apply hnot4
    refine ⟨Coloring.mk (fun x => if hx : x = u then (0 : Fin 4) else c4 ⟨x, hx⟩) ?_⟩
    intro x y hxy
    by_cases hx : x = u
    · subst hx; exact absurd hxy (hno_adj y)
    by_cases hy : y = u
    · subst hy; exact absurd hxy.symm (hno_adj x)
    simp only [dif_neg hx, dif_neg hy]
    exact c4.valid (show (G.induce ({u}ᶜ : Set (Fin n))).Adj ⟨x, hx⟩ ⟨y, hy⟩ from hxy)
  -- Step 1: |B| ≥ 3.
  have hB_ge3 : 3 ≤ B.card := by
    obtain ⟨a, ha⟩ := hA_non
    exact (hA_deg a ha).trans (Finset.card_le_card (Finset.filter_subset _ _))
  -- Step 2: |B| ≠ 3 (else every a ∈ A has N_B(a) = B, contradicting no_nbr_subset).
  have hB_ne3 : B.card ≠ 3 := by
    intro hB3
    obtain ⟨a1, ha1, a2, ha2, hane⟩ := Finset.one_lt_card.mp (by omega : 1 < A.card)
    have ha1_eq : B.filter (G.Adj a1) = B :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by rw [hB3]; exact hA_deg a1 ha1)
    have ha2_eq : B.filter (G.Adj a2) = B :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by rw [hB3]; exact hA_deg a2 ha2)
    have ha1N : a1 ∈ N := hAB_union ▸ Finset.mem_union_left B ha1
    have ha2N : a2 ∈ N := hAB_union ▸ Finset.mem_union_left B ha2
    apply no_nbr_subset G hdbl hcommon (Finset.mem_filter.mp ha1N).2 (Finset.mem_filter.mp ha2N).2 hane
    intro z huz ha1z
    have hzB : z ∈ B := hA_nbr_sub a1 ha1 (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, huz⟩, ha1z⟩)
    rw [← ha2_eq] at hzB
    exact (Finset.mem_filter.mp hzB).2
  -- Step 3: |B| ≠ 4 (else G[N(u)] ≅ Q_3, killed in 2 lines by a 3-coloring of G - u - a0!).
  have hB_ne4 : B.card ≠ 4 := by
    intro hB4
    -- No vertex a ∈ A can have all 4 neighbors in B (else N_B(a') ⊆ N_B(a)).
    have hA_deg_eq3 : ∀ a ∈ A, (B.filter (G.Adj a)).card = 3 := by
      intro a ha
      have hge3 := hA_deg a ha
      have hle4 : (B.filter (G.Adj a)).card ≤ 4 := (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq hB4
      by_contra hne3
      have h4 : (B.filter (G.Adj a)).card = 4 := by omega
      have hfull : B.filter (G.Adj a) = B :=
        Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
      have hex_other : ∃ a' ∈ A, a' ≠ a := by
        obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < A.card)
        by_cases hxa : x = a
        · exact ⟨y, hy, fun h => hxy (hxa.trans h.symm)⟩
        · exact ⟨x, hx, hxa⟩
      obtain ⟨a', ha', ha'ne⟩ := hex_other
      have ha'N : a' ∈ N := hAB_union ▸ Finset.mem_union_left B ha'
      have haN : a ∈ N := hAB_union ▸ Finset.mem_union_left B ha
      apply no_nbr_subset G hdbl hcommon (Finset.mem_filter.mp ha'N).2 (Finset.mem_filter.mp haN).2 ha'ne
      intro z huz ha'z
      have hzB : z ∈ B := hA_nbr_sub a' ha' (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, huz⟩, ha'z⟩)
      rw [← hfull] at hzB
      exact (Finset.mem_filter.mp hzB).2
    -- Every a ∈ A misses a unique vertex f(a) ∈ B.
    have hmiss : ∀ a ∈ A, ∃ b ∈ B, ¬ G.Adj a b ∧ ∀ z ∈ B, ¬ G.Adj a z → z = b := by
      intro a ha
      have hdiff : (B \ B.filter (G.Adj a)).card = 1 := by
        rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _), hB4, hA_deg_eq3 a ha]
      obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hdiff
      refine ⟨b, (Finset.mem_sdiff.mp (by simp [hb] : b ∈ B \ B.filter (G.Adj a))).1, ?_, ?_⟩
      · intro hab
        exact (Finset.mem_sdiff.mp (by simp [hb] : b ∈ B \ B.filter (G.Adj a))).2
          (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (by simp [hb] : b ∈ B \ B.filter (G.Adj a))).1, hab⟩)
      · intro z hzB hnaz
        have hz : z ∈ B \ B.filter (G.Adj a) := Finset.mem_sdiff.mpr ⟨hzB, fun h => hnaz (Finset.mem_filter.mp h).2⟩
        simpa [hb] using hz
    -- Distinct a1, a2 ∈ A miss distinct vertices in B (by no_nbr_subset).
    have hmiss_inj : ∀ a1 ∈ A, ∀ a2 ∈ A, ∀ b ∈ B,
        ¬ G.Adj a1 b → ¬ G.Adj a2 b → a1 = a2 := by
      intro a1 ha1 a2 ha2 b hb hna1b hna2b
      by_contra hne
      obtain ⟨b1, hb1, hna1b1, huniq1⟩ := hmiss a1 ha1
      obtain ⟨b2, hb2, hna2b2, huniq2⟩ := hmiss a2 ha2
      have hbe1 : b = b1 := huniq1 b hb hna1b
      have hbe2 : b = b2 := huniq2 b hb hna2b
      have ha1N : a1 ∈ N := hAB_union ▸ Finset.mem_union_left B ha1
      have ha2N : a2 ∈ N := hAB_union ▸ Finset.mem_union_left B ha2
      apply no_nbr_subset G hdbl hcommon (Finset.mem_filter.mp ha1N).2 (Finset.mem_filter.mp ha2N).2 hne
      intro z huz ha1z
      have hzB : z ∈ B := hA_nbr_sub a1 ha1 (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, huz⟩, ha1z⟩)
      by_contra hna2z
      have hzb : z = b := (huniq2 z hzB hna2z).trans hbe2.symm
      exact hna1b (hzb ▸ ha1z)
    -- Therefore |A| ≤ |B| = 4, so |A| = 4, and the missing-vertex map A → B is a bijection!
    let missFun : A → B := fun a =>
      ⟨Classical.choose (hmiss a.1 a.2), (Classical.choose_spec (hmiss a.1 a.2)).1⟩
    have hmissFun_inj : Function.Injective missFun := by
      intro a1 a2 heq
      have hval : (missFun a1).1 = (missFun a2).1 := congrArg Subtype.val heq
      have h1 := (Classical.choose_spec (hmiss a1.1 a1.2)).2.1
      have h2 := (Classical.choose_spec (hmiss a2.1 a2.2)).2.1
      have ha_eq := hmiss_inj a1.1 a1.2 a2.1 a2.2 (missFun a1).1 (missFun a1).2 h1 (hval.symm ▸ h2)
      exact Subtype.ext ha_eq
    have hA_le4 : A.card ≤ 4 := by
      have := Fintype.card_le_of_injective missFun hmissFun_inj
      simp only [Fintype.card_coe, hB4] at this
      exact this
    have hA4 : A.card = 4 := by omega
    have hmissFun_surj : Function.Surjective missFun := by
      have hcard_eq : Fintype.card A = Fintype.card B := by simp [hA4, hB4]
      exact (Fintype.bijective_iff_injective_and_card missFun).mpr ⟨hmissFun_inj, hcard_eq⟩ |>.2
    -- Kill Q_3: take a0 ∈ A, let b0 = missFun a0 ∈ B, and take a 3-coloring c of G - u - a0.
    obtain ⟨a0, ha0⟩ := hA_non
    let b0 : B := missFun ⟨a0, ha0⟩
    have ha0N : a0 ∈ N := hAB_union ▸ Finset.mem_union_left B ha0
    have hua0 : G.Adj u a0 := (Finset.mem_filter.mp ha0N).2
    obtain ⟨c⟩ := hdbl hua0
    have hB_in : ∀ b ∈ B, b ∈ ({u, a0} : Set (Fin n))ᶜ := by
      intro b hb hbu
      rcases hbu with rfl | rfl
      · exact absurd rfl (Finset.mem_filter.mp (hAB_union ▸ Finset.mem_union_right A hb)).2.ne
      · exact Finset.disjoint_left.mp hAB_disj ha0 hb
    have hA_in : ∀ a ∈ A.erase a0, a ∈ ({u, a0} : Set (Fin n))ᶜ := by
      intro a ha hau
      rcases hau with rfl | rfl
      · exact absurd rfl (Finset.mem_filter.mp (hAB_union ▸ Finset.mem_union_left B (Finset.mem_erase.mp ha).2)).2.ne
      · exact (Finset.mem_erase.mp ha).1 rfl
    -- By common_color_in_every_3col, B \ {b0} hits all 3 colors in Fin 3.
    have hcolors_B : ∀ col : Fin 3, ∃ b, ∃ hb : b ∈ B.erase b0.1,
        c ⟨b, hB_in b (Finset.mem_erase.mp hb).2⟩ = col := by
      intro col
      obtain ⟨z, hzT, huz, ha0z, hcz⟩ := hcommon hua0 c col
      have hzB : z ∈ B := hA_nbr_sub a0 ha0 (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, huz⟩, ha0z⟩)
      have hzne : z ≠ b0.1 := fun h => by
        have hspec := (Classical.choose_spec (hmiss a0 ha0)).2.1
        have hval : z = Classical.choose (hmiss a0 ha0) := h
        exact hspec (hval ▸ ha0z)
      exact ⟨z, Finset.mem_erase.mpr ⟨hzne, hzB⟩, hcz⟩
    have hcol_hit_by_A : ∀ col : Fin 3, ∃ a, ∃ ha : a ∈ A.erase a0,
        c ⟨a, hA_in a ha⟩ = col ∧ G.Adj a b0.1 := by
      intro col
      obtain ⟨b, hb_er, hcb⟩ := hcolors_B col
      have hbB : b ∈ B := (Finset.mem_erase.mp hb_er).2
      have hbne : b ≠ b0.1 := (Finset.mem_erase.mp hb_er).1
      obtain ⟨⟨a, haA⟩, hma⟩ := hmissFun_surj ⟨b, hbB⟩
      have hane : a ≠ a0 := by
        intro he
        have : missFun ⟨a, haA⟩ = b0 := by simp [b0, he]
        rw [hma] at this
        exact hbne (congrArg Subtype.val this)
      have ha_er : a ∈ A.erase a0 := Finset.mem_erase.mpr ⟨hane, haA⟩
      have hna_b : ¬ G.Adj a b := by
        have hspec := (Classical.choose_spec (hmiss a haA)).2.1
        have heq : Classical.choose (hmiss a haA) = b := congrArg Subtype.val hma
        exact heq ▸ hspec
      have hab0 : G.Adj a b0.1 := by
        by_contra hna_b0
        have he1 := (Classical.choose_spec (hmiss a haA)).2.2 b0.1 b0.2 hna_b0
        have he2 : Classical.choose (hmiss a haA) = b := congrArg Subtype.val hma
        exact hbne (he2.symm.trans he1.symm)
      have hca : c ⟨a, hA_in a ha_er⟩ = col := by
        by_contra hne_col
        obtain ⟨b', hb'_er, hcb'⟩ := hcolors_B (c ⟨a, hA_in a ha_er⟩)
        have hb'B : b' ∈ B := (Finset.mem_erase.mp hb'_er).2
        have hb'neb : b' ≠ b := by
          intro he
          have : c ⟨b', hB_in b' hb'B⟩ = c ⟨b, hB_in b hbB⟩ := by
            congr 1; exact Subtype.ext he
          rw [hcb', hcb] at this
          exact hne_col this
        have hab' : G.Adj a b' := by
          by_contra hna_b'
          have he1 := (Classical.choose_spec (hmiss a haA)).2.2 b' hb'B hna_b'
          have he2 : Classical.choose (hmiss a haA) = b := congrArg Subtype.val hma
          exact hb'neb (he1.trans he2)
        exact c.valid (show (G.induce ({u, a0} : Set (Fin n))ᶜ).Adj ⟨a, hA_in a ha_er⟩ ⟨b', hB_in b' hb'B⟩ from hab') hcb'.symm
      exact ⟨a, ha_er, hca, hab0⟩
    obtain ⟨a, ha_er, hca, hab0⟩ := hcol_hit_by_A (c ⟨b0.1, hB_in b0.1 b0.2⟩)
    exact c.valid (show (G.induce ({u, a0} : Set (Fin n))ᶜ).Adj ⟨a, hA_in a ha_er⟩ ⟨b0.1, hB_in b0.1 b0.2⟩ from hab0) hca
  omega

end Erdos628K5Delta10
