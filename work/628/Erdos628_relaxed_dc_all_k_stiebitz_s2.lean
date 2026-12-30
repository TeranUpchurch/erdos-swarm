import Mathlib

/-!
# Erdős Problem #628 — the relaxed Double-Critical Conjecture for ALL `k`
# (Stiebitz's relaxed Erdős–Lovász Tihany theorem, case `s = 2`, ALL `t`)

**Main theorem (`relaxed_dc`, ALL `n`, ALL `t ≥ 2`)**: every graph `G` with `¬ G.Colorable t`
(`χ(G) ≥ t + 1`) and no `K_{t+1}` has an edge `xy` such that `G − x − y` contains a nonempty
subgraph of minimum degree `≥ t − 1`, i.e. `col(G − x − y) ≥ t`.

This is the case `s = 2` of Stiebitz's relaxation of the Erdős–Lovász Tihany conjecture
(J. Graph Theory 85 (2017), Theorem 1.6 of Song's survey): for `χ(G) = s + t − 1 > ω(G)` there are
disjoint `G₁, G₂` with `χ(G₁) ≥ s, col(G₂) ≥ t` or `col(G₁) ≥ s, χ(G₂) ≥ t`. For `s = 2` both
alternatives say "an edge disjoint from a subgraph of colouring number `≥ t`"
(`relaxed_tihany_2_t`). In particular every non-complete double-critical-type obstruction is
ruled out in the colouring-number sense, for every `k`.

**General reduction (`stiebitz_form_of_nice_pair`, ALL `(s, t)`)**: if `χ(G) ≥ s + t − 1`, then
two disjoint subgraphs of minimum degree `≥ s − 1` and `≥ t − 1` already give Stiebitz's mixed
conclusion (one side has the chromatic bound, the other the colouring-number bound).

Proof of `relaxed_dc` (self-contained; independent of the original paper). Pass to a
vertex-critical `T` (`δ(T) ≥ t`) and assume every edge `xy` leaves `G − x − y` `(t − 2)`-degenerate.
* If `δ(T) ≥ t + 1`, deleting any edge's ends leaves minimum degree `≥ t − 1`: contradiction.
  So some `w` has exactly `t` neighbours.
* For a maximal independent `I ⊆ T`, `T \ I` is not `(t − 1)`-colourable, hence (degeneracy)
  contains a subgraph `L` of minimum degree `≥ t − 1`; every `b ∈ T \ I` has a neighbour `a ∈ I`,
  and `G − a − b` is degenerate, so `b ∈ L`: thus `T \ I` itself has minimum degree `≥ t − 1`.
* If `w` had two non-adjacent neighbours `u, v`, a maximal independent `I ⊇ {u, v}` leaves `w`
  with `≤ t − 2` neighbours in `T \ I`: contradiction. So `N[w] = K_{t+1}`.

Pure math, standard Lean 4 axioms only.
-/

open SimpleGraph Finset
open scoped Classical

namespace Erdos628RelaxedDC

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

/-! ## The relaxed Double-Critical Conjecture -/

/-- **Relaxed Double-Critical Conjecture, ALL `k = t + 1`** (Stiebitz's relaxed Tihany theorem,
`s = 2`): a graph with `χ ≥ t + 1` and no `K_{t+1}` has an edge `xy` such that `G − x − y` has a
nonempty subgraph of minimum degree `≥ t − 1`. -/
theorem relaxed_dc {t : ℕ} (ht : 2 ≤ t) (G : SimpleGraph (Fin n)) (hnot : ¬ G.Colorable t)
    (hcf : G.CliqueFree (t + 1)) :
    ∃ x y, G.Adj x y ∧ ∃ B : Finset (Fin n), x ∉ B ∧ y ∉ B ∧ Nice G (t - 1) B := by
  by_contra hno
  push Not at hno
  have hno' : ∀ x y, G.Adj x y → ∀ B : Finset (Fin n), B.Nonempty → x ∉ B → y ∉ B →
      ∃ b ∈ B, (B.filter (G.Adj b)).card < t - 1 := by
    intro x y hxy B hBne hx hy
    by_contra h
    push Not at h
    exact hno x y hxy B hx hy ⟨hBne, h⟩
  have hnot' : ¬ ColN G Finset.univ t := fun h => hnot (colorable_of_colN_univ G h)
  obtain ⟨T, -, hT, hmin⟩ := exists_critical hnot'
  -- minimum degree `≥ t` in the critical set
  have hdeg : ∀ v ∈ T, t ≤ (T.filter (G.Adj v)).card := by
    intro v hv
    by_contra hlt
    push Not at hlt
    refine hT (colN_extend hv (hmin v hv) (lt_of_le_of_lt ?_ hlt))
    exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset v T))
  -- removing an independent set leaves a non-`(t − 1)`-colourable set
  have hA : ∀ I ⊆ T, (∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b) → ¬ ColN G (T \ I) (t - 1) := by
    intro I _ hI hc
    obtain ⟨c, hcb, hcp⟩ := hc
    refine hT ⟨fun v => if v ∈ I then t - 1 else c v, ?_, ?_⟩
    · intro v hv
      by_cases h : v ∈ I
      · simp only [h, if_true]; omega
      · simp only [h, if_false]
        have := hcb v (Finset.mem_sdiff.mpr ⟨hv, h⟩); omega
    · intro a ha b hb hab
      by_cases haI : a ∈ I <;> by_cases hbI : b ∈ I
      · exact absurd hab (hI a haI b hbI)
      · simp only [haI, hbI, if_true, if_false]
        have := hcb b (Finset.mem_sdiff.mpr ⟨hb, hbI⟩); omega
      · simp only [haI, hbI, if_true, if_false]
        have := hcb a (Finset.mem_sdiff.mpr ⟨ha, haI⟩); omega
      · simp only [haI, hbI, if_false]
        exact hcp a (Finset.mem_sdiff.mpr ⟨ha, haI⟩) b (Finset.mem_sdiff.mpr ⟨hb, hbI⟩) hab
  -- a vertex of degree exactly `t`
  obtain ⟨w, hwT, hwd⟩ : ∃ w ∈ T, (T.filter (G.Adj w)).card = t := by
    by_contra hlow
    push Not at hlow
    have hhi : ∀ v ∈ T, t + 1 ≤ (T.filter (G.Adj v)).card := fun v hv => by
      have := hdeg v hv; have := hlow v hv; omega
    obtain ⟨x, hx⟩ : T.Nonempty := by
      rcases T.eq_empty_or_nonempty with h | h
      · exact absurd ⟨fun _ => 0, fun v hv => absurd (h ▸ hv) (Finset.notMem_empty v),
          fun a ha => absurd (h ▸ ha) (Finset.notMem_empty a)⟩ hT
      · exact h
    obtain ⟨y, hy⟩ : (T.filter (G.Adj x)).Nonempty :=
      Finset.card_pos.mp (by have := hhi x hx; omega)
    have hyT := (Finset.mem_filter.mp hy).1
    have hxy := (Finset.mem_filter.mp hy).2
    set B := (T.erase x).erase y with hB
    have hdB : ∀ b ∈ B, t - 1 ≤ (B.filter (G.Adj b)).card := by
      intro b hb
      have hbT : b ∈ T := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hb)
      have hsub : T.filter (G.Adj b) ⊆ B.filter (G.Adj b) ∪ {x, y} := by
        intro z hz
        obtain ⟨hzT, hbz⟩ := Finset.mem_filter.mp hz
        by_cases hzx : z = x
        · exact Finset.mem_union_right _ (by simp [hzx])
        by_cases hzy : z = y
        · exact Finset.mem_union_right _ (by simp [hzy])
        exact Finset.mem_union_left _ (Finset.mem_filter.mpr
          ⟨Finset.mem_erase.mpr ⟨hzy, Finset.mem_erase.mpr ⟨hzx, hzT⟩⟩, hbz⟩)
      have h1 := Finset.card_le_card hsub
      have h2 := Finset.card_union_le (B.filter (G.Adj b)) ({x, y} : Finset (Fin n))
      have h3 : ({x, y} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
      have := hhi b hbT
      omega
    have hBne : B.Nonempty := by
      have hsub : insert x (T.filter (G.Adj x)) ⊆ T := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact hx
        · exact (Finset.mem_filter.mp hz).1
      have hxn : x ∉ T.filter (G.Adj x) := fun h => G.irrefl (Finset.mem_filter.mp h).2
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hxn] at h1
      have hyx : y ∈ T.erase x := Finset.mem_erase.mpr ⟨hxy.ne.symm, hyT⟩
      have h2 : B.card + 1 = (T.erase x).card := Finset.card_erase_add_one hyx
      have h3 : (T.erase x).card + 1 = T.card := Finset.card_erase_add_one hx
      have := hhi x hx
      rw [← Finset.card_pos]
      omega
    obtain ⟨b, hb, hbd⟩ := hno' x y hxy B hBne (by simp [hB]) (by simp [hB])
    have := hdB b hb
    omega
  -- the neighbourhood of `w` is a clique
  set N := T.filter (G.Adj w) with hN
  have hcl : ∀ u ∈ N, ∀ v ∈ N, u ≠ v → G.Adj u v := by
    intro u hu v hv huv
    by_contra hnuv
    have huT := (Finset.mem_filter.mp hu).1
    have hvT := (Finset.mem_filter.mp hv).1
    set F := T.powerset.filter
      (fun I => u ∈ I ∧ v ∈ I ∧ ∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b) with hF
    have hFne : F.Nonempty := by
      refine ⟨{u, v}, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, by simp, by simp, ?_⟩⟩
      · intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact huT
        · exact hvT
      · intro a ha b hb hab
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact G.irrefl hab
        · exact hnuv hab
        · exact hnuv hab.symm
        · exact G.irrefl hab
    obtain ⟨I, hIF, hImax⟩ := Finset.exists_max_image F Finset.card hFne
    obtain ⟨hIT', huI, hvI, hIind⟩ := Finset.mem_filter.mp hIF
    have hIT := Finset.mem_powerset.mp hIT'
    have hmaxI : ∀ z ∈ T, z ∉ I → ∃ a ∈ I, G.Adj z a := by
      intro z hzT hzI
      by_contra hz
      push Not at hz
      have hmem : insert z I ∈ F := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hzT hIT),
          Finset.mem_insert_of_mem huI, Finset.mem_insert_of_mem hvI, ?_⟩
        intro a ha b hb hab
        rcases Finset.mem_insert.mp ha with rfl | ha' <;>
          rcases Finset.mem_insert.mp hb with rfl | hb'
        · exact G.irrefl hab
        · exact hz b hb' hab
        · exact hz a ha' hab.symm
        · exact hIind a ha' b hb' hab
      have := hImax _ hmem
      rw [Finset.card_insert_of_notMem hzI] at this
      omega
    obtain ⟨L, hLsub, hLne, hLd⟩ := nice_of_not_colN G (t - 1) (T \ I) (hA I hIT hIind)
    have hall : ∀ b ∈ T \ I, b ∈ L := by
      intro b hb
      by_contra hbL
      obtain ⟨a, haI, hba⟩ := hmaxI b (Finset.mem_sdiff.mp hb).1 (Finset.mem_sdiff.mp hb).2
      obtain ⟨z, hz, hzd⟩ := hno' b a hba L hLne hbL
        (fun haL => (Finset.mem_sdiff.mp (hLsub haL)).2 haI)
      have := hLd z hz
      omega
    have hwI : w ∉ I := fun h => hIind w h u huI (Finset.mem_filter.mp hu).2
    have hd := hLd w (hall w (Finset.mem_sdiff.mpr ⟨hwT, hwI⟩))
    have hsub : L.filter (G.Adj w) ⊆ (N.erase u).erase v := by
      intro z hz
      obtain ⟨hzL, hwz⟩ := Finset.mem_filter.mp hz
      obtain ⟨hzT, hzI⟩ := Finset.mem_sdiff.mp (hLsub hzL)
      refine Finset.mem_erase.mpr ⟨fun h => hzI (h ▸ hvI), Finset.mem_erase.mpr
        ⟨fun h => hzI (h ▸ huI), Finset.mem_filter.mpr ⟨hzT, hwz⟩⟩⟩
    have h1 := Finset.card_le_card hsub
    have hvu : v ∈ N.erase u := Finset.mem_erase.mpr ⟨huv.symm, hv⟩
    have h2 := Finset.card_erase_add_one hvu
    have h3 := Finset.card_erase_add_one hu
    omega
  -- `N[w]` is a `(t + 1)`-clique
  have hwN : w ∉ N := fun h => G.irrefl (Finset.mem_filter.mp h).2
  apply hcf (insert w N)
  refine ⟨?_, by rw [Finset.card_insert_of_notMem hwN, hwd]⟩
  intro a ha b hb hab
  simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at ha hb
  rcases ha with rfl | ha <;> rcases hb with rfl | hb
  · exact absurd rfl hab
  · exact (Finset.mem_filter.mp hb).2
  · exact ((Finset.mem_filter.mp ha).2).symm
  · exact hcl a ha b hb hab

/-- **Stiebitz's relaxed Erdős–Lovász Tihany theorem for `s = 2`, ALL `t ≥ 2`**: with
`χ(G) ≥ t + 1 > ω(G)` there are disjoint `A, B` with `χ(G[A]) ≥ 2` (an edge) and `col(G[B]) ≥ t`
(a nonempty subgraph of minimum degree `≥ t − 1`). -/
theorem relaxed_tihany_2_t {t : ℕ} (ht : 2 ≤ t) (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable t) (hcf : G.CliqueFree (t + 1)) :
    ∃ A B : Finset (Fin n), Disjoint A B ∧ ¬ (G.induce (A : Set (Fin n))).Colorable 1 ∧
      Nice G (t - 1) B := by
  obtain ⟨x, y, hxy, B, hxB, hyB, hB⟩ := relaxed_dc ht G hnot hcf
  refine ⟨{x, y}, B, ?_, ?_, hB⟩
  · rw [Finset.disjoint_left]
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact hxB
    · exact hyB
  · rintro ⟨C⟩
    have hx : x ∈ (({x, y} : Finset (Fin n)) : Set (Fin n)) := by simp
    have hy : y ∈ (({x, y} : Finset (Fin n)) : Set (Fin n)) := by simp
    exact C.valid (show (G.induce _).Adj ⟨x, hx⟩ ⟨y, hy⟩ from hxy)
      (Subsingleton.elim (C ⟨x, hx⟩) (C ⟨y, hy⟩))

end Erdos628RelaxedDC
