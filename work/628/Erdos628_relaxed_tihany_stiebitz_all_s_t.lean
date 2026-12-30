import Mathlib

/-!
# Erdős Problem #628 — Stiebitz's relaxed Erdős–Lovász Tihany theorem, ALL `(s, t)`

**Main theorem (`relaxed_tihany`, ALL `n`, ALL `s, t ≥ 2`)** (Stiebitz, J. Graph Theory 85 (2017)):
if `χ(G) ≥ s + t − 1 > ω(G)`, then `G` has disjoint vertex sets `A, B` with
* `χ(G[A]) ≥ s` and `col(G[B]) ≥ t` (a nonempty `L ⊆ B` with `δ(G[L]) ≥ t − 1`), or
* `col(G[A]) ≥ s` and `χ(G[B]) ≥ t`.

This settles the relaxed conjecture for every graph and every `(s, t)`. Files #105–#108 had only
`s ≤ 3`, `col > χ`, or claw-free graphs.

Proof (Stiebitz 2017, Section 2; no other results used). Let `W` be an `(s + t − 1)`-critical set,
`s ≤ t`, and suppose no such pair exists. A pair `(A, T)` is *feasible* if `G[A]` is
`s`-critical, `T ⊆ W \ A`, some `x ∈ A` (the set `S(A, T)`) has no neighbour in
`R = (W \ A) \ T`, and `R` can be added to `T` one vertex at a time, each vertex having at most
`t − 2` earlier neighbours (`GoodExt`). Among feasible pairs take an *optimal* one: `|A|`
minimal, then `e(A)` maximal, then `|T|` minimal, then `|S(A, T)|` minimal.
* Claim 1: `T + x` is not `(t − 1)`-colourable for `x ∈ S`. Every `x ∈ S` has a neighbour
  `v ∈ S` with `d_A(v) = s − 1`.
* Claim 2: for `y ∈ T` with `d_T(y) ≤ t − 2`, we have `xy ∈ E`, `d_T(y) = t − 2`, and
  `(T + x) − z` is `(t − 1)`-colourable for `z ∈ {y} ∪ N_T(y)`.
* Claim 3: for such `z`, swapping `x ↔ z` gives an optimal pair, and `d_A(z) = s`.
* Claim 4: `{x, y} ∪ N_T(y)` is a clique, so `ω ≥ t ≥ s`. Then `G[A] = K_s`, and
  `A ∪ {y} ∪ N_T(y)` is a `K_{s+t−1}`.

Pure math, standard Lean 4 axioms only.
-/

open SimpleGraph Finset
open scoped Classical

namespace Erdos628RelaxedTihanyAll

variable {n : ℕ}

/-! ## Basic notions -/

/-- Degree of `v` into `S`. -/
noncomputable def dg (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (v : Fin n) : ℕ :=
  (S.filter (G.Adj v)).card

/-- Every vertex of `S` has `≥ f` neighbours in `S`. -/
def Nice (G : SimpleGraph (Fin n)) (f : ℕ) (S : Finset (Fin n)) : Prop :=
  ∀ v ∈ S, f ≤ dg G S v

/-- `G[S]` is `f`-degenerate. -/
def Meager (G : SimpleGraph (Fin n)) (f : ℕ) (S : Finset (Fin n)) : Prop :=
  ∀ Y ⊆ S, Y.Nonempty → ∃ v ∈ Y, dg G Y v ≤ f

/-- Twice the number of edges of `G[S]`. -/
noncomputable def SD (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : ℕ := ∑ v ∈ S, dg G S v

/-- `G[S]` has a proper colouring with colours `< k`. -/
def ColN (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (k : ℕ) : Prop :=
  ∃ c : Fin n → ℕ, (∀ v ∈ S, c v < k) ∧ ∀ a ∈ S, ∀ b ∈ S, G.Adj a b → c a ≠ c b

/-- `G[A]` is `(k + 1)`-critical (vertex-critical, not `k`-colourable). -/
def Crit (G : SimpleGraph (Fin n)) (k : ℕ) (A : Finset (Fin n)) : Prop :=
  ¬ ColN G A k ∧ ∀ v ∈ A, ColN G (A.erase v) k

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

lemma dg_insert_of_not_adj {S : Finset (Fin n)} {x y : Fin n} (h : ¬ G.Adj y x) :
    dg G (insert x S) y = dg G S y := by
  by_cases hx : x ∈ S
  · rw [Finset.insert_eq_of_mem hx]
  · rw [dg_insert_other hx, if_neg h, add_zero]

lemma dg_erase_self (S : Finset (Fin n)) (y : Fin n) : dg G (S.erase y) y = dg G S y := by
  unfold dg
  rw [Finset.filter_erase, Finset.erase_eq_of_notMem (fun h => G.irrefl (Finset.mem_filter.mp h).2)]

lemma dg_erase_add {S : Finset (Fin n)} {x : Fin n} (hx : x ∈ S) (v : Fin n) :
    dg G S v = dg G (S.erase x) v + if G.Adj v x then 1 else 0 := by
  have := dg_insert_other (G := G) (S := S.erase x) (Finset.notMem_erase x S) v
  rwa [Finset.insert_erase hx] at this

lemma dg_union_of_disjoint {X Y : Finset (Fin n)} (h : Disjoint X Y) (v : Fin n) :
    dg G (X ∪ Y) v = dg G X v + dg G Y v := by
  unfold dg
  rw [Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter h)]

lemma dg_eq_zero {S : Finset (Fin n)} {v : Fin n} (h : dg G S v = 0) : ∀ u ∈ S, ¬ G.Adj v u := by
  intro u hu hadj
  unfold dg at h
  rw [Finset.card_eq_zero] at h
  have : u ∈ S.filter (G.Adj v) := Finset.mem_filter.mpr ⟨hu, hadj⟩
  rw [h] at this
  exact Finset.notMem_empty u this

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

lemma meager_mono {f : ℕ} {S T : Finset (Fin n)} (h : Meager G f S) (hTS : T ⊆ S) :
    Meager G f T := fun Y hY hYne => h Y (hY.trans hTS) hYne

lemma nice_of_not_meager {f : ℕ} {Y : Finset (Fin n)} (h : ¬ Meager G f Y) :
    ∃ L ⊆ Y, L.Nonempty ∧ Nice G (f + 1) L := by
  unfold Meager at h
  push Not at h
  obtain ⟨L, hLY, hLne, hL⟩ := h
  exact ⟨L, hLY, hLne, fun v hv => hL v hv⟩

/-! ## Colourings -/

lemma colN_empty (k : ℕ) : ColN G ∅ k := ⟨fun _ => 0, by simp, by simp⟩

lemma colN_mono {X Y : Finset (Fin n)} {k : ℕ} (h : ColN G X k) (hY : Y ⊆ X) : ColN G Y k := by
  obtain ⟨c, hc, hp⟩ := h
  exact ⟨c, fun v hv => hc v (hY hv), fun a ha b hb => hp a (hY ha) b (hY hb)⟩

lemma colN_le {X : Finset (Fin n)} {k k' : ℕ} (h : ColN G X k) (hk : k ≤ k') : ColN G X k' := by
  obtain ⟨c, hc, hp⟩ := h
  exact ⟨c, fun v hv => lt_of_lt_of_le (hc v hv) hk, hp⟩

lemma colN_union {X Y : Finset (Fin n)} {a b : ℕ} (hX : ColN G X a) (hY : ColN G Y b) :
    ColN G (X ∪ Y) (a + b) := by
  obtain ⟨c1, hc1, hp1⟩ := hX
  obtain ⟨c2, hc2, hp2⟩ := hY
  refine ⟨fun v => if v ∈ Y then a + c2 v else c1 v, ?_, ?_⟩
  · intro v hv
    by_cases h : v ∈ Y
    · simp only [h, if_true]; have := hc2 v h; omega
    · simp only [h, if_false]
      have := hc1 v ((Finset.mem_union.mp hv).resolve_right h); omega
  · intro x hx y hy hxy
    by_cases h1 : x ∈ Y <;> by_cases h2 : y ∈ Y
    · simp only [h1, h2, if_true]; have := hp2 x h1 y h2 hxy; omega
    · simp only [h1, h2, if_true, if_false]
      have := hc1 y ((Finset.mem_union.mp hy).resolve_right h2); omega
    · simp only [h1, h2, if_true, if_false]
      have := hc1 x ((Finset.mem_union.mp hx).resolve_right h1); omega
    · simp only [h1, h2, if_false]
      exact hp1 x ((Finset.mem_union.mp hx).resolve_right h1) y
        ((Finset.mem_union.mp hy).resolve_right h2) hxy

/-- Greedy step: a vertex with `< k` neighbours in a `k`-coloured set can be coloured. -/
lemma colN_insert {X : Finset (Fin n)} {k : ℕ} {v : Fin n} (h : ColN G X k) (hd : dg G X v < k) :
    ColN G (insert v X) k := by
  obtain ⟨c, hc, hp⟩ := h
  have hcard : ((X.filter (G.Adj v)).image c).card < (Finset.range k).card := by
    rw [Finset.card_range]; exact lt_of_le_of_lt Finset.card_image_le hd
  obtain ⟨j, hj, hjn⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  rw [Finset.mem_range] at hj
  refine ⟨Function.update c v j, ?_, ?_⟩
  · intro u hu
    by_cases huv : u = v
    · rw [huv, Function.update_self]; exact hj
    · rw [Function.update_of_ne huv]; exact hc u ((Finset.mem_insert.mp hu).resolve_left huv)
  · intro a ha b hb hab
    by_cases hav : a = v <;> by_cases hbv : b = v
    · rw [hav, hbv] at hab; exact absurd hab (G.irrefl)
    · have hbX : b ∈ X := (Finset.mem_insert.mp hb).resolve_left hbv
      rw [hav, Function.update_self, Function.update_of_ne hbv]
      intro e; apply hjn; rw [e]
      exact Finset.mem_image_of_mem c (Finset.mem_filter.mpr ⟨hbX, hav ▸ hab⟩)
    · have haX : a ∈ X := (Finset.mem_insert.mp ha).resolve_left hav
      rw [hbv, Function.update_self, Function.update_of_ne hav]
      intro e; apply hjn; rw [← e]
      exact Finset.mem_image_of_mem c (Finset.mem_filter.mpr ⟨haX, (hbv ▸ hab).symm⟩)
    · rw [Function.update_of_ne hav, Function.update_of_ne hbv]
      exact hp a ((Finset.mem_insert.mp ha).resolve_left hav) b
        ((Finset.mem_insert.mp hb).resolve_left hbv) hab

/-- Greedy extension along a degenerate ordering relative to `T`. -/
lemma colN_extend {k : ℕ} {T : Finset (Fin n)} (hT : ColN G T k) :
    ∀ (m : ℕ) (R : Finset (Fin n)), R.card = m →
      (∀ Y ⊆ R, Y.Nonempty → ∃ y ∈ Y, dg G (T ∪ Y) y < k) → ColN G (T ∪ R) k := by
  intro m
  induction m with
  | zero =>
    intro R hR _
    rw [Finset.card_eq_zero.mp hR, Finset.union_empty]; exact hT
  | succ m ih =>
    intro R hR hgood
    have hne : R.Nonempty := by rw [← Finset.card_pos, hR]; omega
    obtain ⟨y, hyR, hy⟩ := hgood R (subset_refl _) hne
    have h1 := ih (R.erase y) (by rw [Finset.card_erase_of_mem hyR, hR]; rfl)
      (fun Y hY hYne => hgood Y (hY.trans (Finset.erase_subset _ _)) hYne)
    have h2 := colN_insert (v := y) h1 (lt_of_le_of_lt
      (dg_mono (Finset.union_subset_union (subset_refl _) (Finset.erase_subset _ _)) y) hy)
    have heq : insert y (T ∪ R.erase y) = T ∪ R := by
      ext u
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_erase]
      constructor
      · rintro (rfl | hu | ⟨_, hu⟩)
        · exact Or.inr hyR
        · exact Or.inl hu
        · exact Or.inr hu
      · rintro (hu | hu)
        · exact Or.inr (Or.inl hu)
        · by_cases h : u = y
          · exact Or.inl h
          · exact Or.inr (Or.inr ⟨h, hu⟩)
    rwa [heq] at h2

lemma colN_of_meager {f : ℕ} {X : Finset (Fin n)} (h : Meager G f X) : ColN G X (f + 1) := by
  have := colN_extend (G := G) (colN_empty (f + 1)) X.card X rfl (fun Y hY hYne => by
    obtain ⟨y, hy, hd⟩ := h Y hY hYne
    exact ⟨y, hy, by rw [Finset.empty_union]; omega⟩)
  rwa [Finset.empty_union] at this

lemma exists_crit {U : Finset (Fin n)} {k : ℕ} (hU : ¬ ColN G U k) : ∃ W ⊆ U, Crit G k W := by
  obtain ⟨W, hWF, hmin⟩ := Finset.exists_min_image (U.powerset.filter (fun W => ¬ ColN G W k))
    Finset.card ⟨U, Finset.mem_filter.mpr ⟨Finset.mem_powerset_self U, hU⟩⟩
  obtain ⟨hWU, hW⟩ := Finset.mem_filter.mp hWF
  refine ⟨W, Finset.mem_powerset.mp hWU, hW, fun v hv => ?_⟩
  by_contra hc
  have := hmin _ (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
    ((Finset.erase_subset v W).trans (Finset.mem_powerset.mp hWU)), hc⟩)
  rw [Finset.card_erase_of_mem hv] at this
  have : 0 < W.card := Finset.card_pos.mpr ⟨v, hv⟩
  omega

lemma crit_deg {k : ℕ} {A : Finset (Fin n)} (h : Crit G k A) {v : Fin n} (hv : v ∈ A) :
    k ≤ dg G A v := by
  by_contra hlt
  push Not at hlt
  apply h.1
  have := colN_insert (v := v) (h.2 v hv) (by rw [dg_erase_self]; exact hlt)
  rwa [Finset.insert_erase hv] at this

lemma crit_nonempty {k : ℕ} {A : Finset (Fin n)} (h : Crit G k A) : A.Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  rintro rfl
  exact h.1 (colN_empty k)

lemma crit_card {k : ℕ} {A : Finset (Fin n)} (h : Crit G k A) : k + 1 ≤ A.card := by
  obtain ⟨v, hv⟩ := crit_nonempty h
  have h1 := crit_deg h hv
  have h2 : dg G A v ≤ (A.erase v).card := by rw [← dg_erase_self]; exact dg_le_card _ _
  rw [Finset.card_erase_of_mem hv] at h2
  have : 0 < A.card := Finset.card_pos.mpr ⟨v, hv⟩
  omega

lemma clique_not_colN {Q : Finset (Fin n)} {k : ℕ} (hQ : ∀ a ∈ Q, ∀ b ∈ Q, a ≠ b → G.Adj a b)
    (hk : k < Q.card) : ¬ ColN G Q k := by
  rintro ⟨c, hc, hp⟩
  have : Q.card ≤ (Finset.range k).card := Finset.card_le_card_of_injOn c
    (fun v hv => Finset.mem_coe.mpr (Finset.mem_range.mpr (hc v hv)))
    (fun a ha b hb e => by
      by_contra hne
      exact hp a ha b hb (hQ a ha b hb hne) e)
  rw [Finset.card_range] at this
  omega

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

/-! ## Good extensions -/

/-- `R` can be added to `T` one vertex at a time, each with `≤ t − 2` earlier neighbours. -/
def GoodExt (G : SimpleGraph (Fin n)) (t : ℕ) (T R : Finset (Fin n)) : Prop :=
  ∀ Y ⊆ R, Y.Nonempty → ∃ y ∈ Y, dg G (T ∪ Y) y ≤ t - 2

lemma goodExt_colN {t : ℕ} (ht : 2 ≤ t) {T R : Finset (Fin n)} (hT : ColN G T (t - 1))
    (hg : GoodExt G t T R) : ColN G (T ∪ R) (t - 1) :=
  colN_extend hT R.card R rfl (fun Y hY hYne => by
    obtain ⟨y, hy, hd⟩ := hg Y hY hYne
    exact ⟨y, hy, by omega⟩)

lemma goodExt_single {t : ℕ} {T R : Finset (Fin n)} (hg : GoodExt G t T R) {b : Fin n}
    (hb : b ∈ R) : dg G T b ≤ t - 2 := by
  obtain ⟨y, hy, hd⟩ := hg {b} (Finset.singleton_subset_iff.mpr hb) (Finset.singleton_nonempty b)
  rw [Finset.mem_singleton.mp hy] at hd
  exact (dg_mono Finset.subset_union_left b).trans hd

lemma goodExt_insert {t : ℕ} {T R : Finset (Fin n)} (hg : GoodExt G t T R) {x : Fin n}
    (hx : ∀ b ∈ R, ¬ G.Adj b x) : GoodExt G t (insert x T) R := by
  intro Y hY hYne
  obtain ⟨y, hy, hd⟩ := hg Y hY hYne
  refine ⟨y, hy, ?_⟩
  rw [Finset.insert_union, dg_insert_of_not_adj (hx y (hY hy))]
  exact hd

lemma goodExt_sub {t : ℕ} {T T' R : Finset (Fin n)} (hg : GoodExt G t T R) (hT : T' ⊆ T) :
    GoodExt G t T' R := by
  intro Y hY hYne
  obtain ⟨y, hy, hd⟩ := hg Y hY hYne
  exact ⟨y, hy, (dg_mono (Finset.union_subset_union hT (subset_refl _)) y).trans hd⟩

lemma goodExt_erase {t : ℕ} {T R : Finset (Fin n)} (hg : GoodExt G t T R) {y : Fin n}
    (hyT : y ∈ T) (hyd : dg G T y ≤ t - 2) : GoodExt G t (T.erase y) (insert y R) := by
  intro Y hY hYne
  by_cases hne : (Y.erase y).Nonempty
  · have hsub : Y.erase y ⊆ R := by
      intro u hu
      obtain ⟨huy, huY⟩ := Finset.mem_erase.mp hu
      exact (Finset.mem_insert.mp (hY huY)).resolve_left huy
    obtain ⟨b, hb, hd⟩ := hg _ hsub hne
    refine ⟨b, Finset.mem_of_mem_erase hb, le_trans (dg_mono ?_ b) hd⟩
    intro u hu
    rcases Finset.mem_union.mp hu with hu | hu
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_of_mem_erase hu))
    · by_cases huy : u = y
      · exact Finset.mem_union.mpr (Or.inl (huy ▸ hyT))
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_erase.mpr ⟨huy, hu⟩))
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    obtain ⟨u, hu⟩ := hYne
    have huy : u = y := by
      by_contra h
      have : u ∈ Y.erase y := Finset.mem_erase.mpr ⟨h, hu⟩
      rw [hne] at this
      exact Finset.notMem_empty u this
    refine ⟨y, huy ▸ hu, le_trans (dg_mono ?_ y) hyd⟩
    intro w hw
    rcases Finset.mem_union.mp hw with hw | hw
    · exact Finset.mem_of_mem_erase hw
    · by_cases hwy : w = y
      · exact hwy ▸ hyT
      · have : w ∈ Y.erase y := Finset.mem_erase.mpr ⟨hwy, hw⟩
        rw [hne] at this
        exact absurd this (Finset.notMem_empty w)

/-! ## The setting: a critical counterexample -/

/-- A `(s + t − 1)`-critical set `W` in a graph with no relaxed Tihany pair. -/
structure Ctx (G : SimpleGraph (Fin n)) (W : Finset (Fin n)) (s t : ℕ) : Prop where
  hs : 2 ≤ s
  ht : 2 ≤ t
  crit : Crit G (s + t - 2) W
  cls1 : ∀ X Y : Finset (Fin n), Disjoint X Y → ¬ ColN G X (s - 1) → Meager G (t - 2) Y
  cls2 : ∀ X Y : Finset (Fin n), Disjoint X Y → ¬ ColN G Y (t - 1) → Meager G (s - 2) X

/-- `S(A, T)`: vertices of `A` with no neighbour in `(W \ A) \ T`. -/
noncomputable def Sx (G : SimpleGraph (Fin n)) (W A T : Finset (Fin n)) : Finset (Fin n) :=
  A.filter (fun x => ∀ u ∈ (W \ A) \ T, ¬ G.Adj x u)

lemma mem_Sx {W A T : Finset (Fin n)} {x : Fin n} :
    x ∈ Sx G W A T ↔ x ∈ A ∧ ∀ u ∈ (W \ A) \ T, ¬ G.Adj x u := Finset.mem_filter

/-- Feasible pairs. -/
structure Feas (G : SimpleGraph (Fin n)) (W : Finset (Fin n)) (s t : ℕ) (A T : Finset (Fin n)) :
    Prop where
  sub : A ⊆ W
  crit : Crit G (s - 1) A
  tsub : T ⊆ W \ A
  sne : (Sx G W A T).Nonempty
  good : GoodExt G t T ((W \ A) \ T)

/-- Optimal pairs: `|A|` min, then `e(A)` max, then `|T|` min, then `|S(A, T)|` min. -/
def Opt (G : SimpleGraph (Fin n)) (W : Finset (Fin n)) (s t : ℕ) (A T : Finset (Fin n)) : Prop :=
  Feas G W s t A T ∧ ∀ A' T', Feas G W s t A' T' →
    A.card ≤ A'.card ∧ (A'.card = A.card → SD G A' ≤ SD G A) ∧
    (A'.card = A.card → SD G A' = SD G A → T.card ≤ T'.card) ∧
    (A'.card = A.card → SD G A' = SD G A → T'.card = T.card →
      (Sx G W A T).card ≤ (Sx G W A' T').card)

variable {W : Finset (Fin n)} {s t : ℕ}

lemma feas_full {B : Finset (Fin n)} (hB : Crit G (s - 1) B) (hBW : B ⊆ W) :
    Feas G W s t B (W \ B) := by
  refine ⟨hBW, hB, subset_refl _, ?_, ?_⟩
  · obtain ⟨b, hb⟩ := crit_nonempty hB
    exact ⟨b, mem_Sx.mpr ⟨hb, fun u hu => absurd hu (by rw [Finset.sdiff_self]; exact Finset.notMem_empty u)⟩⟩
  · intro Y hY hYne
    rw [Finset.sdiff_self, Finset.subset_empty] at hY
    rw [hY] at hYne
    exact absurd hYne Finset.not_nonempty_empty

lemma exists_opt {A0 T0 : Finset (Fin n)} (h0 : Feas G W s t A0 T0) : ∃ A T, Opt G W s t A T := by
  obtain ⟨P, hP⟩ : ∃ P : Finset (Finset (Fin n) × Finset (Fin n)),
      P = Finset.univ.filter (fun p => Feas G W s t p.1 p.2) := ⟨_, rfl⟩
  have memP : ∀ p, p ∈ P ↔ Feas G W s t p.1 p.2 := fun p => by
    rw [hP, Finset.mem_filter]; simp
  obtain ⟨p1, hp1, hmin1⟩ := Finset.exists_min_image P (fun p => p.1.card)
    ⟨(A0, T0), (memP _).mpr h0⟩
  obtain ⟨P2, hP2⟩ : ∃ P2 : Finset (Finset (Fin n) × Finset (Fin n)),
      P2 = P.filter (fun p => p.1.card = p1.1.card) := ⟨_, rfl⟩
  have memP2 : ∀ p, p ∈ P2 ↔ p ∈ P ∧ p.1.card = p1.1.card := fun p => by
    rw [hP2, Finset.mem_filter]
  obtain ⟨p2, hp2, hmax2⟩ := Finset.exists_max_image P2 (fun p => SD G p.1)
    ⟨p1, (memP2 _).mpr ⟨hp1, rfl⟩⟩
  obtain ⟨P3, hP3⟩ : ∃ P3 : Finset (Finset (Fin n) × Finset (Fin n)),
      P3 = P.filter (fun p => p.1.card = p1.1.card ∧ SD G p.1 = SD G p2.1) := ⟨_, rfl⟩
  have memP3 : ∀ p, p ∈ P3 ↔ p ∈ P ∧ (p.1.card = p1.1.card ∧ SD G p.1 = SD G p2.1) :=
    fun p => by rw [hP3, Finset.mem_filter]
  obtain ⟨hp2P, hp2c⟩ := (memP2 _).mp hp2
  obtain ⟨p3, hp3, hmin3⟩ := Finset.exists_min_image P3 (fun p => p.2.card)
    ⟨p2, (memP3 _).mpr ⟨hp2P, hp2c, rfl⟩⟩
  obtain ⟨P4, hP4⟩ : ∃ P4 : Finset (Finset (Fin n) × Finset (Fin n)),
      P4 = P.filter (fun p => p.1.card = p1.1.card ∧ SD G p.1 = SD G p2.1 ∧
        p.2.card = p3.2.card) := ⟨_, rfl⟩
  have memP4 : ∀ p, p ∈ P4 ↔ p ∈ P ∧ (p.1.card = p1.1.card ∧ SD G p.1 = SD G p2.1 ∧
      p.2.card = p3.2.card) := fun p => by rw [hP4, Finset.mem_filter]
  obtain ⟨hp3P, hp3c, hp3s⟩ := (memP3 _).mp hp3
  obtain ⟨p4, hp4, hmin4⟩ := Finset.exists_min_image P4 (fun p => (Sx G W p.1 p.2).card)
    ⟨p3, (memP4 _).mpr ⟨hp3P, hp3c, hp3s, rfl⟩⟩
  obtain ⟨hp4P, hp4c, hp4s, hp4t⟩ := (memP4 _).mp hp4
  refine ⟨p4.1, p4.2, (memP _).mp hp4P, fun A' T' hF' => ?_⟩
  have hm : (A', T') ∈ P := (memP _).mpr hF'
  have e1 : p1.1.card ≤ A'.card := hmin1 _ hm
  refine ⟨by rw [hp4c]; exact e1, fun ha => ?_, fun ha hs' => ?_, fun ha hs' ht' => ?_⟩
  · have := hmax2 (A', T') ((memP2 _).mpr ⟨hm, ha.trans hp4c⟩)
    rw [hp4s]; exact this
  · have := hmin3 (A', T') ((memP3 _).mpr ⟨hm, ha.trans hp4c, hs'.trans hp4s⟩)
    rw [hp4t]; exact this
  · exact hmin4 (A', T') ((memP4 _).mpr ⟨hm, ha.trans hp4c, hs'.trans hp4s, ht'.trans hp4t⟩)

lemma opt_transfer {A T A' T' : Finset (Fin n)} (hO : Opt G W s t A T)
    (hF' : Feas G W s t A' T') (hc : A'.card = A.card) (hsd : SD G A' = SD G A)
    (ht : T'.card = T.card) (hS : (Sx G W A' T').card = (Sx G W A T).card) :
    Opt G W s t A' T' := by
  refine ⟨hF', fun A'' T'' hF'' => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hO.2 A'' T'' hF''
  refine ⟨by rw [hc]; exact h1, fun e => ?_, fun e1 e2 => ?_, fun e1 e2 e3 => ?_⟩
  · rw [hsd]; exact h2 (e.trans hc)
  · rw [ht]; exact h3 (e1.trans hc) (e2.trans hsd)
  · rw [hS]; exact h4 (e1.trans hc) (e2.trans hsd) (e3.trans ht)

lemma sdiff_erase_eq {A T : Finset (Fin n)} (hT : T ⊆ W \ A) {y : Fin n} (hy : y ∈ T) :
    (W \ A) \ T.erase y = insert y ((W \ A) \ T) := by
  have hyWA := hT hy
  ext u
  constructor
  · intro hu
    obtain ⟨hu1, hu2⟩ := Finset.mem_sdiff.mp hu
    by_cases huy : u = y
    · exact Finset.mem_insert.mpr (Or.inl huy)
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_sdiff.mpr
        ⟨hu1, fun h => hu2 (Finset.mem_erase.mpr ⟨huy, h⟩)⟩))
  · intro hu
    rcases Finset.mem_insert.mp hu with rfl | hu
    · exact Finset.mem_sdiff.mpr ⟨hyWA, fun h => (Finset.mem_erase.mp h).1 rfl⟩
    · obtain ⟨hu1, hu2⟩ := Finset.mem_sdiff.mp hu
      exact Finset.mem_sdiff.mpr ⟨hu1, fun h => hu2 (Finset.mem_of_mem_erase h)⟩

lemma opt_erase_false {A T : Finset (Fin n)} (hO : Opt G W s t A T) {y : Fin n} (hy : y ∈ T)
    (hyd : dg G T y ≤ t - 2) (hS : (Sx G W A (T.erase y)).Nonempty) : False := by
  have hF := hO.1
  have hF' : Feas G W s t A (T.erase y) := by
    refine ⟨hF.sub, hF.crit, (Finset.erase_subset y T).trans hF.tsub, hS, ?_⟩
    rw [sdiff_erase_eq hF.tsub hy]
    exact goodExt_erase hF.good hy hyd
  obtain ⟨-, -, h3, -⟩ := hO.2 A (T.erase y) hF'
  have := h3 rfl rfl
  rw [Finset.card_erase_of_mem hy] at this
  have : 0 < T.card := Finset.card_pos.mpr ⟨y, hy⟩
  omega

/-! ## Claim 1 -/

section Claims

variable {A T : Finset (Fin n)}

lemma c1_meager (h : Ctx G W s t) (hF : Feas G W s t A T) : Meager G (t - 2) (W \ A) :=
  h.cls1 A (W \ A) Finset.disjoint_sdiff hF.crit.1

lemma c1b (h : Ctx G W s t) (hF : Feas G W s t A T) {x : Fin n} (hx : x ∈ A) :
    ¬ ColN G (insert x (W \ A)) (t - 1) := by
  intro hc
  apply h.crit.1
  have h1 := colN_union (hF.crit.2 x hx) hc
  rw [show s - 1 + (t - 1) = s + t - 2 by have := h.hs; have := h.ht; omega] at h1
  refine colN_mono h1 ?_
  intro u hu
  by_cases huA : u ∈ A
  · by_cases hux : u = x
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_insert.mpr (Or.inl hux)))
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_erase.mpr ⟨hux, huA⟩))
  · exact Finset.mem_union.mpr (Or.inr (Finset.mem_insert.mpr (Or.inr
      (Finset.mem_sdiff.mpr ⟨hu, huA⟩))))

lemma c1c (h : Ctx G W s t) (hF : Feas G W s t A T) {x : Fin n} (hx : x ∈ Sx G W A T) :
    ¬ ColN G (insert x T) (t - 1) := by
  intro hc
  obtain ⟨hxA, hxR⟩ := mem_Sx.mp hx
  have hg := goodExt_insert hF.good (fun b hb e => hxR b hb e.symm)
  have h1 := goodExt_colN h.ht hc hg
  apply c1b h hF hxA
  refine colN_mono h1 ?_
  intro u hu
  rcases Finset.mem_insert.mp hu with rfl | hu
  · exact Finset.mem_union.mpr (Or.inl (Finset.mem_insert_self _ _))
  · by_cases huT : u ∈ T
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_insert_of_mem huT))
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_sdiff.mpr ⟨hu, huT⟩))

/-- The key counting step behind Claims 1(d) and 2(b). -/
lemma key_vertex (h : Ctx G W s t) (hF : Feas G W s t A T) {x : Fin n} (hx : x ∈ A)
    {R' Y' : Finset (Fin n)} (hR' : R' ⊆ W \ A) (hcov : W ⊆ (A.erase x ∪ R') ∪ Y')
    (hdis : Disjoint (A.erase x ∪ R') Y') (hY : ¬ ColN G Y' (t - 1))
    (hRd : ∀ v ∈ R', dg G Y' v < t) :
    ∃ v ∈ A, G.Adj v x ∧ dg G A v = s - 1 ∧ ∀ u ∈ R', ¬ G.Adj v u := by
  have hs := h.hs
  have hmeag := h.cls2 _ _ hdis hY
  have hAc := crit_card hF.crit
  have hne : (A.erase x ∪ R').Nonempty := by
    have : 0 < (A.erase x).card := by rw [Finset.card_erase_of_mem hx]; omega
    obtain ⟨u, hu⟩ := Finset.card_pos.mp this
    exact ⟨u, Finset.mem_union.mpr (Or.inl hu)⟩
  obtain ⟨v, hv, hvd⟩ := hmeag _ (subset_refl _) hne
  have hdisAR : Disjoint (A.erase x) R' := by
    rw [Finset.disjoint_left]
    intro u hu huR
    exact (Finset.mem_sdiff.mp (hR' huR)).2 (Finset.mem_of_mem_erase hu)
  have hvW : v ∈ W := by
    rcases Finset.mem_union.mp hv with hv | hv
    · exact hF.sub (Finset.mem_of_mem_erase hv)
    · exact (Finset.mem_sdiff.mp (hR' hv)).1
  have hdW := crit_deg h.crit hvW
  have hle : dg G W v ≤ dg G (A.erase x ∪ R') v + dg G Y' v := by
    rw [← dg_union_of_disjoint hdis]; exact dg_mono hcov v
  have hY'v : t ≤ dg G Y' v := by omega
  rcases Finset.mem_union.mp hv with hvA | hvR
  · obtain ⟨hvx, hvA⟩ := Finset.mem_erase.mp hvA
    have hdA := crit_deg hF.crit hvA
    have e1 := dg_erase_add (G := G) hx v
    have e2 := dg_union_of_disjoint (G := G) hdisAR v
    by_cases hadj : G.Adj v x
    · rw [if_pos hadj] at e1
      refine ⟨v, hvA, hadj, by omega, ?_⟩
      exact dg_eq_zero (by omega)
    · rw [if_neg hadj] at e1
      omega
  · have := hRd v hvR
    omega

lemma c1d (h : Ctx G W s t) (hF : Feas G W s t A T) {x : Fin n} (hx : x ∈ Sx G W A T) :
    ∃ v ∈ Sx G W A T, dg G A v = s - 1 ∧ G.Adj x v := by
  obtain ⟨hxA, hxR⟩ := mem_Sx.mp hx
  obtain ⟨v, hvA, hvx, hvd, hvR⟩ := key_vertex h hF hxA (R' := (W \ A) \ T) (Y' := insert x T)
    Finset.sdiff_subset
    (by
      intro u hu
      by_cases hux : u = x
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_insert.mpr (Or.inl hux)))
      by_cases huA : u ∈ A
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl
          (Finset.mem_erase.mpr ⟨hux, huA⟩))))
      by_cases huT : u ∈ T
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_insert_of_mem huT))
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr
          (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hu, huA⟩, huT⟩)))))
    (by
      rw [Finset.disjoint_left]
      intro u hu hu'
      rcases Finset.mem_union.mp hu with hu | hu
      · obtain ⟨hux, huA⟩ := Finset.mem_erase.mp hu
        rcases Finset.mem_insert.mp hu' with rfl | huT
        · exact hux rfl
        · exact (Finset.mem_sdiff.mp (hF.tsub huT)).2 huA
      · obtain ⟨hu1, hu2⟩ := Finset.mem_sdiff.mp hu
        rcases Finset.mem_insert.mp hu' with rfl | huT
        · exact (Finset.mem_sdiff.mp hu1).2 hxA
        · exact hu2 huT)
    (c1c h hF hx)
    (by
      intro v hv
      rw [dg_insert_of_not_adj (fun e => hxR v hv e.symm)]
      have := goodExt_single hF.good hv
      have := h.ht
      omega)
  exact ⟨v, mem_Sx.mpr ⟨hvA, hvR⟩, hvd, hvx.symm⟩

lemma c1_T (h : Ctx G W s t) (hF : Feas G W s t A T) :
    T.Nonempty ∧ ∃ y ∈ T, dg G T y ≤ t - 2 := by
  have hTne : T.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hT
    obtain ⟨x, hx⟩ := hF.sne
    apply c1c h hF hx
    rw [hT]
    have := colN_insert (G := G) (v := x) (colN_empty (t - 1)) (by
      have := h.ht; unfold dg; simp; omega)
    exact this
  refine ⟨hTne, ?_⟩
  obtain ⟨y, hy, hd⟩ := meager_mono (c1_meager h hF) hF.tsub T (subset_refl _) hTne
  exact ⟨y, hy, hd⟩

/-! ## Claim 2 -/

lemma c2a (_h : Ctx G W s t) (hO : Opt G W s t A T) {x : Fin n} (hx : x ∈ Sx G W A T)
    {y : Fin n} (hy : y ∈ T) (hyd : dg G T y ≤ t - 2) : G.Adj x y := by
  by_contra hxy
  apply opt_erase_false hO hy hyd
  obtain ⟨hxA, hxR⟩ := mem_Sx.mp hx
  refine ⟨x, mem_Sx.mpr ⟨hxA, fun u hu => ?_⟩⟩
  rw [sdiff_erase_eq hO.1.tsub hy] at hu
  rcases Finset.mem_insert.mp hu with rfl | hu
  · exact hxy
  · exact hxR u hu

lemma c2b (h : Ctx G W s t) (hO : Opt G W s t A T) {x : Fin n} (hx : x ∈ Sx G W A T)
    {y : Fin n} (hy : y ∈ T) (hyd : dg G T y ≤ t - 2) :
    ColN G ((insert x T).erase y) (t - 1) ∧ dg G T y = t - 2 := by
  have hF := hO.1
  obtain ⟨hxA, hxR⟩ := mem_Sx.mp hx
  have hyWA := hF.tsub hy
  have hxy : x ≠ y := fun e => (Finset.mem_sdiff.mp hyWA).2 (e ▸ hxA)
  have hxT : x ∉ T := fun hxT => (Finset.mem_sdiff.mp (hF.tsub hxT)).2 hxA
  have part1 : ColN G ((insert x T).erase y) (t - 1) := by
    by_contra hc
    obtain ⟨v, hvA, -, -, hvR⟩ := key_vertex h hF hxA (R' := insert y ((W \ A) \ T))
      (Y' := (insert x T).erase y)
      (Finset.insert_subset hyWA Finset.sdiff_subset)
      (by
        intro u hu
        by_cases huy : u = y
        · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr
            (Finset.mem_insert.mpr (Or.inl huy)))))
        by_cases hux : u = x
        · exact Finset.mem_union.mpr (Or.inr (Finset.mem_erase.mpr ⟨huy,
            Finset.mem_insert.mpr (Or.inl hux)⟩))
        by_cases huA : u ∈ A
        · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl
            (Finset.mem_erase.mpr ⟨hux, huA⟩))))
        by_cases huT : u ∈ T
        · exact Finset.mem_union.mpr (Or.inr (Finset.mem_erase.mpr ⟨huy,
            Finset.mem_insert_of_mem huT⟩))
        · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr
            (Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr
              ⟨Finset.mem_sdiff.mpr ⟨hu, huA⟩, huT⟩))))))
      (by
        rw [Finset.disjoint_left]
        intro u hu hu'
        obtain ⟨huy, hu'⟩ := Finset.mem_erase.mp hu'
        rcases Finset.mem_union.mp hu with hu | hu
        · obtain ⟨hux, huA⟩ := Finset.mem_erase.mp hu
          rcases Finset.mem_insert.mp hu' with rfl | huT
          · exact hux rfl
          · exact (Finset.mem_sdiff.mp (hF.tsub huT)).2 huA
        · rcases Finset.mem_insert.mp hu with rfl | hu
          · exact huy rfl
          · obtain ⟨hu1, hu2⟩ := Finset.mem_sdiff.mp hu
            rcases Finset.mem_insert.mp hu' with rfl | huT
            · exact (Finset.mem_sdiff.mp hu1).2 hxA
            · exact hu2 huT)
      hc
      (by
        intro v hv
        rcases Finset.mem_insert.mp hv with rfl | hv
        · rw [dg_erase_self]
          have := dg_insert_le (G := G) T x v
          have := h.ht
          omega
        · have h1 := dg_mono (G := G) (Finset.erase_subset y (insert x T)) v
          rw [dg_insert_of_not_adj (fun e => hxR v hv e.symm)] at h1
          have := goodExt_single hF.good hv
          have := h.ht
          omega)
    apply opt_erase_false hO hy hyd
    refine ⟨v, mem_Sx.mpr ⟨hvA, ?_⟩⟩
    rw [sdiff_erase_eq hF.tsub hy]
    exact hvR
  refine ⟨part1, ?_⟩
  have hnot := c1c h hF hx
  have hge : t - 1 ≤ dg G ((insert x T).erase y) y := by
    by_contra hlt
    push Not at hlt
    apply hnot
    have := colN_insert (v := y) part1 hlt
    rwa [Finset.insert_erase (Finset.mem_insert_of_mem hy)] at this
  rw [dg_erase_self, dg_insert_other hxT, if_pos (c2a h hO hx hy hyd).symm] at hge
  omega

lemma c2c (h : Ctx G W s t) (hO : Opt G W s t A T) {x : Fin n} (hx : x ∈ Sx G W A T)
    {y : Fin n} (hy : y ∈ T) (hyd : dg G T y ≤ t - 2) {z : Fin n} (hz : z ∈ T)
    (hyz : G.Adj y z) : ColN G ((insert x T).erase z) (t - 1) := by
  have hF := hO.1
  obtain ⟨hxA, -⟩ := mem_Sx.mp hx
  have hxT : x ∉ T := fun hxT => (Finset.mem_sdiff.mp (hF.tsub hxT)).2 hxA
  obtain ⟨hb1, hb2⟩ := c2b h hO hx hy hyd
  have hxy := c2a h hO hx hy hyd
  by_contra hc
  have hyz' : y ≠ z := fun e => G.irrefl (e ▸ hyz)
  have h1 : ColN G (((insert x T).erase z).erase y) (t - 1) := by
    refine colN_mono hb1 ?_
    intro u hu
    obtain ⟨huy, hu⟩ := Finset.mem_erase.mp hu
    exact Finset.mem_erase.mpr ⟨huy, Finset.mem_of_mem_erase hu⟩
  have hymem : y ∈ (insert x T).erase z := Finset.mem_erase.mpr ⟨hyz', Finset.mem_insert_of_mem hy⟩
  have hge : t - 1 ≤ dg G (((insert x T).erase z).erase y) y := by
    by_contra hlt
    push Not at hlt
    apply hc
    have := colN_insert (v := y) h1 hlt
    rwa [Finset.insert_erase hymem] at this
  rw [dg_erase_self] at hge
  have e1 := dg_erase_add (G := G) (Finset.mem_insert_of_mem hz : z ∈ insert x T) y
  rw [if_pos hyz, dg_insert_other hxT, if_pos hxy.symm] at e1
  have := h.ht
  omega

/-! ## Claim 3 -/

lemma c3a (h : Ctx G W s t) (hO : Opt G W s t A T) {x : Fin n} (hx : x ∈ Sx G W A T)
    {z : Fin n} (hzT : z ∈ T) (hzC : ∀ x' ∈ Sx G W A T, ColN G ((insert x' T).erase z) (t - 1)) :
    Crit G (s - 1) (insert z (A.erase x)) := by
  have hF := hO.1
  obtain ⟨hxA, hxR⟩ := mem_Sx.mp hx
  have hzWA := hF.tsub hzT
  have hzA : z ∉ A := (Finset.mem_sdiff.mp hzWA).2
  have hxz : x ≠ z := fun e => hzA (e ▸ hxA)
  have hT' : ColN G (insert x (T.erase z)) (t - 1) := by
    rw [← Finset.erase_insert_of_ne hxz]; exact hzC x hx
  have hg : GoodExt G t (insert x (T.erase z)) ((W \ A) \ T) :=
    goodExt_sub (goodExt_insert hF.good (fun b hb e => hxR b hb e.symm))
      (Finset.insert_subset_insert x (Finset.erase_subset z T))
  have h1 := goodExt_colN h.ht hT' hg
  have hA'W : insert z (A.erase x) ⊆ W :=
    Finset.insert_subset (Finset.mem_sdiff.mp hzWA).1 ((Finset.erase_subset x A).trans hF.sub)
  have hnot : ¬ ColN G (insert z (A.erase x)) (s - 1) := by
    intro hc
    apply h.crit.1
    have h2 := colN_union hc h1
    rw [show s - 1 + (t - 1) = s + t - 2 by have := h.hs; have := h.ht; omega] at h2
    refine colN_mono h2 ?_
    intro u hu
    by_cases huz : u = z
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_insert.mpr (Or.inl huz)))
    by_cases hux : u = x
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr (Or.inl
        (Finset.mem_insert.mpr (Or.inl hux)))))
    by_cases huA : u ∈ A
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_insert_of_mem
        (Finset.mem_erase.mpr ⟨hux, huA⟩)))
    by_cases huT : u ∈ T
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr (Or.inl
        (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨huz, huT⟩)))))
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr (Or.inr
        (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hu, huA⟩, huT⟩))))
  obtain ⟨Astar, hAs, hAscrit⟩ := exists_crit hnot
  have hFs : Feas G W s t Astar (W \ Astar) := feas_full hAscrit (hAs.trans hA'W)
  have hle := (hO.2 _ _ hFs).1
  have hcard : (insert z (A.erase x)).card = A.card := by
    rw [Finset.card_insert_of_notMem (fun h => hzA (Finset.mem_of_mem_erase h)),
      Finset.card_erase_of_mem hxA]
    have : 0 < A.card := Finset.card_pos.mpr ⟨x, hxA⟩
    omega
  have heq : Astar = insert z (A.erase x) :=
    Finset.eq_of_subset_of_card_le hAs (by rw [hcard]; exact hle)
  rw [← heq]; exact hAscrit

lemma c3b (h : Ctx G W s t) (hO : Opt G W s t A T) {x : Fin n} (hx : x ∈ Sx G W A T)
    (hxL : dg G A x = s - 1) {z : Fin n} (hzT : z ∈ T)
    (hzC : ∀ x' ∈ Sx G W A T, ColN G ((insert x' T).erase z) (t - 1)) :
    SD G (insert z (A.erase x)) = SD G A ∧ dg G (insert z (A.erase x)) z = s - 1 := by
  have hF := hO.1
  obtain ⟨hxA, -⟩ := mem_Sx.mp hx
  have hzA : z ∉ A := (Finset.mem_sdiff.mp (hF.tsub hzT)).2
  have hcrit := c3a h hO hx hzT hzC
  have hA'W : insert z (A.erase x) ⊆ W :=
    Finset.insert_subset (Finset.mem_sdiff.mp (hF.tsub hzT)).1
      ((Finset.erase_subset x A).trans hF.sub)
  have hz' := crit_deg hcrit (Finset.mem_insert_self z _)
  have hF' : Feas G W s t (insert z (A.erase x)) (W \ insert z (A.erase x)) := feas_full hcrit hA'W
  have hcard : (insert z (A.erase x)).card = A.card := by
    rw [Finset.card_insert_of_notMem (fun h => hzA (Finset.mem_of_mem_erase h)),
      Finset.card_erase_of_mem hxA]
    have : 0 < A.card := Finset.card_pos.mpr ⟨x, hxA⟩
    omega
  have hle := (hO.2 _ _ hF').2.1 hcard
  have eA : SD G A = SD G (A.erase x) + 2 * dg G (A.erase x) x := by
    have := SD_insert (G := G) (Finset.notMem_erase x A)
    rwa [Finset.insert_erase hxA] at this
  have eA' := SD_insert (G := G) (S := A.erase x) (y := z)
    (fun h => hzA (Finset.mem_of_mem_erase h))
  rw [dg_erase_self, hxL] at eA
  rw [dg_insert_self] at hz' ⊢
  omega

lemma c3c (h : Ctx G W s t) (hO : Opt G W s t A T) {x : Fin n} (hx : x ∈ Sx G W A T)
    {z : Fin n} (hzT : z ∈ T) (hzC : ∀ x' ∈ Sx G W A T, ColN G ((insert x' T).erase z) (t - 1))
    {v : Fin n} (hvA : v ∈ A) (hvx : v ≠ x) (hvL : dg G A v = s - 1) (hxv : G.Adj x v) :
    G.Adj v z := by
  have hF := hO.1
  obtain ⟨hxA, -⟩ := mem_Sx.mp hx
  have hzA : z ∉ A := (Finset.mem_sdiff.mp (hF.tsub hzT)).2
  have hcrit := c3a h hO hx hzT hzC
  have hvA' : v ∈ insert z (A.erase x) := Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hvx, hvA⟩)
  have hd := crit_deg hcrit hvA'
  by_contra hvz
  rw [dg_insert_other (fun h => hzA (Finset.mem_of_mem_erase h)), if_neg hvz] at hd
  have e1 := dg_erase_add (G := G) hxA v
  rw [if_pos hxv.symm] at e1
  have := h.hs
  omega

lemma c3d (h : Ctx G W s t) (hO : Opt G W s t A T) {x : Fin n} (hx : x ∈ Sx G W A T)
    {z : Fin n} (hzT : z ∈ T) (hzC : ∀ x' ∈ Sx G W A T, ColN G ((insert x' T).erase z) (t - 1)) :
    dg G A z = s ∧ ∀ v ∈ Sx G W A T, dg G A v = s - 1 → G.Adj v z := by
  have hF := hO.1
  have hs := h.hs
  have key : ∀ v ∈ Sx G W A T, dg G A v = s - 1 → dg G (A.erase v) z = s - 1 := by
    intro v hv hvL
    have := (c3b h hO hv hvL hzT hzC).2
    rwa [dg_insert_self] at this
  obtain ⟨v0, hv0, hv0L, hxv0⟩ := c1d h hF hx
  have hv0A := (mem_Sx.mp hv0).1
  have hxA := (mem_Sx.mp hx).1
  have hv0z : G.Adj v0 z := c3c h hO hx hzT hzC hv0A (fun e => G.irrefl (e ▸ hxv0)) hv0L hxv0
  have e0 := dg_erase_add (G := G) hv0A z
  rw [if_pos hv0z.symm, key v0 hv0 hv0L] at e0
  refine ⟨by omega, fun v hv hvL => ?_⟩
  have e1 := dg_erase_add (G := G) (mem_Sx.mp hv).1 z
  rw [key v hv hvL] at e1
  by_contra hvz
  rw [if_neg (fun e => hvz e.symm)] at e1
  omega

lemma c3e (h : Ctx G W s t) (hO : Opt G W s t A T) {x : Fin n} (hx : x ∈ Sx G W A T)
    (hxL : dg G A x = s - 1) {z : Fin n} (hzT : z ∈ T)
    (hzC : ∀ x' ∈ Sx G W A T, ColN G ((insert x' T).erase z) (t - 1)) :
    Sx G W (insert z (A.erase x)) (insert x (T.erase z)) = insert z ((Sx G W A T).erase x) ∧
      Opt G W s t (insert z (A.erase x)) (insert x (T.erase z)) := by
  have hF := hO.1
  obtain ⟨hxA, hxR⟩ := mem_Sx.mp hx
  have hzWA := hF.tsub hzT
  have hzA : z ∉ A := (Finset.mem_sdiff.mp hzWA).2
  have hxz : x ≠ z := fun e => hzA (e ▸ hxA)
  have hxW := hF.sub hxA
  have hR : (W \ insert z (A.erase x)) \ insert x (T.erase z) = (W \ A) \ T := by
    ext u
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro ⟨⟨huW, hu1⟩, hu2⟩
      push Not at hu1 hu2
      exact ⟨⟨huW, fun huA => hu1.2 (hu2.1) huA⟩, fun huT => hu2.2 hu1.1 huT⟩
    · rintro ⟨⟨huW, huA⟩, huT⟩
      refine ⟨⟨huW, ?_⟩, ?_⟩
      · rintro (rfl | ⟨_, h⟩)
        · exact huA ((Finset.mem_sdiff.mp hzWA).2 |> fun _ => absurd hzT huT)
        · exact huA h
      · rintro (rfl | ⟨_, h⟩)
        · exact huA hxA
        · exact huT h
  have hsub1 : (Sx G W A T).erase x ⊆ Sx G W (insert z (A.erase x)) (insert x (T.erase z)) := by
    intro u hu
    obtain ⟨hux, hu⟩ := Finset.mem_erase.mp hu
    obtain ⟨huA, huR⟩ := mem_Sx.mp hu
    refine mem_Sx.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hux, huA⟩), ?_⟩
    rw [hR]; exact huR
  have hsub2 : Sx G W (insert z (A.erase x)) (insert x (T.erase z)) ⊆
      insert z ((Sx G W A T).erase x) := by
    intro u hu
    obtain ⟨huA', huR⟩ := mem_Sx.mp hu
    rw [hR] at huR
    rcases Finset.mem_insert.mp huA' with rfl | huA'
    · exact Finset.mem_insert_self _ _
    · obtain ⟨hux, huA⟩ := Finset.mem_erase.mp huA'
      exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hux, mem_Sx.mpr ⟨huA, huR⟩⟩)
  have hS'ne : (Sx G W (insert z (A.erase x)) (insert x (T.erase z))).Nonempty := by
    obtain ⟨v, hv, -, hxv⟩ := c1d h hF hx
    exact ⟨v, hsub1 (Finset.mem_erase.mpr ⟨fun e => G.irrefl (e ▸ hxv), hv⟩)⟩
  have hcrit := c3a h hO hx hzT hzC
  have hA'W : insert z (A.erase x) ⊆ W :=
    Finset.insert_subset (Finset.mem_sdiff.mp hzWA).1 ((Finset.erase_subset x A).trans hF.sub)
  have hF' : Feas G W s t (insert z (A.erase x)) (insert x (T.erase z)) := by
    refine ⟨hA'W, hcrit, ?_, hS'ne, ?_⟩
    · intro u hu
      rcases Finset.mem_insert.mp hu with rfl | hu
      · refine Finset.mem_sdiff.mpr ⟨hxW, ?_⟩
        intro h'
        rcases Finset.mem_insert.mp h' with e | h'
        · exact hxz e
        · exact (Finset.mem_erase.mp h').1 rfl
      · obtain ⟨huz, huT⟩ := Finset.mem_erase.mp hu
        obtain ⟨huW, huA⟩ := Finset.mem_sdiff.mp (hF.tsub huT)
        refine Finset.mem_sdiff.mpr ⟨huW, ?_⟩
        intro h'
        rcases Finset.mem_insert.mp h' with e | h'
        · exact huz e
        · exact huA (Finset.mem_of_mem_erase h')
    · rw [hR]
      exact goodExt_sub (goodExt_insert hF.good (fun b hb e => hxR b hb e.symm))
        (Finset.insert_subset_insert x (Finset.erase_subset z T))
  have hcard : (insert z (A.erase x)).card = A.card := by
    rw [Finset.card_insert_of_notMem (fun h => hzA (Finset.mem_of_mem_erase h)),
      Finset.card_erase_of_mem hxA]
    have : 0 < A.card := Finset.card_pos.mpr ⟨x, hxA⟩
    omega
  have hTcard : (insert x (T.erase z)).card = T.card := by
    have hxT : x ∉ T.erase z := fun h' =>
      (Finset.mem_sdiff.mp (hF.tsub (Finset.mem_of_mem_erase h'))).2 hxA
    rw [Finset.card_insert_of_notMem hxT, Finset.card_erase_of_mem hzT]
    have : 0 < T.card := Finset.card_pos.mpr ⟨z, hzT⟩
    omega
  have hSD := (c3b h hO hx hxL hzT hzC).1
  have hge := (hO.2 _ _ hF').2.2.2 hcard hSD hTcard
  have hcS : (insert z ((Sx G W A T).erase x)).card = (Sx G W A T).card := by
    rw [Finset.card_insert_of_notMem (fun h' => hzA (mem_Sx.mp (Finset.mem_of_mem_erase h')).1),
      Finset.card_erase_of_mem hx]
    have : 0 < (Sx G W A T).card := Finset.card_pos.mpr ⟨x, hx⟩
    omega
  have hSeq : Sx G W (insert z (A.erase x)) (insert x (T.erase z)) =
      insert z ((Sx G W A T).erase x) :=
    Finset.eq_of_subset_of_card_le hsub2 (by rw [hcS]; exact hge)
  refine ⟨hSeq, opt_transfer hO hF' hcard hSD hTcard (by rw [hSeq, hcS])⟩

/-! ## Claim 4 -/

lemma c4 (h : Ctx G W s t) (hO : Opt G W s t A T) {x : Fin n} (hx : x ∈ Sx G W A T)
    (hxL : dg G A x = s - 1) {y : Fin n} (hy : y ∈ T) (hyd : dg G T y ≤ t - 2) :
    ∀ z ∈ T, ∀ z' ∈ T, G.Adj y z → G.Adj y z' → z ≠ z' → G.Adj z z' := by
  intro z hz z' hz' hyz hyz' hzz'
  have hF := hO.1
  obtain ⟨hxA, -⟩ := mem_Sx.mp hx
  have hzC : ∀ x' ∈ Sx G W A T, ColN G ((insert x' T).erase z) (t - 1) :=
    fun x' hx' => c2c h hO hx' hy hyd hz hyz
  obtain ⟨hS', hO'⟩ := c3e h hO hx hxL hz hzC
  have hzL' := (c3b h hO hx hxL hz hzC).2
  have hzS' : z ∈ Sx G W (insert z (A.erase x)) (insert x (T.erase z)) := by
    rw [hS']; exact Finset.mem_insert_self _ _
  have hyz0 : y ≠ z := fun e => G.irrefl (e ▸ hyz)
  have hyT' : y ∈ insert x (T.erase z) := Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hyz0, hy⟩)
  have hxT : x ∉ T.erase z := fun h' =>
    (Finset.mem_sdiff.mp (hF.tsub (Finset.mem_of_mem_erase h'))).2 hxA
  have hydT' : dg G (insert x (T.erase z)) y ≤ t - 2 := by
    rw [dg_insert_other hxT, if_pos (c2a h hO hx hy hyd).symm]
    have e1 := dg_erase_add (G := G) hz y
    rw [if_pos hyz] at e1
    omega
  have hz'T' : z' ∈ insert x (T.erase z) :=
    Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun e => hzz' e.symm, hz'⟩)
  have hz'C : ∀ x' ∈ Sx G W (insert z (A.erase x)) (insert x (T.erase z)),
      ColN G ((insert x' (insert x (T.erase z))).erase z') (t - 1) :=
    fun x' hx' => c2c h hO' hx' hyT' hydT' hz'T' hyz'
  exact (c3d h hO' hzS' hz'T' hz'C).2 z hzS' hzL'

end Claims

/-! ## The contradiction -/

theorem core (h : Ctx G W s t) (hst : s ≤ t) (hcf : G.CliqueFree (s + t - 1)) : False := by
  have hs := h.hs
  have ht := h.ht
  have hWs : ¬ ColN G W (s - 1) := fun hc => h.crit.1 (colN_le hc (by omega))
  obtain ⟨A0, hA0W, hA0⟩ := exists_crit hWs
  obtain ⟨A, T, hO⟩ := exists_opt (feas_full (t := t) hA0 hA0W)
  have hF := hO.1
  obtain ⟨x0, hx0⟩ := hF.sne
  obtain ⟨x, hx, hxL, -⟩ := c1d h hF hx0
  obtain ⟨-, y, hy, hyd⟩ := c1_T h hF
  obtain ⟨hxA, -⟩ := mem_Sx.mp hx
  have hyd' := (c2b h hO hx hy hyd).2
  have hxy := c2a h hO hx hy hyd
  have hzz := c4 h hO hx hxL hy hyd
  have hyC : ∀ x' ∈ Sx G W A T, ColN G ((insert x' T).erase y) (t - 1) :=
    fun x' hx' => (c2b h hO hx' hy hyd).1
  -- membership in `C(A, T)` for `Z = {y} ∪ N_T(y)`
  have hZC : ∀ z ∈ insert y (T.filter (G.Adj y)), z ∈ T ∧
      ∀ x' ∈ Sx G W A T, ColN G ((insert x' T).erase z) (t - 1) := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact ⟨hy, hyC⟩
    · obtain ⟨hzT, hyz⟩ := Finset.mem_filter.mp hz
      exact ⟨hzT, fun x' hx' => c2c h hO hx' hy hyd hzT hyz⟩
  have hxZ : ∀ z ∈ insert y (T.filter (G.Adj y)), G.Adj x z := by
    intro z hz
    obtain ⟨hzT, hzC⟩ := hZC z hz
    exact (c3d h hO hx hzT hzC).2 x hx hxL
  have hZcl : ∀ a ∈ insert y (T.filter (G.Adj y)), ∀ b ∈ insert y (T.filter (G.Adj y)),
      a ≠ b → G.Adj a b := by
    intro a ha b hb hab
    rcases Finset.mem_insert.mp ha with e1 | ha' <;> rcases Finset.mem_insert.mp hb with e2 | hb'
    · exact absurd (e1.trans e2.symm) hab
    · rw [e1]; exact (Finset.mem_filter.mp hb').2
    · rw [e2]; exact (Finset.mem_filter.mp ha').2.symm
    · exact hzz a (Finset.mem_filter.mp ha').1 b (Finset.mem_filter.mp hb').1
        (Finset.mem_filter.mp ha').2 (Finset.mem_filter.mp hb').2 hab
  have hyN : y ∉ T.filter (G.Adj y) := fun h' => G.irrefl (Finset.mem_filter.mp h').2
  have hZcard : (insert y (T.filter (G.Adj y))).card = t - 1 := by
    rw [Finset.card_insert_of_notMem hyN]
    have : (T.filter (G.Adj y)).card = t - 2 := hyd'
    omega
  have hxT : x ∉ T := fun h' => (Finset.mem_sdiff.mp (hF.tsub h')).2 hxA
  have hxZ' : x ∉ insert y (T.filter (G.Adj y)) := by
    intro h'
    rcases Finset.mem_insert.mp h' with e | h'
    · exact hxT (e ▸ hy)
    · exact hxT (Finset.mem_filter.mp h').1
  -- a clique of size `t ≥ s`
  have hQ0cl : ∀ a ∈ insert x (insert y (T.filter (G.Adj y))),
      ∀ b ∈ insert x (insert y (T.filter (G.Adj y))), a ≠ b → G.Adj a b := by
    intro a ha b hb hab
    rcases Finset.mem_insert.mp ha with e1 | ha' <;> rcases Finset.mem_insert.mp hb with e2 | hb'
    · exact absurd (e1.trans e2.symm) hab
    · rw [e1]; exact hxZ b hb'
    · rw [e2]; exact (hxZ a ha').symm
    · exact hZcl a ha' b hb' hab
  have hQ0card : (insert x (insert y (T.filter (G.Adj y)))).card = t := by
    rw [Finset.card_insert_of_notMem hxZ', hZcard]; omega
  obtain ⟨Q, hQsub, hQcard⟩ := Finset.exists_subset_card_eq
    (show s ≤ (insert x (insert y (T.filter (G.Adj y)))).card by omega)
  have hQnot : ¬ ColN G Q (s - 1) :=
    clique_not_colN (fun a ha b hb hab => hQ0cl a (hQsub ha) b (hQsub hb) hab) (by omega)
  obtain ⟨Qs, hQsQ, hQs⟩ := exists_crit hQnot
  have hQ0W : insert x (insert y (T.filter (G.Adj y))) ⊆ W := by
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl | hu
    · exact hF.sub hxA
    rcases Finset.mem_insert.mp hu with rfl | hu
    · exact (Finset.mem_sdiff.mp (hF.tsub hy)).1
    · exact (Finset.mem_sdiff.mp (hF.tsub (Finset.mem_filter.mp hu).1)).1
  have hFQ : Feas G W s t Qs (W \ Qs) := feas_full hQs ((hQsQ.trans hQsub).trans hQ0W)
  have hAle : A.card ≤ Qs.card := (hO.2 _ _ hFQ).1
  have hQsle : Qs.card ≤ s := (Finset.card_le_card hQsQ).trans hQcard.le
  have hAge := crit_card hF.crit
  have hAcard : A.card = s := by omega
  -- every vertex of `Z` is complete to `A`
  have hZA : ∀ z ∈ insert y (T.filter (G.Adj y)), ∀ a ∈ A, G.Adj z a := by
    intro z hz a ha
    obtain ⟨hzT, hzC⟩ := hZC z hz
    have hd := (c3d h hO hx hzT hzC).1
    have heq : A.filter (G.Adj z) = A :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by
        rw [hAcard]; unfold dg at hd; omega)
    have : a ∈ A.filter (G.Adj z) := by rw [heq]; exact ha
    exact (Finset.mem_filter.mp this).2
  -- `A` is a clique
  have hAcl : ∀ a ∈ A, ∀ b ∈ A, a ≠ b → G.Adj a b := by
    intro a ha b hb hab
    have hd := crit_deg hF.crit ha
    have heq : A.filter (G.Adj a) = A.erase a := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro u hu
        obtain ⟨huA, hau⟩ := Finset.mem_filter.mp hu
        exact Finset.mem_erase.mpr ⟨fun e => G.irrefl (e ▸ hau), huA⟩
      · rw [Finset.card_erase_of_mem ha, hAcard]; unfold dg at hd; omega
    have : b ∈ A.filter (G.Adj a) := by rw [heq]; exact Finset.mem_erase.mpr ⟨hab.symm, hb⟩
    exact (Finset.mem_filter.mp this).2
  -- the forbidden clique `A ∪ Z`
  have hdis : Disjoint A (insert y (T.filter (G.Adj y))) := by
    rw [Finset.disjoint_left]
    intro u huA hu
    rcases Finset.mem_insert.mp hu with rfl | hu
    · exact (Finset.mem_sdiff.mp (hF.tsub hy)).2 huA
    · exact (Finset.mem_sdiff.mp (hF.tsub (Finset.mem_filter.mp hu).1)).2 huA
  apply hcf (A ∪ insert y (T.filter (G.Adj y)))
  refine ⟨?_, ?_⟩
  · intro a ha b hb hab
    rcases Finset.mem_union.mp (Finset.mem_coe.mp ha) with ha | ha <;>
      rcases Finset.mem_union.mp (Finset.mem_coe.mp hb) with hb | hb
    · exact hAcl a ha b hb hab
    · exact (hZA b hb a ha).symm
    · exact hZA a ha b hb
    · exact hZcl a ha b hb hab
  · rw [Finset.card_union_of_disjoint hdis, hAcard, hZcard]
    omega

/-! ## Main theorem -/

/-- **Stiebitz's relaxed Erdős–Lovász Tihany theorem (2017), ALL `(s, t)`, ALL `n`**: if
`χ(G) ≥ s + t − 1` and `G` has no `K_{s+t−1}`, then `G` has disjoint vertex sets `A, B` with
`χ(G[A]) ≥ s` and `col(G[B]) ≥ t`, or `col(G[A]) ≥ s` and `χ(G[B]) ≥ t`. -/
theorem relaxed_tihany {s t : ℕ} (hs : 2 ≤ s) (ht : 2 ≤ t) (G : SimpleGraph (Fin n))
    (hnot : ¬ G.Colorable (s + t - 2)) (hcf : G.CliqueFree (s + t - 1)) :
    ∃ A B : Finset (Fin n), Disjoint A B ∧
      ((¬ (G.induce (A : Set (Fin n))).Colorable (s - 1) ∧
          ∃ L ⊆ B, L.Nonempty ∧ Nice G (t - 1) L) ∨
       ((∃ K ⊆ A, K.Nonempty ∧ Nice G (s - 1) K) ∧
          ¬ (G.induce (B : Set (Fin n))).Colorable (t - 1))) := by
  by_contra hno
  have hU : ¬ ColN G Finset.univ (s + t - 2) := fun hc => hnot (colorable_of_colN_univ G hc)
  obtain ⟨W, -, hW⟩ := exists_crit hU
  have cls1 : ∀ X Y : Finset (Fin n), Disjoint X Y → ¬ ColN G X (s - 1) → Meager G (t - 2) Y := by
    intro X Y hXY hX
    by_contra hY
    obtain ⟨L, hLY, hLne, hL⟩ := nice_of_not_meager hY
    apply hno
    refine ⟨X, Y, hXY, Or.inl ⟨fun hc => hX (colN_of_induce G (fun x hx => hx) hc),
      L, hLY, hLne, ?_⟩⟩
    rwa [show t - 2 + 1 = t - 1 by omega] at hL
  have cls2 : ∀ X Y : Finset (Fin n), Disjoint X Y → ¬ ColN G Y (t - 1) → Meager G (s - 2) X := by
    intro X Y hXY hY
    by_contra hX
    obtain ⟨K, hKX, hKne, hK⟩ := nice_of_not_meager hX
    apply hno
    refine ⟨X, Y, hXY, Or.inr ⟨⟨K, hKX, hKne, ?_⟩,
      fun hc => hY (colN_of_induce G (fun x hx => hx) hc)⟩⟩
    rwa [show s - 2 + 1 = s - 1 by omega] at hK
  rcases le_total s t with hst | hts
  · exact core ⟨hs, ht, hW, cls1, cls2⟩ hst hcf
  · refine core (W := W) (s := t) (t := s) ⟨ht, hs, ?_, fun X Y hXY hX => cls2 Y X hXY.symm hX,
      fun X Y hXY hY => cls1 Y X hXY.symm hY⟩ hts ?_
    · rwa [Nat.add_comm t s]
    · rwa [Nat.add_comm t s]

end Erdos628RelaxedTihanyAll
