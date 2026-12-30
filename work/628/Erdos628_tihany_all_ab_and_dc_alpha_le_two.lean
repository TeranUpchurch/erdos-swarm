import Mathlib

/-!
# Erdős Problem #628 — Erdős–Lovász Tihany for ALL `(s, t)` on graphs with independence number
`≤ 2`, and the Double-Critical Graph Conjecture for ALL `k` on such graphs

**Main theorem (`tihany_alpha_le_two`, ALL `s, t ≥ 2`, ALL `n`)**: if `G` has no independent set of
size `3`, `¬ G.Colorable (s + t - 2)` and `G` has no `K_{s+t-1}`, then `G` has vertex-disjoint
induced subgraphs of chromatic number `≥ s` and `≥ t` (Balogh–Kostochka–Prince–Stiebitz 2009).

**Corollary (`dc_alpha_le_two`, ALL `k ≥ 3`)**: there is no `K_k`-free `k`-chromatic double-critical
graph with independence number `≤ 2`.

Self-contained proof, using no matching theory from Mathlib:
* Colourings of an `α ≤ 2` graph are *pairings* (involutions pairing non-adjacent vertices):
  `2 · #colours = |S| + #unpaired` (`pair_card`, `colN_of_pair`, `pair_of_colN`).
* **Gallai's lemma** (`gallai`): a vertex-critical `k`-chromatic `α ≤ 2` set of size `≤ 2k - 2`
  has a disconnected complement, i.e. it is a join. Proof: take an optimal pairing `p` with two
  unpaired vertices at minimum complement distance, and an optimal `q` leaving the next vertex `w`
  unpaired. Swap `p`/`q` along an orbit of `p ∘ q` (`opt_mix`). The parity of `p ∘ q`-orbits
  (`orb_parity`: such an orbit has at most two `p`/`q`-fixed points) gives a closer pair.
* **Large sets** (`elem_split`, `|S| ≥ 2(s + t) - 3`): an `s`-clique or `2s - 1` vertices containing
  all non-neighbours of a vertex `x` works, by `|X| ≤ 2 χ(G[X])`.
* **Joins** (`join_case`): Tihany for the part with `χ > ω` (by induction), plus a colour-class split
  of the other part.

Pure math, standard Lean 4 axioms only.
-/

open SimpleGraph Finset
open scoped Classical

namespace Erdos628TihanyAlpha2

variable {n : ℕ}

/-! ## Colourings of vertex sets -/

/-- `G[S]` has a proper colouring with colours `< k`. -/
def ColN (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (k : ℕ) : Prop :=
  ∃ c : Fin n → ℕ, (∀ v ∈ S, c v < k) ∧ ∀ a ∈ S, ∀ b ∈ S, G.Adj a b → c a ≠ c b

/-- `χ(G[A]) ≥ r`. -/
def ChiGe (G : SimpleGraph (Fin n)) (A : Finset (Fin n)) (r : ℕ) : Prop :=
  ∀ m, ColN G A m → r ≤ m

/-- `K` is a clique. -/
def IsClq (G : SimpleGraph (Fin n)) (K : Finset (Fin n)) : Prop :=
  ∀ a ∈ K, ∀ b ∈ K, a ≠ b → G.Adj a b

/-- `G[S]` has independence number at most `2`. -/
def Alpha2 (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x ≠ y → y ≠ z → x ≠ z → G.Adj x y ∨ G.Adj y z ∨ G.Adj x z

lemma alpha2_mono {G : SimpleGraph (Fin n)} {S T : Finset (Fin n)} (h : Alpha2 G S)
    (hTS : T ⊆ S) : Alpha2 G T :=
  fun x hx y hy z hz => h x (hTS hx) y (hTS hy) z (hTS hz)

lemma ColN.mono {G : SimpleGraph (Fin n)} {S : Finset (Fin n)} {a b : ℕ} (h : ColN G S a)
    (hab : a ≤ b) : ColN G S b := by
  obtain ⟨c, hc, hp⟩ := h
  exact ⟨c, fun v hv => lt_of_lt_of_le (hc v hv) hab, hp⟩

lemma ColN.sub {G : SimpleGraph (Fin n)} {S T : Finset (Fin n)} {k : ℕ} (h : ColN G S k)
    (hTS : T ⊆ S) : ColN G T k := by
  obtain ⟨c, hc, hp⟩ := h
  exact ⟨c, fun v hv => hc v (hTS hv), fun a ha b hb => hp a (hTS ha) b (hTS hb)⟩

lemma colN_empty {G : SimpleGraph (Fin n)} {k : ℕ} : ColN G ∅ k :=
  ⟨fun _ => 0, fun v hv => absurd hv (Finset.notMem_empty v),
    fun a ha => absurd ha (Finset.notMem_empty a)⟩

lemma chiGe_of_not {G : SimpleGraph (Fin n)} {A : Finset (Fin n)} {r : ℕ} (hr : 1 ≤ r)
    (h : ¬ ColN G A (r - 1)) : ChiGe G A r := by
  intro m hm
  by_contra hlt
  exact h (hm.mono (by omega))

lemma not_of_chiGe {G : SimpleGraph (Fin n)} {A : Finset (Fin n)} {r : ℕ} (hr : 1 ≤ r)
    (h : ChiGe G A r) : ¬ ColN G A (r - 1) := by
  intro hc
  have := h _ hc
  omega

lemma colN_union {G : SimpleGraph (Fin n)} {X Y : Finset (Fin n)} {a b : ℕ} (hX : ColN G X a)
    (hY : ColN G Y b) : ColN G (X ∪ Y) (a + b) := by
  obtain ⟨c, hc, hp⟩ := hX
  obtain ⟨d, hd, hq⟩ := hY
  refine ⟨fun v => if v ∈ X then c v else a + d v, ?_, ?_⟩
  · intro v hv
    show (if v ∈ X then c v else a + d v) < a + b
    by_cases h : v ∈ X
    · rw [if_pos h]; have := hc v h; omega
    · rw [if_neg h]
      have := hd v ((Finset.mem_union.mp hv).resolve_left h); omega
  · intro x hx y hy hxy
    show (if x ∈ X then c x else a + d x) ≠ (if y ∈ X then c y else a + d y)
    by_cases h1 : x ∈ X <;> by_cases h2 : y ∈ X
    · rw [if_pos h1, if_pos h2]; exact hp x h1 y h2 hxy
    · rw [if_pos h1, if_neg h2]; have := hc x h1; omega
    · rw [if_neg h1, if_pos h2]; have := hc y h2; omega
    · rw [if_neg h1, if_neg h2]
      have := hq x ((Finset.mem_union.mp hx).resolve_left h1) y
        ((Finset.mem_union.mp hy).resolve_left h2) hxy
      omega

lemma rank_lt {α : Type*} [LinearOrder α] {R : Finset α} {a b : α} (ha : a ∈ R) (h : a < b) :
    (R.filter (· < a)).card < (R.filter (· < b)).card := by
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
  · intro x hx
    rw [Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, lt_trans hx.2 h⟩
  · intro e
    have : a ∈ R.filter (· < b) := Finset.mem_filter.mpr ⟨ha, h⟩
    rw [← e, Finset.mem_filter] at this
    exact lt_irrefl _ this.2

/-- A proper map into a finset `R` gives a colouring with `R.card` colours. -/
lemma colN_of_map {α : Type*} [LinearOrder α] {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    {R : Finset α} (f : Fin n → α) (hf : ∀ x ∈ S, f x ∈ R)
    (hp : ∀ a ∈ S, ∀ b ∈ S, G.Adj a b → f a ≠ f b) : ColN G S R.card := by
  refine ⟨fun v => (R.filter (· < f v)).card, ?_, ?_⟩
  · intro v hv
    apply Finset.card_lt_card
    exact Finset.filter_ssubset.mpr ⟨f v, hf v hv, lt_irrefl _⟩
  · intro a ha b hb hab heq
    have heq' : (R.filter (· < f a)).card = (R.filter (· < f b)).card := heq
    apply hp a ha b hb hab
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have := rank_lt (hf a ha) h; omega
    · have := rank_lt (hf b hb) h; omega

lemma card_le_of_clique {G : SimpleGraph (Fin n)} {K : Finset (Fin n)} {m : ℕ}
    (hK : IsClq G K) (h : ColN G K m) : K.card ≤ m := by
  obtain ⟨c, hc, hp⟩ := h
  have := Finset.card_le_card_of_injOn c (t := Finset.range m)
    (fun a ha => Finset.mem_range.mpr (hc a ha))
    (by
      intro a ha b hb e
      by_contra hne
      exact hp a ha b hb (hK a ha b hb hne) e)
  simpa using this

/-- In a graph with `α ≤ 2`, `|X| ≤ 2 χ(G[X])`. -/
lemma card_le_two_mul {G : SimpleGraph (Fin n)} {S X : Finset (Fin n)} (hα : Alpha2 G S)
    (hXS : X ⊆ S) {m : ℕ} (h : ColN G X m) : X.card ≤ 2 * m := by
  obtain ⟨c, hc, hp⟩ := h
  have h1 := Finset.card_le_mul_card_image X 2 (f := c) (by
    intro b _
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨x, y, z, hx, hy, hz, hxy, hxz, hyz⟩ := Finset.two_lt_card_iff.mp hlt
    rw [Finset.mem_filter] at hx hy hz
    rcases hα x (hXS hx.1) y (hXS hy.1) z (hXS hz.1) hxy hyz hxz with h | h | h
    · exact hp x hx.1 y hy.1 h (hx.2.trans hy.2.symm)
    · exact hp y hy.1 z hz.1 h (hy.2.trans hz.2.symm)
    · exact hp x hx.1 z hz.1 h (hx.2.trans hz.2.symm))
  have h2 : (X.image c).card ≤ m := by
    have : X.image c ⊆ Finset.range m := by
      intro b hb
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hb
      exact Finset.mem_range.mpr (hc x hx)
    simpa using Finset.card_le_card this
  omega

/-- A colouring of the join `X ∪ Y` splits into colourings of `X` and `Y`. -/
lemma join_split {G : SimpleGraph (Fin n)} {X Y : Finset (Fin n)}
    (hXY : ∀ x ∈ X, ∀ y ∈ Y, G.Adj x y) {m : ℕ} (h : ColN G (X ∪ Y) m) :
    ∃ a b, a + b ≤ m ∧ ColN G X a ∧ ColN G Y b := by
  obtain ⟨c, hc, hp⟩ := h
  refine ⟨(X.image c).card, (Y.image c).card, ?_, ?_, ?_⟩
  · have hdisj : Disjoint (X.image c) (Y.image c) := by
      rw [Finset.disjoint_left]
      intro a ha hb
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hb
      exact hp x (Finset.mem_union_left _ hx) y (Finset.mem_union_right _ hy) (hXY x hx y hy)
        hyx.symm
    have hsub : X.image c ∪ Y.image c ⊆ Finset.range m := by
      intro a ha
      rcases Finset.mem_union.mp ha with ha | ha
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
        exact Finset.mem_range.mpr (hc x (Finset.mem_union_left _ hx))
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
        exact Finset.mem_range.mpr (hc x (Finset.mem_union_right _ hx))
    have := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_range] at this
    exact this
  · exact colN_of_map c (fun x hx => Finset.mem_image_of_mem c hx)
      (fun a ha b hb => hp a (Finset.mem_union_left _ ha) b (Finset.mem_union_left _ hb))
  · exact colN_of_map c (fun x hx => Finset.mem_image_of_mem c hx)
      (fun a ha b hb => hp a (Finset.mem_union_right _ ha) b (Finset.mem_union_right _ hb))

lemma colN_of_erase {G : SimpleGraph (Fin n)} {T : Finset (Fin n)} {v : Fin n} {m : ℕ}
    (_hv : v ∈ T) (h : ColN G (T.erase v) m) : ColN G T (m + 1) := by
  obtain ⟨c, hc, hp⟩ := h
  refine ⟨Function.update c v m, ?_, ?_⟩
  · intro x hx
    by_cases hxv : x = v
    · rw [hxv, Function.update_self]; omega
    · rw [Function.update_of_ne hxv]
      have := hc x (Finset.mem_erase.mpr ⟨hxv, hx⟩); omega
  · intro a ha b hb hab
    by_cases hav : a = v <;> by_cases hbv : b = v
    · exact absurd (hav.trans hbv.symm) hab.ne
    · rw [hav, Function.update_self, Function.update_of_ne hbv]
      have := hc b (Finset.mem_erase.mpr ⟨hbv, hb⟩); omega
    · rw [hbv, Function.update_self, Function.update_of_ne hav]
      have := hc a (Finset.mem_erase.mpr ⟨hav, ha⟩); omega
    · rw [Function.update_of_ne hav, Function.update_of_ne hbv]
      exact hp a (Finset.mem_erase.mpr ⟨hav, ha⟩) b (Finset.mem_erase.mpr ⟨hbv, hb⟩) hab

/-- A proper colouring with values `< k + 1` that never uses the value `i0 ≤ k` compresses to `k`
colours. -/
lemma colN_compress (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (g : Fin n → ℕ) (k i0 : ℕ)
    (hi0 : i0 ≤ k) (hlt : ∀ v ∈ S, g v < k + 1) (hne : ∀ v ∈ S, g v ≠ i0)
    (hp : ∀ a ∈ S, ∀ b ∈ S, G.Adj a b → g a ≠ g b) : ColN G S k := by
  refine ⟨fun v => if g v < i0 then g v else g v - 1, ?_, ?_⟩
  · intro v hv
    have := hlt v hv
    have := hne v hv
    dsimp only
    split_ifs <;> omega
  · intro a ha b hb hab
    have h1 := hp a ha b hb hab
    have := hne a ha
    have := hne b hb
    dsimp only
    split_ifs <;> omega

/-- A minimal non-`m`-colourable subset is vertex-critical. -/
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

/-! ## Pairings: colourings of `α ≤ 2` graphs as matchings of the complement -/

/-- An involution on `Fin n`, supported on `S`, pairing only non-adjacent vertices. -/
def IsPair (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (p : Fin n → Fin n) : Prop :=
  (∀ x, p (p x) = x) ∧ (∀ x, x ∉ S → p x = x) ∧ (∀ x, p x ≠ x → ¬ G.Adj x (p x))

/-- Exposed (unpaired) vertices. -/
def Expo (S : Finset (Fin n)) (p : Fin n → Fin n) : Finset (Fin n) := S.filter (fun x => p x = x)

lemma IsPair.mem {G : SimpleGraph (Fin n)} {S : Finset (Fin n)} {p : Fin n → Fin n}
    (hp : IsPair G S p) {x : Fin n} (hx : x ∈ S) : p x ∈ S := by
  by_contra h
  have := hp.2.1 _ h
  rw [hp.1 x] at this
  exact h (by rw [← this]; exact hx)

lemma pair_card {G : SimpleGraph (Fin n)} {S : Finset (Fin n)} {p : Fin n → Fin n}
    (hp : IsPair G S p) :
    2 * (S.filter (fun x => x ≤ p x)).card = S.card + (Expo S p).card := by
  set L := S.filter (fun x => x < p x) with hL
  set U := S.filter (fun x => p x < x) with hU
  have hR : S.filter (fun x => x ≤ p x) = Expo S p ∪ L := by
    ext x
    simp only [Expo, L, Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hx, h⟩
      rcases lt_or_eq_of_le h with h' | h'
      · exact Or.inr ⟨hx, h'⟩
      · exact Or.inl ⟨hx, h'.symm⟩
    · rintro (⟨hx, h⟩ | ⟨hx, h⟩)
      · exact ⟨hx, le_of_eq h.symm⟩
      · exact ⟨hx, h.le⟩
  have hdisj1 : Disjoint (Expo S p) L := by
    rw [Finset.disjoint_left]
    intro x hx hxL
    simp only [Expo, L, Finset.mem_filter] at hx hxL
    rw [hx.2] at hxL
    exact lt_irrefl _ hxL.2
  have hS : S = (Expo S p ∪ L) ∪ U := by
    ext x
    simp only [Expo, L, U, Finset.mem_filter, Finset.mem_union]
    constructor
    · intro hx
      rcases lt_trichotomy x (p x) with h | h | h
      · exact Or.inl (Or.inr ⟨hx, h⟩)
      · exact Or.inl (Or.inl ⟨hx, h.symm⟩)
      · exact Or.inr ⟨hx, h⟩
    · rintro ((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩) <;> exact hx
  have hdisj2 : Disjoint (Expo S p ∪ L) U := by
    rw [Finset.disjoint_left]
    intro x hx hxU
    simp only [Expo, L, U, Finset.mem_filter, Finset.mem_union] at hx hxU
    rcases hx with ⟨_, h⟩ | ⟨_, h⟩
    · rw [h] at hxU; exact lt_irrefl _ hxU.2
    · exact lt_asymm h hxU.2
  have hLU : L.card = U.card := by
    apply Finset.card_bij (fun x _ => p x)
    · intro x hx
      simp only [L, U, Finset.mem_filter] at hx ⊢
      exact ⟨hp.mem hx.1, by rw [hp.1 x]; exact hx.2⟩
    · intro a _ b _ e
      have := congrArg p e
      rwa [hp.1 a, hp.1 b] at this
    · intro y hy
      simp only [U, Finset.mem_filter] at hy
      refine ⟨p y, ?_, hp.1 y⟩
      simp only [L, Finset.mem_filter]
      exact ⟨hp.mem hy.1, by rw [hp.1 y]; exact hy.2⟩
  have hc := congrArg Finset.card hS
  rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1] at hc
  rw [hR, Finset.card_union_of_disjoint hdisj1]
  omega

lemma colN_of_pair {G : SimpleGraph (Fin n)} {S : Finset (Fin n)} {p : Fin n → Fin n}
    (hp : IsPair G S p) : ColN G S (S.filter (fun x => x ≤ p x)).card := by
  apply colN_of_map (fun x => min x (p x))
  · intro x hx
    simp only [Finset.mem_filter]
    refine ⟨?_, ?_⟩
    · rcases min_choice x (p x) with h | h <;> rw [h]
      · exact hx
      · exact hp.mem hx
    · rcases le_total x (p x) with h | h
      · rw [min_eq_left h]; exact h
      · rw [min_eq_right h, hp.1 x]; exact h
  · intro a _ b _ hab heq
    have heq' : min a (p a) = min b (p b) := heq
    have hne : a ≠ b := hab.ne
    rcases min_choice a (p a) with h1 | h1 <;> rcases min_choice b (p b) with h2 | h2 <;>
      rw [h1, h2] at heq'
    · exact hne heq'
    · have hpa : p a = b := by rw [heq', hp.1 b]
      exact hp.2.2 a (by rw [hpa]; exact hne.symm) (by rw [hpa]; exact hab)
    · have hpb : p b = a := by rw [← heq', hp.1 a]
      exact hp.2.2 b (by rw [hpb]; exact hne) (by rw [hpb]; exact hab.symm)
    · have := congrArg p heq'
      rw [hp.1 a, hp.1 b] at this
      exact hne this

lemma pair_of_colN {G : SimpleGraph (Fin n)} {S : Finset (Fin n)} (hα : Alpha2 G S) {m : ℕ}
    (h : ColN G S m) : ∃ p, IsPair G S p ∧ S.card + (Expo S p).card ≤ 2 * m := by
  obtain ⟨c, hc, hpr⟩ := h
  have huniq : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, y ≠ x → c y = c x → z ≠ x → c z = c x → y = z := by
    intro x hx y hy z hz hyx hcy hzx hcz
    by_contra hyz
    rcases hα x hx y hy z hz hyx.symm hyz hzx.symm with h | h | h
    · exact hpr x hx y hy h hcy.symm
    · exact hpr y hy z hz h (hcy.trans hcz.symm)
    · exact hpr x hx z hz h hcz.symm
  have hex : ∀ x, ∃ y : Fin n,
      ((x ∈ S ∧ ∃ z ∈ S, z ≠ x ∧ c z = c x) → y ∈ S ∧ y ≠ x ∧ c y = c x) ∧
      (¬ (x ∈ S ∧ ∃ z ∈ S, z ≠ x ∧ c z = c x) → y = x) := by
    intro x
    by_cases h : x ∈ S ∧ ∃ z ∈ S, z ≠ x ∧ c z = c x
    · obtain ⟨y, hy⟩ := h.2
      exact ⟨y, fun _ => hy, fun h' => absurd h h'⟩
    · exact ⟨x, fun h' => absurd h' h, fun _ => rfl⟩
  choose p hp1 hp2 using hex
  -- `p x` is the unique mate of `x` when it has one
  have hmate : ∀ x ∈ S, ∀ y ∈ S, y ≠ x → c y = c x → p x = y := by
    intro x hx y hy hyx hcy
    obtain ⟨h1, h2, h3⟩ := hp1 x ⟨hx, y, hy, hyx, hcy⟩
    exact huniq x hx _ h1 y hy h2 h3 hyx hcy
  have hpair : IsPair G S p := by
    refine ⟨?_, ?_, ?_⟩
    · intro x
      by_cases h : x ∈ S ∧ ∃ z ∈ S, z ≠ x ∧ c z = c x
      · obtain ⟨h1, h2, h3⟩ := hp1 x h
        exact hmate (p x) h1 x h.1 (Ne.symm h2) h3.symm
      · rw [hp2 x h, hp2 x h]
    · intro x hx
      exact hp2 x (fun h => hx h.1)
    · intro x hne
      by_cases h : x ∈ S ∧ ∃ z ∈ S, z ≠ x ∧ c z = c x
      · obtain ⟨h1, _, h3⟩ := hp1 x h
        exact fun hadj => hpr x h.1 (p x) h1 hadj h3.symm
      · exact absurd (hp2 x h) hne
  refine ⟨p, hpair, ?_⟩
  have hR : (S.filter (fun x => x ≤ p x)).card ≤ m := by
    have := Finset.card_le_card_of_injOn c (s := S.filter (fun x => x ≤ p x))
      (t := Finset.range m)
      (fun a ha => Finset.mem_range.mpr (hc a (Finset.mem_filter.mp ha).1))
      (by
        intro a ha b hb e
        have ha' := Finset.mem_filter.mp ha
        have hb' := Finset.mem_filter.mp hb
        by_contra hab
        have h1 := hmate a ha'.1 b hb'.1 (Ne.symm hab) e.symm
        have h2 := hmate b hb'.1 a ha'.1 hab e
        have := ha'.2
        have := hb'.2
        rw [h1] at ha'
        rw [h2] at hb'
        exact hab (le_antisymm ha'.2 hb'.2))
    simpa using this
  have := pair_card hpair
  omega

lemma pair_lower {G : SimpleGraph (Fin n)} {S : Finset (Fin n)} {p : Fin n → Fin n} {k : ℕ}
    (hnot : ¬ ColN G S (k - 1)) (hk : 1 ≤ k) (hp : IsPair G S p) :
    2 * k ≤ S.card + (Expo S p).card := by
  have h := colN_of_pair hp
  have hc := pair_card hp
  by_contra hlt
  apply hnot
  apply h.mono
  omega

lemma pair_exposing {G : SimpleGraph (Fin n)} {S : Finset (Fin n)} (hα : Alpha2 G S) {k : ℕ}
    (hk : 1 ≤ k) {v : Fin n} (hv : v ∈ S) (hcrit : ColN G (S.erase v) (k - 1)) :
    ∃ p, IsPair G S p ∧ v ∈ Expo S p ∧ S.card + (Expo S p).card ≤ 2 * k := by
  obtain ⟨p, hp, hcnt⟩ := pair_of_colN (alpha2_mono hα (Finset.erase_subset v S)) hcrit
  have hpv : p v = v := hp.2.1 v (Finset.notMem_erase v S)
  refine ⟨p, ⟨hp.1, fun x hx => hp.2.1 x (fun h => hx (Finset.mem_of_mem_erase h)), hp.2.2⟩,
    Finset.mem_filter.mpr ⟨hv, hpv⟩, ?_⟩
  have hE : Expo S p = insert v (Expo (S.erase v) p) := by
    ext x
    simp only [Expo, Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro ⟨hx, hpx⟩
      by_cases hxv : x = v
      · exact Or.inl hxv
      · exact Or.inr ⟨⟨hxv, hx⟩, hpx⟩
    · rintro (hxv | ⟨⟨_, hx⟩, hpx⟩)
      · rw [hxv]; exact ⟨hv, hpv⟩
      · exact ⟨hx, hpx⟩
  have hvE : v ∉ Expo (S.erase v) p := fun h => Finset.notMem_erase v S (Finset.mem_filter.mp h).1
  rw [hE, Finset.card_insert_of_notMem hvE]
  have := Finset.card_erase_of_mem hv
  have := Finset.card_pos.mpr ⟨v, hv⟩
  omega

lemma isPair_mix {G : SimpleGraph (Fin n)} {S : Finset (Fin n)} {p q : Fin n → Fin n}
    (hp : IsPair G S p) (hq : IsPair G S q) (O : Finset (Fin n))
    (hO : ∀ x ∈ O, p x ∈ O ∧ q x ∈ O) :
    IsPair G S (fun x => if x ∈ O then p x else q x) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ O
    · show (if (if x ∈ O then p x else q x) ∈ O then p (if x ∈ O then p x else q x)
        else q (if x ∈ O then p x else q x)) = x
      rw [if_pos hx, if_pos (hO x hx).1, hp.1 x]
    · have hqx : q x ∉ O := fun h => hx (by have := (hO _ h).2; rwa [hq.1 x] at this)
      show (if (if x ∈ O then p x else q x) ∈ O then p (if x ∈ O then p x else q x)
        else q (if x ∈ O then p x else q x)) = x
      rw [if_neg hx, if_neg hqx, hq.1 x]
  · intro x hx
    show (if x ∈ O then p x else q x) = x
    by_cases h : x ∈ O
    · rw [if_pos h, hp.2.1 x hx]
    · rw [if_neg h, hq.2.1 x hx]
  · intro x hne
    have hne' : (if x ∈ O then p x else q x) ≠ x := hne
    show ¬ G.Adj x (if x ∈ O then p x else q x)
    by_cases h : x ∈ O
    · rw [if_pos h] at hne' ⊢; exact hp.2.2 x hne'
    · rw [if_neg h] at hne' ⊢; exact hq.2.2 x hne'

lemma expo_mix_card (S O : Finset (Fin n)) (p q : Fin n → Fin n) :
    (Expo S (fun x => if x ∈ O then p x else q x)).card +
      (Expo S (fun x => if x ∈ O then q x else p x)).card =
      (Expo S p).card + (Expo S q).card := by
  have key : ∀ r : Fin n → Fin n, (Expo S r).card =
      ((Expo S r).filter (· ∈ O)).card + ((Expo S r).filter (fun x => ¬ x ∈ O)).card :=
    fun r => (Finset.card_filter_add_card_filter_not _).symm
  have e1 : ∀ r1 r2 : Fin n → Fin n,
      (Expo S (fun x => if x ∈ O then r1 x else r2 x)).filter (· ∈ O) =
        (Expo S r1).filter (· ∈ O) := by
    intro r1 r2
    ext x
    simp only [Expo, Finset.mem_filter]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; rw [if_pos h3] at h2; exact ⟨⟨h1, h2⟩, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, by rw [if_pos h3]; exact h2⟩, h3⟩
  have e2 : ∀ r1 r2 : Fin n → Fin n,
      (Expo S (fun x => if x ∈ O then r1 x else r2 x)).filter (fun x => ¬ x ∈ O) =
        (Expo S r2).filter (fun x => ¬ x ∈ O) := by
    intro r1 r2
    ext x
    simp only [Expo, Finset.mem_filter]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; rw [if_neg h3] at h2; exact ⟨⟨h1, h2⟩, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨h1, by rw [if_neg h3]; exact h2⟩, h3⟩
  have h1 := key (fun x => if x ∈ O then p x else q x)
  have h2 := key (fun x => if x ∈ O then q x else p x)
  have h3 := key p
  have h4 := key q
  rw [e1, e2] at h1 h2
  omega

lemma opt_mix {G : SimpleGraph (Fin n)} {S : Finset (Fin n)} {k : ℕ} (hk : 1 ≤ k)
    (hnot : ¬ ColN G S (k - 1)) {p q : Fin n → Fin n} (hp : IsPair G S p) (hq : IsPair G S q)
    (hpc : S.card + (Expo S p).card ≤ 2 * k) (hqc : S.card + (Expo S q).card ≤ 2 * k)
    (O : Finset (Fin n)) (hO : ∀ x ∈ O, p x ∈ O ∧ q x ∈ O) :
    IsPair G S (fun x => if x ∈ O then p x else q x) ∧
      S.card + (Expo S (fun x => if x ∈ O then p x else q x)).card ≤ 2 * k := by
  have h1 := isPair_mix hp hq O hO
  have h2 := isPair_mix hq hp O (fun x hx => ⟨(hO x hx).2, (hO x hx).1⟩)
  have h3 := pair_lower hnot hk h2
  have h4 := expo_mix_card S O p q
  exact ⟨h1, by omega⟩

lemma augment {G : SimpleGraph (Fin n)} {S : Finset (Fin n)} {p : Fin n → Fin n}
    (hp : IsPair G S p) {u v : Fin n} (hu : u ∈ Expo S p) (hv : v ∈ Expo S p) (huv : u ≠ v)
    (hn : ¬ G.Adj u v) :
    ∃ p', IsPair G S p' ∧ (Expo S p').card + 2 ≤ (Expo S p).card := by
  have hu' := Finset.mem_filter.mp hu
  have hv' := Finset.mem_filter.mp hv
  let p' : Fin n → Fin n := fun x => if x = u then v else if x = v then u else p x
  have hpu : p' u = v := by
    show (if u = u then v else if u = v then u else p u) = v
    rw [if_pos rfl]
  have hpv : p' v = u := by
    show (if v = u then v else if v = v then u else p v) = u
    rw [if_neg (Ne.symm huv), if_pos rfl]
  have hpo : ∀ x, x ≠ u → x ≠ v → p' x = p x := by
    intro x h1 h2
    show (if x = u then v else if x = v then u else p x) = p x
    rw [if_neg h1, if_neg h2]
  have hpxu : ∀ x, x ≠ u → p x ≠ u := by
    intro x hx e; apply hx; rw [← hp.1 x, e, hu'.2]
  have hpxv : ∀ x, x ≠ v → p x ≠ v := by
    intro x hx e; apply hx; rw [← hp.1 x, e, hv'.2]
  refine ⟨p', ⟨?_, ?_, ?_⟩, ?_⟩
  · intro x
    by_cases h1 : x = u
    · rw [h1, hpu, hpv]
    · by_cases h2 : x = v
      · rw [h2, hpv, hpu]
      · rw [hpo x h1 h2, hpo (p x) (hpxu x h1) (hpxv x h2), hp.1 x]
  · intro x hx
    have h1 : x ≠ u := fun e => hx (e ▸ hu'.1)
    have h2 : x ≠ v := fun e => hx (e ▸ hv'.1)
    rw [hpo x h1 h2, hp.2.1 x hx]
  · intro x hne
    by_cases h1 : x = u
    · rw [h1, hpu]; exact hn
    · by_cases h2 : x = v
      · rw [h2, hpv]; exact fun h => hn h.symm
      · rw [hpo x h1 h2] at hne ⊢; exact hp.2.2 x hne
  · have hsub : Expo S p' ⊆ ((Expo S p).erase u).erase v := by
      intro x hx
      have hx' := Finset.mem_filter.mp hx
      have h1 : x ≠ u := by
        rintro rfl; rw [hpu] at hx'; exact huv hx'.2.symm
      have h2 : x ≠ v := by
        rintro rfl; rw [hpv] at hx'; exact huv hx'.2
      rw [hpo x h1 h2] at hx'
      exact Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, Finset.mem_filter.mpr hx'⟩⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm huv, hv⟩),
      Finset.card_erase_of_mem hu] at this
    have := Finset.card_pos.mpr ⟨u, hu⟩
    have : 1 < (Expo S p).card := by
      have h12 : ({u, v} : Finset (Fin n)) ⊆ Expo S p := by
        intro x hx
        rw [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact hu
        · exact hv
      have := Finset.card_le_card h12
      rw [Finset.card_pair huv] at this
      omega
    omega


/-! ## Alternating orbits of two pairings -/

section Orbit

variable (p q : Fin n → Fin n)

/-- The orbit of `v` under `p ∘ q`. -/
noncomputable def orb (v : Fin n) : Finset (Fin n) := Finset.univ.filter (fun x => ∃ i, (p ∘ q)^[i] v = x)

variable {p q}

lemma mem_orb {v x : Fin n} : x ∈ orb p q v ↔ ∃ i, (p ∘ q)^[i] v = x := by
  simp [orb]

lemma orb_self (v : Fin n) : v ∈ orb p q v := mem_orb.mpr ⟨0, rfl⟩

lemma comp_inv (hp : ∀ x, p (p x) = x) (hq : ∀ x, q (q x) = x) (x : Fin n) :
    (p ∘ q) ((q ∘ p) x) = x := by
  simp only [Function.comp_apply, hq, hp]

lemma iter_p (hp : ∀ x, p (p x) = x) {v : Fin n} (hv : p v = v) :
    ∀ i, p ((p ∘ q)^[i] v) = (q ∘ p)^[i] v := by
  intro i
  induction i with
  | zero => simpa using hv
  | succ i ih =>
    rw [Function.iterate_succ_apply' (p ∘ q), Function.iterate_succ_apply' (q ∘ p), ← ih]
    simp only [Function.comp_apply, hp]

lemma iter_q (hp : ∀ x, p (p x) = x) {v : Fin n} (hv : p v = v) (i : ℕ) :
    q ((p ∘ q)^[i] v) = (q ∘ p)^[i + 1] v := by
  rw [Function.iterate_succ_apply' (q ∘ p), ← iter_p hp hv i]
  simp only [Function.comp_apply, hp]

lemma iter_inv (hp : ∀ x, p (p x) = x) (hq : ∀ x, q (q x) = x) :
    ∀ i x, (p ∘ q)^[i] ((q ∘ p)^[i] x) = x := by
  intro i
  induction i with
  | zero => intro x; rfl
  | succ i ih =>
    intro x
    rw [Function.iterate_succ_apply (p ∘ q), Function.iterate_succ_apply' (q ∘ p),
      comp_inv hp hq]
    exact ih x

lemma exists_period (hp : ∀ x, p (p x) = x) (hq : ∀ x, q (q x) = x) :
    ∃ N, 0 < N ∧ ∀ x, (p ∘ q)^[N] x = x := by
  let e : Equiv.Perm (Fin n) :=
    ⟨p ∘ q, q ∘ p, fun x => by simp only [Function.comp_apply, hp, hq],
      fun x => by simp only [Function.comp_apply, hp, hq]⟩
  refine ⟨orderOf e, orderOf_pos e, fun x => ?_⟩
  have h := pow_orderOf_eq_one e
  have h2 : (e ^ orderOf e) x = x := by rw [h]; rfl
  rw [Equiv.Perm.coe_pow] at h2
  exact h2

lemma psi_iter (hp : ∀ x, p (p x) = x) (hq : ∀ x, q (q x) = x) {N : ℕ} (hN : 0 < N)
    (hper : ∀ x, (p ∘ q)^[N] x = x) :
    ∀ i x, (q ∘ p)^[i] x = (p ∘ q)^[(N - 1) * i] x := by
  have key : ∀ x, (q ∘ p) x = (p ∘ q)^[N - 1] x := by
    intro x
    have h1 := hper ((q ∘ p) x)
    rw [show N = (N - 1) + 1 by omega, Function.iterate_add_apply, Function.iterate_one,
      comp_inv hp hq] at h1
    exact h1.symm
  intro i
  induction i with
  | zero => intro x; simp
  | succ i ih =>
    intro x
    rw [Function.iterate_succ_apply' (q ∘ p), ih, key, ← Function.iterate_add_apply]
    congr 1
    ring

lemma orb_closed (hp : ∀ x, p (p x) = x) (hq : ∀ x, q (q x) = x) {v : Fin n} (hv : p v = v) :
    ∀ x ∈ orb p q v, p x ∈ orb p q v ∧ q x ∈ orb p q v := by
  obtain ⟨N, hN, hper⟩ := exists_period hp hq
  intro x hx
  obtain ⟨i, rfl⟩ := mem_orb.mp hx
  refine ⟨mem_orb.mpr ⟨(N - 1) * i, ?_⟩, mem_orb.mpr ⟨(N - 1) * (i + 1), ?_⟩⟩
  · rw [iter_p hp hv, psi_iter hp hq hN hper]
  · rw [iter_q (q := q) hp hv, psi_iter hp hq hN hper]

lemma orb_trans (hp : ∀ x, p (p x) = x) (hq : ∀ x, q (q x) = x) {v u x : Fin n}
    (hxv : x ∈ orb p q v) (hxu : x ∈ orb p q u) : u ∈ orb p q v := by
  obtain ⟨N, hN, hper⟩ := exists_period hp hq
  obtain ⟨a, ha⟩ := mem_orb.mp hxv
  obtain ⟨b, hb⟩ := mem_orb.mp hxu
  refine mem_orb.mpr ⟨(N - 1) * b + a, ?_⟩
  have h1 : (q ∘ p)^[b] ((p ∘ q)^[b] u) = u := iter_inv hq hp b u
  rw [hb, ← ha, psi_iter hp hq hN hper, ← Function.iterate_add_apply] at h1
  exact h1

/-- **Parity in an alternating orbit**: an orbit of `p ∘ q` through a `p`-fixed point `v` contains
no second `p`-fixed point if it contains a `q`-fixed point. -/
lemma orb_parity (hp : ∀ x, p (p x) = x) (hq : ∀ x, q (q x) = x) {v u w : Fin n}
    (hv : p v = v) (hu : u ∈ orb p q v) (hpu : p u = u) (hw : w ∈ orb p q v) (hqw : q w = w) :
    u = v := by
  obtain ⟨i, rfl⟩ := mem_orb.mp hu
  obtain ⟨j, rfl⟩ := mem_orb.mp hw
  have hA : Function.IsPeriodicPt (p ∘ q) (i + i) v := by
    show (p ∘ q)^[i + i] v = v
    rw [Function.iterate_add_apply]
    conv_lhs => rw [← hpu, iter_p hp hv]
    exact iter_inv hp hq i v
  have hB : Function.IsPeriodicPt (p ∘ q) (j + 1 + j) v := by
    show (p ∘ q)^[j + 1 + j] v = v
    rw [Function.iterate_add_apply]
    conv_lhs => rw [← hqw, iter_q (q := q) hp hv]
    exact iter_inv hp hq (j + 1) v
  have h := (hB.mul_const i).sub (hA.mul_const j)
  have e : (j + 1 + j) * i - (i + i) * j = i := by
    rw [show (j + 1 + j) * i = i + (i + i) * j by ring]
    exact Nat.add_sub_cancel (n := i) (m := (i + i) * j)
  rw [e] at h
  exact h

end Orbit

/-! ## Gallai's lemma for `α ≤ 2` -/

/-- A walk of length `d` from `a` to `b` in the complement of `G`, inside `S`. -/
def CW (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (d : ℕ) (a b : Fin n) : Prop :=
  ∃ f : ℕ → Fin n, f 0 = a ∧ f d = b ∧
    ∀ i < d, f i ∈ S ∧ f (i + 1) ∈ S ∧ f i ≠ f (i + 1) ∧ ¬ G.Adj (f i) (f (i + 1))

lemma CW.extend {G : SimpleGraph (Fin n)} {S : Finset (Fin n)} {d : ℕ} {a x y : Fin n}
    (h : CW G S d a x) (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y) (hn : ¬ G.Adj x y) :
    CW G S (d + 1) a y := by
  obtain ⟨f, h0, hd, hst⟩ := h
  refine ⟨fun i => if i ≤ d then f i else y, ?_, ?_, ?_⟩
  · simp [h0]
  · simp
  · intro i hi
    by_cases hid : i < d
    · have := hst i hid
      simp only [show i ≤ d from hid.le, show i + 1 ≤ d from hid, if_true]
      exact this
    · obtain rfl : i = d := by omega
      simp only [le_refl, if_true, show ¬ (i + 1 ≤ i) by omega, if_false, hd]
      exact ⟨hx, hy, hxy, hn⟩

lemma reach_all {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    (hcon : ∀ S1 ⊆ S, S1.Nonempty → (S \ S1).Nonempty → ∃ x ∈ S1, ∃ y ∈ S \ S1, ¬ G.Adj x y)
    {a : Fin n} (ha : a ∈ S) : ∀ y ∈ S, ∃ d, CW G S d a y := by
  by_contra hno
  push Not at hno
  obtain ⟨y0, hy0, hy0n⟩ := hno
  have haS1 : a ∈ S.filter (fun y => ∃ d, CW G S d a y) :=
    Finset.mem_filter.mpr ⟨ha, 0, fun _ => a, rfl, rfl, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  obtain ⟨x, hx, y, hy, hxy⟩ := hcon (S.filter (fun y => ∃ d, CW G S d a y))
    (Finset.filter_subset _ _) ⟨a, haS1⟩
    ⟨y0, Finset.mem_sdiff.mpr ⟨hy0, fun h => by
      obtain ⟨_, d, hd⟩ := Finset.mem_filter.mp h
      exact hy0n d hd⟩⟩
  obtain ⟨hxS, d, hd⟩ := Finset.mem_filter.mp hx
  obtain ⟨hyS, hyn⟩ := Finset.mem_sdiff.mp hy
  have hne : x ≠ y := fun e => hyn (e ▸ hx)
  exact hyn (Finset.mem_filter.mpr ⟨hyS, d + 1, hd.extend hxS hyS hne hxy⟩)

/-- An optimal pairing exposing two distinct vertices at complement-distance `d`. -/
def Bad (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (k d : ℕ) : Prop :=
  ∃ p, (IsPair G S p ∧ S.card + (Expo S p).card ≤ 2 * k) ∧
    ∃ a ∈ Expo S p, ∃ b ∈ Expo S p, a ≠ b ∧ CW G S d a b

/-- **Gallai's lemma (graphs with `α ≤ 2`)**: a vertex-critical `k`-chromatic set `S` with
`α ≤ 2` and `|S| ≤ 2k - 2` is a join of two non-empty parts (its complement is disconnected). -/
theorem gallai {G : SimpleGraph (Fin n)} {S : Finset (Fin n)} {k : ℕ} (hk : 1 ≤ k)
    (hα : Alpha2 G S) (hnot : ¬ ColN G S (k - 1))
    (hcrit : ∀ v ∈ S, ColN G (S.erase v) (k - 1)) (hsmall : S.card + 2 ≤ 2 * k) :
    ∃ S1 ⊆ S, S1.Nonempty ∧ (S \ S1).Nonempty ∧ ∀ x ∈ S1, ∀ y ∈ S \ S1, G.Adj x y := by
  by_contra hcon
  have hcon' : ∀ S1 ⊆ S, S1.Nonempty → (S \ S1).Nonempty →
      ∃ x ∈ S1, ∃ y ∈ S \ S1, ¬ G.Adj x y := by
    intro S1 h1 h2 h3
    by_contra h
    push Not at h
    exact hcon ⟨S1, h1, h2, h3, h⟩
  have hSne : S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    apply hnot
    rw [h]
    exact colN_empty
  obtain ⟨v0, hv0⟩ := hSne
  have hex : ∃ d, Bad G S k d := by
    obtain ⟨p, hp, hv0E, hpc⟩ := pair_exposing hα hk hv0 (hcrit v0 hv0)
    have hlow := pair_lower hnot hk hp
    obtain ⟨b, hb, hbv⟩ := Finset.exists_mem_ne (show 1 < (Expo S p).card by omega) v0
    obtain ⟨d, hd⟩ := reach_all hcon' hv0 b (Finset.mem_filter.mp hb).1
    exact ⟨d, p, ⟨hp, hpc⟩, v0, hv0E, b, hb, hbv.symm, hd⟩
  have hmin : ∀ d' < Nat.find hex, ¬ Bad G S k d' := fun d' h => Nat.find_min hex h
  obtain ⟨p, ⟨hp, hpc⟩, u, hu, v, hv, huv, f, hf0, hfd, hfs⟩ := Nat.find_spec hex
  have hpu : p u = u := (Finset.mem_filter.mp hu).2
  have hpv : p v = v := (Finset.mem_filter.mp hv).2
  -- `d ≥ 2`
  have hd0 : Nat.find hex ≠ 0 := by
    intro h
    rw [h] at hfd
    exact huv (hf0.symm.trans hfd)
  have hstep0 : f 0 ∈ S ∧ f 1 ∈ S ∧ f 0 ≠ f 1 ∧ ¬ G.Adj (f 0) (f 1) := hfs 0 (by omega)
  have hd1 : Nat.find hex ≠ 1 := by
    intro h
    rw [h] at hfd
    rw [hf0, hfd] at hstep0
    obtain ⟨p', hp', hp'c⟩ := augment hp hu hv huv hstep0.2.2.2
    have := pair_lower hnot hk hp'
    omega
  have hw : f 1 ∈ S := hstep0.2.1
  have huw : u ≠ f 1 := by rw [← hf0]; exact hstep0.2.2.1
  have hCW1 : CW G S 1 u (f 1) := ⟨f, hf0, rfl, fun i hi => hfs i (by omega)⟩
  have hCWd : CW G S (Nat.find hex - 1) (f 1) v := by
    refine ⟨fun i => f (i + 1), rfl, ?_, fun i hi => hfs (i + 1) (by omega)⟩
    show f (Nat.find hex - 1 + 1) = v
    rw [Nat.sub_add_cancel (by omega)]
    exact hfd
  have hwv : f 1 ≠ v := by
    intro hwv
    exact hmin 1 (by omega) ⟨p, ⟨hp, hpc⟩, u, hu, v, hv, huv, f, hf0, hwv,
      fun i hi => hfs i (by omega)⟩
  -- an optimal pairing `q` exposing `w = f 1`
  obtain ⟨q, hq, hwq, hqc⟩ := pair_exposing hα hk hw (hcrit (f 1) hw)
  have hqw : q (f 1) = f 1 := (Finset.mem_filter.mp hwq).2
  by_cases hwO : f 1 ∈ orb p q v
  · by_cases huO : u ∈ orb p q v
    · exact huv (orb_parity hp.1 hq.1 hpv huO hpu hwO hqw)
    · have hwO' : f 1 ∉ orb p q u := fun h => huO (orb_trans hp.1 hq.1 hwO h)
      obtain ⟨hr, hrc⟩ := opt_mix hk hnot hp hq hpc hqc (orb p q u) (orb_closed hp.1 hq.1 hpu)
      have hEu : u ∈ Expo S (fun x => if x ∈ orb p q u then p x else q x) := by
        refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).1, ?_⟩
        show (if u ∈ orb p q u then p u else q u) = u
        rw [if_pos (orb_self u), hpu]
      have hEw : f 1 ∈ Expo S (fun x => if x ∈ orb p q u then p x else q x) := by
        refine Finset.mem_filter.mpr ⟨hw, ?_⟩
        show (if f 1 ∈ orb p q u then p (f 1) else q (f 1)) = f 1
        rw [if_neg hwO', hqw]
      exact hmin 1 (by omega) ⟨_, ⟨hr, hrc⟩, u, hEu, f 1, hEw, huw, hCW1⟩
  · obtain ⟨hr, hrc⟩ := opt_mix hk hnot hp hq hpc hqc (orb p q v) (orb_closed hp.1 hq.1 hpv)
    have hEv : v ∈ Expo S (fun x => if x ∈ orb p q v then p x else q x) := by
      refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hv).1, ?_⟩
      show (if v ∈ orb p q v then p v else q v) = v
      rw [if_pos (orb_self v), hpv]
    have hEw : f 1 ∈ Expo S (fun x => if x ∈ orb p q v then p x else q x) := by
      refine Finset.mem_filter.mpr ⟨hw, ?_⟩
      show (if f 1 ∈ orb p q v then p (f 1) else q (f 1)) = f 1
      rw [if_neg hwO, hqw]
    exact hmin (Nat.find hex - 1) (by omega) ⟨_, ⟨hr, hrc⟩, f 1, hEw, v, hEv, hwv, hCWd⟩


/-! ## The splitting argument -/

/-- **Large case** (`|S| ≥ 2(s + t - 1) - 1`): an elementary split, using only `|X| ≤ 2 χ(G[X])`. -/
lemma elem_split {G : SimpleGraph (Fin n)} {S : Finset (Fin n)} (hα : Alpha2 G S) {s t : ℕ}
    (hs : 2 ≤ s) (ht : 2 ≤ t) (hbig : 2 * (s + t - 1) ≤ S.card + 1) :
    ∃ A ⊆ S, ∃ B ⊆ S, Disjoint A B ∧ ¬ ColN G A (s - 1) ∧ ¬ ColN G B (t - 1) := by
  by_cases hK : ∃ K ⊆ S, IsClq G K ∧ K.card = s
  · obtain ⟨K, hKS, hKcl, hKc⟩ := hK
    refine ⟨K, hKS, S \ K, Finset.sdiff_subset, Finset.disjoint_sdiff, ?_, ?_⟩
    · intro h
      have := card_le_of_clique hKcl h
      omega
    · intro h
      have h1 := card_le_two_mul hα Finset.sdiff_subset h
      have h2 := Finset.card_sdiff_of_subset hKS
      omega
  · push Not at hK
    have hSne : S.Nonempty := by
      rw [← Finset.card_pos]; omega
    obtain ⟨x, hx⟩ := hSne
    have hNbcl : IsClq G ((S.erase x).filter (fun y => ¬ G.Adj x y)) := by
      intro a ha b hb hab
      simp only [Finset.mem_filter, Finset.mem_erase] at ha hb
      rcases hα x hx a ha.1.2 b hb.1.2 (Ne.symm ha.1.1) hab (Ne.symm hb.1.1) with h | h | h
      · exact absurd h ha.2
      · exact h
      · exact absurd h hb.2
    have hNbc : ((S.erase x).filter (fun y => ¬ G.Adj x y)).card ≤ s - 1 := by
      by_contra hlt
      obtain ⟨K, hKN, hKc⟩ := Finset.exists_subset_card_eq
        (show s ≤ ((S.erase x).filter (fun y => ¬ G.Adj x y)).card by omega)
      exact hK K (hKN.trans ((Finset.filter_subset _ _).trans (Finset.erase_subset _ _)))
        (fun a ha b hb hab => hNbcl a (hKN ha) b (hKN hb) hab) hKc
    obtain ⟨A, hNA, hAS, hAc⟩ := Finset.exists_subsuperset_card_eq
      (s := (S.erase x).filter (fun y => ¬ G.Adj x y)) (t := S.erase x) (n := 2 * s - 1)
      (Finset.filter_subset _ _) (by omega) (by rw [Finset.card_erase_of_mem hx]; omega)
    have hxA : x ∉ A := fun h => Finset.notMem_erase x S (hAS h)
    have hAS' : A ⊆ S := hAS.trans (Finset.erase_subset _ _)
    refine ⟨A, hAS', S \ A, Finset.sdiff_subset, Finset.disjoint_sdiff, ?_, ?_⟩
    · intro h
      have := card_le_two_mul hα hAS' h
      omega
    · intro h
      have hxB : x ∈ S \ A := Finset.mem_sdiff.mpr ⟨hx, hxA⟩
      obtain ⟨c, hc, hp⟩ := h
      have hcomp : ColN G ((S \ A).erase x) (t - 2) := by
        apply colN_compress G ((S \ A).erase x) c (t - 2) (c x) (by have := hc x hxB; omega)
        · intro y hy
          have := hc y (Finset.mem_of_mem_erase hy)
          omega
        · intro y hy e
          obtain ⟨hyx, hyB⟩ := Finset.mem_erase.mp hy
          have hadj : G.Adj x y := by
            by_contra hn
            have : y ∈ (S.erase x).filter (fun y => ¬ G.Adj x y) := by
              simp only [Finset.mem_filter, Finset.mem_erase]
              exact ⟨⟨hyx, (Finset.mem_sdiff.mp hyB).1⟩, hn⟩
            exact (Finset.mem_sdiff.mp hyB).2 (hNA this)
          exact hp x hxB y hyB hadj e.symm
        · intro a ha b hb hab
          exact hp a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb) hab
      have h1 := card_le_two_mul hα ((Finset.erase_subset _ _).trans Finset.sdiff_subset) hcomp
      have h2 := Finset.card_erase_of_mem hxB
      have h3 := Finset.card_sdiff_of_subset hAS'
      omega

lemma join_lower {G : SimpleGraph (Fin n)} {X Y : Finset (Fin n)}
    (hXY : ∀ x ∈ X, ∀ y ∈ Y, G.Adj x y) {A1 A2 : Finset (Fin n)} (h1 : A1 ⊆ X) (h2 : A2 ⊆ Y)
    {r1 r2 : ℕ} (hA1 : ChiGe G A1 r1) (hA2 : ChiGe G A2 r2) : ChiGe G (A1 ∪ A2) (r1 + r2) := by
  intro m hm
  obtain ⟨a, b, hab, ha, hb⟩ := join_split (fun x hx y hy => hXY x (h1 hx) y (h2 hy)) hm
  have := hA1 a ha
  have := hA2 b hb
  omega

lemma split_colors {G : SimpleGraph (Fin n)} {Y : Finset (Fin n)} {a b : ℕ}
    (hY : ColN G Y (a + b)) (hYmin : ChiGe G Y (a + b)) :
    ∃ A2 ⊆ Y, ∃ B2 ⊆ Y, Disjoint A2 B2 ∧ ChiGe G A2 a ∧ ChiGe G B2 b := by
  obtain ⟨c, hc, hp⟩ := hY
  have hA : ColN G (Y.filter (fun x => c x < a)) a :=
    ⟨c, fun x hx => (Finset.mem_filter.mp hx).2,
      fun x hx y hy => hp x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1⟩
  have hB : ColN G (Y.filter (fun x => ¬ c x < a)) b := by
    refine ⟨fun x => c x - a, ?_, ?_⟩
    · intro x hx
      rw [Finset.mem_filter] at hx
      have := hc x hx.1
      show c x - a < b
      omega
    · intro x hx y hy hxy e
      have e' : c x - a = c y - a := e
      rw [Finset.mem_filter] at hx hy
      apply hp x hx.1 y hy.1 hxy
      omega
  refine ⟨Y.filter (fun x => c x < a), Finset.filter_subset _ _, Y.filter (fun x => ¬ c x < a),
    Finset.filter_subset _ _, Finset.disjoint_filter_filter_not _ _ _, ?_, ?_⟩
  · intro m hm
    have hU := colN_union hm hB
    rw [Finset.filter_union_filter_not_eq] at hU
    have := hYmin _ hU
    omega
  · intro m hm
    have hU := colN_union hA hm
    rw [Finset.filter_union_filter_not_eq] at hU
    have := hYmin _ hU
    omega

/-- **Join step**: if `X` is complete to `Y`, `χ(X) = kx > ω(X)`, and `X` satisfies Tihany, then
`X ∪ Y` splits. -/
lemma join_case {G : SimpleGraph (Fin n)} {X Y : Finset (Fin n)}
    (hXY : ∀ x ∈ X, ∀ y ∈ Y, G.Adj x y) (hdisj : Disjoint X Y) {kx ky s t : ℕ}
    (hs : 2 ≤ s) (ht : 2 ≤ t) (hk : kx + ky = s + t - 1)
    (hXm : ChiGe G X kx) (hYc : ColN G Y ky) (hYm : ChiGe G Y ky)
    (hXcl : ∀ K ⊆ X, IsClq G K → K.card ≠ kx)
    (ih : ∀ s' t', 2 ≤ s' → 2 ≤ t' → ¬ ColN G X (s' + t' - 2) →
      (∀ K ⊆ X, IsClq G K → K.card ≠ s' + t' - 1) →
      ∃ A ⊆ X, ∃ B ⊆ X, Disjoint A B ∧ ¬ ColN G A (s' - 1) ∧ ¬ ColN G B (t' - 1)) :
    ∃ A ⊆ X ∪ Y, ∃ B ⊆ X ∪ Y, Disjoint A B ∧ ¬ ColN G A (s - 1) ∧ ¬ ColN G B (t - 1) := by
  have hkx0 : kx ≠ 0 := fun h => hXcl ∅ (Finset.empty_subset _)
    (fun a ha => absurd ha (Finset.notMem_empty a)) (by simp [h])
  have hXne : X.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have := hXm 0 (by rw [h]; exact colN_empty)
    omega
  obtain ⟨x0, hx0⟩ := hXne
  have hkx1 : kx ≠ 1 := fun h => hXcl {x0} (Finset.singleton_subset_iff.mpr hx0)
    (fun a ha b hb hab =>
      absurd ((Finset.mem_singleton.mp ha).trans (Finset.mem_singleton.mp hb).symm) hab)
    (by simp [h])
  have hkx2 : kx ≠ 2 := by
    intro h
    have hedge : ∃ a ∈ X, ∃ b ∈ X, G.Adj a b := by
      by_contra hno
      push Not at hno
      have := hXm 1 ⟨fun _ => 0, fun _ _ => Nat.one_pos,
        fun a ha b hb hab => absurd hab (hno a ha b hb)⟩
      omega
    obtain ⟨a, ha, b, hb, hab⟩ := hedge
    apply hXcl {a, b}
    · intro z hz
      rw [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact ha
      · exact hb
    · intro y hy z hz hyz
      rw [Finset.mem_insert, Finset.mem_singleton] at hy hz
      rcases hy with rfl | rfl <;> rcases hz with rfl | rfl
      · exact absurd rfl hyz
      · exact hab
      · exact hab.symm
      · exact absurd rfl hyz
    · rw [Finset.card_pair hab.ne, h]
  have hkx3 : 3 ≤ kx := by omega
  obtain ⟨s1, hs1a, hs1b, hs1c, hs1s⟩ : ∃ s1, 2 ≤ s1 ∧ kx + 1 - t ≤ s1 ∧ s1 ≤ kx - 1 ∧ s1 ≤ s :=
    ⟨max 2 (kx + 1 - t), le_max_left _ _, le_max_right _ _, max_le (by omega) (by omega),
      max_le hs (by omega)⟩
  obtain ⟨A1, hA1X, B1, hB1X, hAB1, hA1, hB1⟩ := ih s1 (kx + 1 - s1) hs1a (by omega)
    (by rw [show s1 + (kx + 1 - s1) - 2 = kx - 1 by omega]; exact not_of_chiGe (by omega) hXm)
    (by rw [show s1 + (kx + 1 - s1) - 1 = kx by omega]; exact hXcl)
  obtain ⟨A2, hA2Y, B2, hB2Y, hAB2, hA2, hB2⟩ := split_colors (a := s - s1)
    (b := t - (kx + 1 - s1))
    (by rw [show s - s1 + (t - (kx + 1 - s1)) = ky by omega]; exact hYc)
    (by rw [show s - s1 + (t - (kx + 1 - s1)) = ky by omega]; exact hYm)
  refine ⟨A1 ∪ A2, Finset.union_subset_union hA1X hA2Y, B1 ∪ B2,
    Finset.union_subset_union hB1X hB2Y, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro z hzA hzB
    rcases Finset.mem_union.mp hzA with h1 | h1 <;> rcases Finset.mem_union.mp hzB with h2 | h2
    · exact Finset.disjoint_left.mp hAB1 h1 h2
    · exact Finset.disjoint_left.mp hdisj (hA1X h1) (hB2Y h2)
    · exact Finset.disjoint_left.mp hdisj (hB1X h2) (hA2Y h1)
    · exact Finset.disjoint_left.mp hAB2 h1 h2
  · have := join_lower hXY hA1X hA2Y (chiGe_of_not (by omega) hA1) hA2
    rw [show s1 + (s - s1) = s by omega] at this
    exact not_of_chiGe (by omega) this
  · have := join_lower hXY hB1X hB2Y (chiGe_of_not (by omega) hB1) hB2
    rw [show kx + 1 - s1 + (t - (kx + 1 - s1)) = t by omega] at this
    exact not_of_chiGe (by omega) this

/-- **Erdős–Lovász Tihany for `α ≤ 2`, vertex-set form** (strong induction on `|S|`). -/
theorem tihany_alpha2_sets {G : SimpleGraph (Fin n)} (m : ℕ) :
    ∀ S : Finset (Fin n), S.card = m → Alpha2 G S → ∀ s t, 2 ≤ s → 2 ≤ t →
      ¬ ColN G S (s + t - 2) → (∀ K ⊆ S, IsClq G K → K.card ≠ s + t - 1) →
      ∃ A ⊆ S, ∃ B ⊆ S, Disjoint A B ∧ ¬ ColN G A (s - 1) ∧ ¬ ColN G B (t - 1) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro S hSm hα s t hs ht hnot hcf
  obtain ⟨T, hTS, hTnot, hTcrit⟩ := exists_critical hnot
  have hαT := alpha2_mono hα hTS
  have hcfT : ∀ K ⊆ T, IsClq G K → K.card ≠ s + t - 1 := fun K hK => hcf K (hK.trans hTS)
  suffices h : ∃ A ⊆ T, ∃ B ⊆ T, Disjoint A B ∧ ¬ ColN G A (s - 1) ∧ ¬ ColN G B (t - 1) by
    obtain ⟨A, hA, B, hB, h1, h2, h3⟩ := h
    exact ⟨A, hA.trans hTS, B, hB.trans hTS, h1, h2, h3⟩
  by_cases hbig : 2 * (s + t - 1) ≤ T.card + 1
  · exact elem_split hαT hs ht hbig
  · have hTne : T.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      exact hTnot (by rw [h]; exact colN_empty)
    have hTk : ColN G T (s + t - 1) := by
      obtain ⟨v, hv⟩ := hTne
      have := colN_of_erase hv (hTcrit v hv)
      rwa [show s + t - 2 + 1 = s + t - 1 by omega] at this
    obtain ⟨S1, hS1T, hS1ne, hS2ne, hjoin⟩ := gallai (k := s + t - 1) (by omega) hαT
      (by rw [show s + t - 1 - 1 = s + t - 2 by omega]; exact hTnot)
      (by rw [show s + t - 1 - 1 = s + t - 2 by omega]; exact hTcrit) (by omega)
    have hTU : T = S1 ∪ (T \ S1) := (Finset.union_sdiff_of_subset hS1T).symm
    have hdisj : Disjoint S1 (T \ S1) := Finset.disjoint_sdiff
    have hcardT : T.card = S1.card + (T \ S1).card := by
      conv_lhs => rw [hTU]
      exact Finset.card_union_of_disjoint hdisj
    have hTSc : T.card ≤ m := hSm ▸ Finset.card_le_card hTS
    have hS1c := Finset.card_pos.mpr hS1ne
    have hS2c := Finset.card_pos.mpr hS2ne
    have hex1 : ∃ a, ColN G S1 a := ⟨_, hTk.sub hS1T⟩
    have hex2 : ∃ a, ColN G (T \ S1) a := ⟨_, hTk.sub Finset.sdiff_subset⟩
    have hc1 : ColN G S1 (Nat.find hex1) := Nat.find_spec hex1
    have hc2 : ColN G (T \ S1) (Nat.find hex2) := Nat.find_spec hex2
    have hm1 : ChiGe G S1 (Nat.find hex1) := fun a ha => Nat.find_min' hex1 ha
    have hm2 : ChiGe G (T \ S1) (Nat.find hex2) := fun a ha => Nat.find_min' hex2 ha
    have hsum : Nat.find hex1 + Nat.find hex2 = s + t - 1 := by
      have h1 : s + t - 1 ≤ Nat.find hex1 + Nat.find hex2 := by
        by_contra hlt
        apply hTnot
        rw [hTU]
        exact (colN_union hc1 hc2).mono (by omega)
      obtain ⟨a, b, hab, ha, hb⟩ := join_split hjoin (by rw [← hTU]; exact hTk)
      have := hm1 a ha
      have := hm2 b hb
      omega
    have ih1 := fun s' t' (hs' : 2 ≤ s') (ht' : 2 ≤ t') hn hc =>
      ih S1.card (by omega) S1 rfl (alpha2_mono hαT hS1T) s' t' hs' ht' hn hc
    have ih2 := fun s' t' (hs' : 2 ≤ s') (ht' : 2 ≤ t') hn hc =>
      ih (T \ S1).card (by omega) (T \ S1) rfl (alpha2_mono hαT Finset.sdiff_subset) s' t' hs' ht'
        hn hc
    by_cases hK1 : ∃ K ⊆ S1, IsClq G K ∧ K.card = Nat.find hex1
    · by_cases hK2 : ∃ K ⊆ T \ S1, IsClq G K ∧ K.card = Nat.find hex2
      · exfalso
        obtain ⟨K1, hK1S, hK1c, hK1n⟩ := hK1
        obtain ⟨K2, hK2S, hK2c, hK2n⟩ := hK2
        apply hcfT (K1 ∪ K2) (by rw [hTU]; exact Finset.union_subset_union hK1S hK2S)
        · intro a ha b hb hab
          rcases Finset.mem_union.mp ha with ha | ha <;>
            rcases Finset.mem_union.mp hb with hb | hb
          · exact hK1c a ha b hb hab
          · exact hjoin a (hK1S ha) b (hK2S hb)
          · exact (hjoin b (hK1S hb) a (hK2S ha)).symm
          · exact hK2c a ha b hb hab
        · rw [Finset.card_union_of_disjoint (Finset.disjoint_of_subset_left hK1S
            (Finset.disjoint_of_subset_right hK2S hdisj)), hK1n, hK2n, hsum]
      · push Not at hK2
        obtain ⟨A, hA, B, hB, h1, h2, h3⟩ := join_case (X := T \ S1) (Y := S1)
          (fun x hx y hy => (hjoin y hy x hx).symm) hdisj.symm hs ht (by omega) hm2 hc1 hm1
          hK2 ih2
        rw [Finset.union_comm, ← hTU] at hA hB
        exact ⟨A, hA, B, hB, h1, h2, h3⟩
    · push Not at hK1
      obtain ⟨A, hA, B, hB, h1, h2, h3⟩ := join_case (X := S1) (Y := T \ S1) hjoin hdisj hs ht
        hsum hm1 hc2 hm2 hK1 ih1
      rw [← hTU] at hA hB
      exact ⟨A, hA, B, hB, h1, h2, h3⟩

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

/-- **Erdős–Lovász Tihany for ALL `(s, t)` on graphs with independence number `≤ 2`**
(Balogh–Kostochka–Prince–Stiebitz 2009; ALL `n`). -/
theorem tihany_alpha_le_two {s t : ℕ} (hs : 2 ≤ s) (ht : 2 ≤ t) (G : SimpleGraph (Fin n))
    (hα : ∀ x y z : Fin n, x ≠ y → y ≠ z → x ≠ z → G.Adj x y ∨ G.Adj y z ∨ G.Adj x z)
    (hnot : ¬ G.Colorable (s + t - 2)) (hcf : G.CliqueFree (s + t - 1)) :
    ∃ A B : Set (Fin n), Disjoint A B ∧
      ¬ (G.induce A).Colorable (s - 1) ∧ ¬ (G.induce B).Colorable (t - 1) := by
  obtain ⟨A, -, B, -, hAB, hA, hB⟩ := tihany_alpha2_sets _ Finset.univ rfl
    (fun x _ y _ z _ => hα x y z) s t hs ht (fun h => hnot (colorable_of_colN_univ G h))
    (fun K _ hK hc => hcf K ⟨fun a ha b hb hab => hK a ha b hb hab, hc⟩)
  refine ⟨(A : Set (Fin n)), (B : Set (Fin n)), Finset.disjoint_coe.mpr hAB, ?_, ?_⟩
  · intro h
    exact hA (colN_of_induce G (fun x hx => hx) h)
  · intro h
    exact hB (colN_of_induce G (fun x hx => hx) h)

/-- **Double-Critical Graph Conjecture for ALL `k` on graphs with independence number `≤ 2`**:
no `K_k`-free `k`-chromatic double-critical graph with `α ≤ 2` exists (so such graphs are `K_k`). -/
theorem dc_alpha_le_two {k : ℕ} (hk : 3 ≤ k) (G : SimpleGraph (Fin n))
    (hα : ∀ x y z : Fin n, x ≠ y → y ≠ z → x ≠ z → G.Adj x y ∨ G.Adj y z ∨ G.Adj x z)
    (hnot : ¬ G.Colorable (k - 1)) (hcf : G.CliqueFree k)
    (hdc : ∀ x y : Fin n, G.Adj x y → (G.induce ({x, y} : Set (Fin n))ᶜ).Colorable (k - 2)) :
    False := by
  obtain ⟨A, -, B, -, hAB, hA, hB⟩ := tihany_alpha2_sets _ Finset.univ rfl
    (fun x _ y _ z _ => hα x y z) 2 (k - 1) le_rfl (by omega)
    (fun h => hnot (colorable_of_colN_univ G (by rwa [show 2 + (k - 1) - 2 = k - 1 by omega] at h)))
    (fun K _ hK hc => hcf K ⟨fun a ha b hb hab => hK a ha b hb hab,
      by rw [hc]; omega⟩)
  have hedge : ∃ x ∈ A, ∃ y ∈ A, G.Adj x y := by
    by_contra hno
    push Not at hno
    exact hA ⟨fun _ => 0, fun _ _ => Nat.one_pos, fun a ha b hb hab => absurd hab (hno a ha b hb)⟩
  obtain ⟨x, hx, y, hy, hxy⟩ := hedge
  apply hB
  rw [show k - 1 - 1 = k - 2 by omega]
  refine colN_of_induce G (fun z hz => ?_) (hdc x y hxy)
  simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
  exact ⟨fun e => Finset.disjoint_left.mp hAB (e ▸ hx) hz,
    fun e => Finset.disjoint_left.mp hAB (e ▸ hy) hz⟩

end Erdos628TihanyAlpha2
