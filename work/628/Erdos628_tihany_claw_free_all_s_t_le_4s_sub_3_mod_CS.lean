import Mathlib

/-!
# Erdős Problem #628 — Erdős–Lovász Tihany for claw-free graphs, ALL `s ≤ t ≤ 4s − 3`,
modulo Chudnovsky–Seymour

**Main theorem (`tihany_claw_free_mod_CS_sym`, ALL `n`)**: let `G` be claw-free and
`2 ≤ s, t` with `max(s, t) ≤ 4 min(s, t) − 3`. If `χ(G) ≥ s + t − 1 > ω(G)`, then `G` has
disjoint vertex sets inducing subgraphs of chromatic number `≥ s` and `≥ t`.

The only external input is **Chudnovsky–Seymour (Claw-free graphs VI, JCTB 2010)**: every
connected claw-free graph with three pairwise non-adjacent vertices has `χ ≤ 2ω`. It is the
hypothesis `CSHyp`. Proof, for `s ≤ t`:
* `G ⊇ K_s`: Longbrake–Tariq (2024, Thm 1.11, File #102), valid for `t ≤ 4s − 3`.
* `G` is `K_s`-free: take a vertex-critical `W` with `χ(W) = s + t − 1`. It is connected
  (`conn_of_crit`).
  * `α(W) ≥ 3`: Chudnovsky–Seymour gives `χ(W) ≤ 2ω ≤ 2s − 2 < s + t − 1`, a contradiction.
  * `α(W) ≤ 2`: Balogh–Kostochka–Prince–Stiebitz (2009, File #100) splits `W`.

This covers every `(s, t)` with `max ≤ 4 min − 3`, for example `(s, s)`, `(s, s + 1)`, …,
`(s, 4s − 3)` for every `s`. It supersedes the Ramsey-limited claw-free ranges of #104 and #110
(modulo Chudnovsky–Seymour). Files #100 and #102 are included verbatim below, in their own
namespaces.

Pure math, standard Lean 4 axioms only (Chudnovsky–Seymour enters only as a hypothesis).
-/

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


/-!
# Erdős Problem #628 — Erdős–Lovász Tihany for claw-free graphs containing `K_s`, ALL `t ≤ 4s − 3`

**Main theorem (`tihany_claw_free_of_clique`, ALL `n`)**: let `s, t ≥ 2` with `t ≤ 4s − 3`. Every
claw-free graph `G` with `¬ G.Colorable (s + t − 2)`, no `K_{s+t−1}` and a clique of size `≥ s`
has vertex-disjoint induced subgraphs of chromatic number `≥ s` and `≥ t`.

**Capstone (`tihany_claw_free_of_min_clique`)**: Tihany holds for claw-free graphs whenever
`max(s, t) ≤ 4 min(s, t) − 3` and `G ⊇ K_min(s,t)`.

**Unconditional corollaries for ALL claw-free graphs**:
* `(2, t)` for `t ≤ 5` (`tihany_2_t_claw_free`);
* `(3, t)` for `t ≤ 9` (`tihany_3_t_claw_free`);
* `(4, t)` for `4 ≤ t ≤ 13` (`tihany_4_t_claw_free`, via `R(3, 3) = 6`);
* `(5, t)` for `6 ≤ t ≤ 17` (`tihany_5_t_claw_free`, via `R(3, 4) = 9`).

This is the Tihany form of Longbrake–Tariq (2024), Theorem 1.11 (`K_ℓ`-critical claw-free graphs
with `χ ≤ 5ℓ − 4` are complete). The proof avoids their criticality reduction (Lemma 2.1), whose
`K_ℓ`-retention step is not justified in the paper, and uses only the counterexample property
"`G − L` is `(t − 1)`-colourable for every `s`-clique `L`":
* `witness` / `escape` (LT 2.2, 2.7): every colour class of `G − L` meets `N(L)`, so if `L ⊄ N[x]`
  then some common neighbour of `L` misses `x`.
* `clear` (LT 2.8, 2.10): swap clique vertices out of `N(x)` while keeping a fixed set.
* `deg_le`: if an `s`-clique avoids `N[x]`, then `N(x)` is `(t − 2)`-colourable, and claw-freeness
  gives `deg x ≤ 2(t − 2)`.
* `common_nbrs` (LT 2.9): a clique `H` inside an `s`-clique has `≥ (t − 1) + 3(s − |H|)` common
  neighbours, via a minimal-`|N(L)|` clique and two injective replacement families.
* Main count (a simplified LT §4, needing only an `s`-clique through `u` rather than a `K_{s+1}`):
  `t + 4s − 6 ≤ deg u ≤ 2t − 4`.

Pure math, standard Lean 4 axioms only.
-/

open SimpleGraph Finset
open scoped Classical

namespace Erdos628TihanyClawFreeClique

variable {n : ℕ}

/-- `G[S]` has a proper colouring with colours `< k`. -/
def ColN (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (k : ℕ) : Prop :=
  ∃ c : Fin n → ℕ, (∀ v ∈ S, c v < k) ∧ ∀ a ∈ S, ∀ b ∈ S, G.Adj a b → c a ≠ c b

/-- `K` is a clique. -/
def IsClq (G : SimpleGraph (Fin n)) (K : Finset (Fin n)) : Prop :=
  ∀ a ∈ K, ∀ b ∈ K, a ≠ b → G.Adj a b

/-- Common neighbours of `K` outside `K`. -/
noncomputable def Nc (G : SimpleGraph (Fin n)) (K : Finset (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter (fun w => w ∉ K ∧ ∀ a ∈ K, G.Adj w a)

lemma ColN.mono {G : SimpleGraph (Fin n)} {S : Finset (Fin n)} {a b : ℕ} (h : ColN G S a)
    (hab : a ≤ b) : ColN G S b := by
  obtain ⟨c, hc, hp⟩ := h
  exact ⟨c, fun v hv => lt_of_lt_of_le (hc v hv) hab, hp⟩

lemma ColN.sub {G : SimpleGraph (Fin n)} {S T : Finset (Fin n)} {k : ℕ} (h : ColN G S k)
    (hTS : T ⊆ S) : ColN G T k := by
  obtain ⟨c, hc, hp⟩ := h
  exact ⟨c, fun v hv => hc v (hTS hv), fun a ha b hb => hp a (hTS ha) b (hTS hb)⟩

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

lemma isClq_insert {G : SimpleGraph (Fin n)} {X : Finset (Fin n)} {w : Fin n} (hX : IsClq G X)
    (hw : ∀ a ∈ X, G.Adj w a) : IsClq G (insert w X) := by
  intro a ha b hb hab
  rcases Finset.mem_insert.mp ha with rfl | ha' <;> rcases Finset.mem_insert.mp hb with rfl | hb'
  · exact absurd rfl hab
  · exact hw b hb'
  · exact (hw a ha').symm
  · exact hX a ha' b hb' hab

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

/-! ## The witness lemma -/

/-- **Witness lemma**: if `G - K` is `r`-coloured by `c` and `χ(G) > |K| + r - 1`, then every colour
`< r` appears on a common neighbour of the clique `K`. -/
lemma witness (G : SimpleGraph (Fin n)) (K : Finset (Fin n)) (_hKcl : IsClq G K) (r : ℕ)
    (hnot : ¬ ColN G Finset.univ (K.card + r - 1)) (c : Fin n → ℕ)
    (hcb : ∀ v, v ∉ K → c v < r) (hcp : ∀ a, a ∉ K → ∀ b, b ∉ K → G.Adj a b → c a ≠ c b) :
    ∀ i < r, ∃ w, w ∉ K ∧ c w = i ∧ ∀ a ∈ K, G.Adj w a := by
  by_contra hno
  push Not at hno
  obtain ⟨i0, hi0, hno⟩ := hno
  apply hnot
  let e := K.equivFin
  let idx : Fin n → ℕ := fun x => if h : x ∈ K then (e ⟨x, h⟩).val else 0
  have hidx_lt : ∀ x ∈ K, idx x < K.card := fun x hx => by
    simp only [idx, dif_pos hx]
    exact (e _).isLt
  have hidx_inj : ∀ x ∈ K, ∀ y ∈ K, idx x = idx y → x = y := by
    intro x hx y hy h
    simp only [idx, dif_pos hx, dif_pos hy] at h
    have := e.injective (Fin.ext h)
    exact congrArg Subtype.val this
  let miss : Fin n → Fin n := fun w => if h : ∃ a ∈ K, ¬ G.Adj w a then h.choose else w
  have hmiss : ∀ w, w ∉ K → c w = i0 → miss w ∈ K ∧ ¬ G.Adj w (miss w) := by
    intro w hw hcw
    have h := hno w hw hcw
    simp only [miss, dif_pos h]
    exact h.choose_spec
  let tgt : Fin n → Fin n := fun x => if x ∈ K then x else miss x
  let mv : Fin n → Prop := fun x => x ∈ K ∨ c x = i0
  let g : Fin n → ℕ := fun x => if mv x then r + idx (tgt x) else c x
  have hg : ∀ x, g x = if mv x then r + idx (tgt x) else c x := fun x => rfl
  have htgt_in : ∀ x ∈ K, tgt x = x := fun x hx => by simp only [tgt, if_pos hx]
  have htgt_out : ∀ x, x ∉ K → tgt x = miss x := fun x hx => by simp only [tgt, if_neg hx]
  have htgtK : ∀ x, mv x → tgt x ∈ K := by
    intro x hmv
    by_cases hxK : x ∈ K
    · rw [htgt_in x hxK]; exact hxK
    · rw [htgt_out x hxK]
      exact (hmiss x hxK (hmv.resolve_left hxK)).1
  apply colN_compress G Finset.univ g (K.card + r - 1) i0 (by omega)
  · intro x _
    rw [hg x]
    split_ifs with hmv
    · have := hidx_lt _ (htgtK x hmv); omega
    · have hxK : x ∉ K := fun h => hmv (Or.inl h)
      have := hcb x hxK; omega
  · intro x _
    rw [hg x]
    split_ifs with hmv
    · omega
    · exact fun h => hmv (Or.inr h)
  · intro x _ y _ hxy heq
    rw [hg x, hg y] at heq
    by_cases hmx : mv x <;> by_cases hmy : mv y
    · rw [if_pos hmx, if_pos hmy] at heq
      have ht := hidx_inj _ (htgtK x hmx) _ (htgtK y hmy) (by omega)
      by_cases hxK : x ∈ K <;> by_cases hyK : y ∈ K
      · rw [htgt_in x hxK, htgt_in y hyK] at ht
        exact hxy.ne ht
      · rw [htgt_in x hxK, htgt_out y hyK] at ht
        have := (hmiss y hyK (hmy.resolve_left hyK)).2
        rw [← ht] at this
        exact this hxy.symm
      · rw [htgt_out x hxK, htgt_in y hyK] at ht
        have := (hmiss x hxK (hmx.resolve_left hxK)).2
        rw [ht] at this
        exact this hxy
      · exact hcp x hxK y hyK hxy ((hmx.resolve_left hxK).trans (hmy.resolve_left hyK).symm)
    · rw [if_pos hmx, if_neg hmy] at heq
      have hyK : y ∉ K := fun h => hmy (Or.inl h)
      have := hcb y hyK
      omega
    · rw [if_neg hmx, if_pos hmy] at heq
      have hxK : x ∉ K := fun h => hmx (Or.inl h)
      have := hcb x hxK
      omega
    · rw [if_neg hmx, if_neg hmy] at heq
      have hxK : x ∉ K := fun h => hmx (Or.inl h)
      have hyK : y ∉ K := fun h => hmy (Or.inl h)
      exact hcp x hxK y hyK hxy heq

lemma nc_card {G : SimpleGraph (Fin n)} {K : Finset (Fin n)} (hKcl : IsClq G K) {r : ℕ}
    (hnot : ¬ ColN G Finset.univ (K.card + r - 1)) (hc : ColN G (Finset.univ \ K) r) :
    r ≤ (Nc G K).card := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact Nat.zero_le _
  obtain ⟨c, hcb, hcp⟩ := hc
  have hw := witness G K hKcl r hnot c
    (fun v hv => hcb v (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩))
    (fun a ha b hb => hcp a (Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ha⟩) b
      (Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, hb⟩))
  obtain ⟨w0, _⟩ := hw 0 hr
  have : Nonempty (Fin n) := ⟨w0⟩
  choose! w hwK hwc hwA using hw
  have hinj : Set.InjOn w ↑(Finset.range r) := by
    intro i hi j hj h
    rw [← hwc i (Finset.mem_range.mp hi), ← hwc j (Finset.mem_range.mp hj), h]
  have hsub : (Finset.range r).image w ⊆ Nc G K := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    simp only [Nc, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hwK i (Finset.mem_range.mp hi), hwA i (Finset.mem_range.mp hi)⟩
  have := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj, Finset.card_range] at this
  exact this

lemma hS_of_no_split {s : ℕ} (hs : 1 ≤ s) (G : SimpleGraph (Fin n)) (r : ℕ)
    (hno : ¬ ∃ A B : Set (Fin n), Disjoint A B ∧ ¬ (G.induce A).Colorable (s - 1) ∧
      ¬ (G.induce B).Colorable r) :
    ∀ S : Finset (Fin n), IsClq G S → S.card = s → ColN G (Finset.univ \ S) r := by
  intro S hS hSc
  by_contra h
  apply hno
  refine ⟨(S : Set (Fin n)), (S : Set (Fin n))ᶜ, disjoint_compl_right, ?_, ?_⟩
  · intro hc
    have := card_le_of_clique hS (colN_of_induce G (fun x hx => hx) hc)
    omega
  · intro hc
    exact h (colN_of_induce G (fun x hx => by simpa using (Finset.mem_sdiff.mp hx).2) hc)

/-! ## Claw-free machinery (after Longbrake–Tariq 2024, §2 and §4) -/

/-- Claw-freeness: among any three neighbours of a vertex, two are adjacent. -/
def ClawFree (G : SimpleGraph (Fin n)) : Prop :=
  ∀ x a b c : Fin n, G.Adj x a → G.Adj x b → G.Adj x c → a ≠ b → a ≠ c → b ≠ c →
    G.Adj a b ∨ G.Adj a c ∨ G.Adj b c

lemma mem_Nc {G : SimpleGraph (Fin n)} {K : Finset (Fin n)} {w : Fin n} :
    w ∈ Nc G K ↔ w ∉ K ∧ ∀ a ∈ K, G.Adj w a := by
  simp [Nc]

lemma isClq_mono {G : SimpleGraph (Fin n)} {K L : Finset (Fin n)} (h : IsClq G L) (hKL : K ⊆ L) :
    IsClq G K := fun a ha b hb hab => h a (hKL ha) b (hKL hb) hab

/-- Swapping one vertex of an `s`-clique for a common neighbour of the clique. -/
lemma swap_clq {G : SimpleGraph (Fin n)} {L : Finset (Fin n)} {s : ℕ} (hL : IsClq G L)
    (hLc : L.card = s) {w z : Fin n} (hw : w ∈ L) (hz : z ∈ Nc G L) :
    IsClq G (insert z (L.erase w)) ∧ (insert z (L.erase w)).card = s := by
  rw [mem_Nc] at hz
  have hzL : z ∉ L.erase w := fun h => hz.1 (Finset.mem_of_mem_erase h)
  refine ⟨isClq_insert (isClq_mono hL (Finset.erase_subset w L))
    (fun a ha => hz.2 a (Finset.mem_of_mem_erase ha)), ?_⟩
  rw [Finset.card_insert_of_notMem hzL, Finset.card_erase_of_mem hw]
  have : 0 < L.card := Finset.card_pos.mpr ⟨w, hw⟩
  omega

section Core

variable {s t : ℕ} {G : SimpleGraph (Fin n)}

/-- **Escape lemma** (LT Lemma 2.7): if the `s`-clique `L` has a vertex non-adjacent to `x ∉ L`,
some common neighbour of `L` is a non-neighbour of `x`. -/
lemma escape (ht : 2 ≤ t) (hnot : ¬ ColN G Finset.univ (s + t - 2))
    (hS : ∀ S : Finset (Fin n), IsClq G S → S.card = s → ColN G (Finset.univ \ S) (t - 1))
    {L : Finset (Fin n)} (hL : IsClq G L) (hLc : L.card = s) {x : Fin n} (hxL : x ∉ L)
    {a : Fin n} (haL : a ∈ L) (hxa : ¬ G.Adj x a) :
    ∃ z ∈ Nc G L, z ≠ x ∧ ¬ G.Adj z x := by
  obtain ⟨c, hcb, hcp⟩ := hS L hL hLc
  have hw := witness G L hL (t - 1)
    (by rw [hLc, show s + (t - 1) - 1 = s + t - 2 by omega]; exact hnot) c
    (fun v hv => hcb v (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩))
    (fun a ha b hb => hcp a (Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ha⟩) b
      (Finset.mem_sdiff.mpr ⟨Finset.mem_univ b, hb⟩))
  obtain ⟨w, hwL, hwc, hwA⟩ := hw (c x) (hcb x (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxL⟩))
  have hwx : w ≠ x := by
    rintro rfl
    exact hxa (hwA a haL)
  refine ⟨w, mem_Nc.mpr ⟨hwL, hwA⟩, hwx, fun hadj => ?_⟩
  exact hcp w (Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hwL⟩) x
    (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hxL⟩) hadj hwc

/-- **Clearing lemma** (LT Lemmas 2.8 and 2.10): keeping a set `K` fixed, an `s`-clique with a
vertex outside `K` non-adjacent to `x` can be moved until `x` sees nothing of it outside `K`. -/
lemma clear (ht : 2 ≤ t) (hnot : ¬ ColN G Finset.univ (s + t - 2))
    (hS : ∀ S : Finset (Fin n), IsClq G S → S.card = s → ColN G (Finset.univ \ S) (t - 1))
    (x : Fin n) (K : Finset (Fin n)) :
    ∀ m, ∀ L : Finset (Fin n), IsClq G L → L.card = s → x ∉ L → K ⊆ L →
      (∃ b ∈ L, b ∉ K ∧ ¬ G.Adj x b) → ((L \ K).filter (G.Adj x)).card ≤ m →
      ∃ L' : Finset (Fin n), IsClq G L' ∧ L'.card = s ∧ x ∉ L' ∧ K ⊆ L' ∧
        ∀ b ∈ L', b ∉ K → ¬ G.Adj x b := by
  intro m
  induction m with
  | zero =>
    intro L hL hLc hxL hKL _ hm
    refine ⟨L, hL, hLc, hxL, hKL, fun b hb hbK hxb => ?_⟩
    have : b ∈ (L \ K).filter (G.Adj x) :=
      Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hb, hbK⟩, hxb⟩
    have := Finset.card_pos.mpr ⟨b, this⟩
    omega
  | succ m ih =>
    intro L hL hLc hxL hKL hb hm
    by_cases hF : ((L \ K).filter (G.Adj x)) = ∅
    · refine ⟨L, hL, hLc, hxL, hKL, fun b hb hbK hxb => ?_⟩
      have : b ∈ (L \ K).filter (G.Adj x) :=
        Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hb, hbK⟩, hxb⟩
      rw [hF] at this
      exact Finset.notMem_empty b this
    · obtain ⟨w, hw⟩ := Finset.nonempty_iff_ne_empty.mpr hF
      obtain ⟨hwLK, hxw⟩ := Finset.mem_filter.mp hw
      obtain ⟨hwL, hwK⟩ := Finset.mem_sdiff.mp hwLK
      obtain ⟨b, hbL, hbK, hxb⟩ := hb
      obtain ⟨z, hzN, hzx, hzx'⟩ := escape ht hnot hS hL hLc hxL hbL hxb
      obtain ⟨hcl, hcard⟩ := swap_clq hL hLc hwL hzN
      have hzL : z ∉ L := (mem_Nc.mp hzN).1
      have hxz : ¬ G.Adj x z := fun h => hzx' h.symm
      apply ih (insert z (L.erase w)) hcl hcard
      · intro h
        rcases Finset.mem_insert.mp h with h | h
        · exact hzx h.symm
        · exact hxL (Finset.mem_of_mem_erase h)
      · intro y hy
        exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr
          ⟨fun e => hwK (e ▸ hy), hKL hy⟩)
      · exact ⟨z, Finset.mem_insert_self _ _, fun h => hzL (hKL h), hxz⟩
      · have hsub : ((insert z (L.erase w)) \ K).filter (G.Adj x) ⊆
            ((L \ K).filter (G.Adj x)).erase w := by
          intro y hy
          obtain ⟨hy1, hy2⟩ := Finset.mem_filter.mp hy
          obtain ⟨hy3, hy4⟩ := Finset.mem_sdiff.mp hy1
          rcases Finset.mem_insert.mp hy3 with rfl | hy5
          · exact absurd hy2 hxz
          · obtain ⟨hyw, hyL⟩ := Finset.mem_erase.mp hy5
            exact Finset.mem_erase.mpr ⟨hyw, Finset.mem_filter.mpr
              ⟨Finset.mem_sdiff.mpr ⟨hyL, hy4⟩, hy2⟩⟩
        have h1 := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hw] at h1
        omega

/-- **Degree bound** (LT Lemma 2.8 + claw-freeness): if some `s`-clique avoids the closed
neighbourhood of `x`, then `deg x ≤ 2 (t - 2)`. -/
lemma deg_le (hclaw : ClawFree G)
    (hS : ∀ S : Finset (Fin n), IsClq G S → S.card = s → ColN G (Finset.univ \ S) (t - 1))
    {x : Fin n} {L : Finset (Fin n)} (hL : IsClq G L) (hLc : L.card = s) (hxL : x ∉ L)
    (hnb : ∀ b ∈ L, ¬ G.Adj x b) :
    (Finset.univ.filter (G.Adj x)).card ≤ 2 * (t - 2) := by
  obtain ⟨c, hcb, hcp⟩ := hS L hL hLc
  set N := Finset.univ.filter (G.Adj x) with hN
  have hNL : ∀ v ∈ N, v ∉ L := by
    intro v hv hvL
    exact hnb v hvL (Finset.mem_filter.mp hv).2
  have hmem : ∀ v, v ∉ L → v ∈ Finset.univ \ L := fun v hv =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩
  have hcx := hcb x (hmem x hxL)
  have himg : N.image c ⊆ (Finset.range (t - 1)).erase (c x) := by
    intro i hi
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hi
    have hxv := (Finset.mem_filter.mp hv).2
    exact Finset.mem_erase.mpr ⟨fun e => hcp x (hmem x hxL) v (hmem v (hNL v hv)) hxv e.symm,
      Finset.mem_range.mpr (hcb v (hmem v (hNL v hv)))⟩
  have hfib : ∀ i ∈ N.image c, (N.filter (fun v => c v = i)).card ≤ 2 := by
    intro i _
    by_contra h
    push Not at h
    obtain ⟨a, b, d, ha, hb, hd, hab, had, hbd⟩ := Finset.two_lt_card_iff.mp h
    obtain ⟨haN, hca⟩ := Finset.mem_filter.mp ha
    obtain ⟨hbN, hcb'⟩ := Finset.mem_filter.mp hb
    obtain ⟨hdN, hcd⟩ := Finset.mem_filter.mp hd
    have hne : ∀ u ∈ N, ∀ v ∈ N, c u = i → c v = i → ¬ G.Adj u v := by
      intro u hu v hv hu' hv' huv
      exact hcp u (hmem u (hNL u hu)) v (hmem v (hNL v hv)) huv (hu'.trans hv'.symm)
    rcases hclaw x a b d (Finset.mem_filter.mp haN).2 (Finset.mem_filter.mp hbN).2
      (Finset.mem_filter.mp hdN).2 hab had hbd with h | h | h
    · exact hne a haN b hbN hca hcb' h
    · exact hne a haN d hdN hca hcd h
    · exact hne b hbN d hdN hcb' hcd h
  have h1 := Finset.card_le_mul_card_image N 2 hfib
  have h2 := Finset.card_le_card himg
  rw [Finset.card_erase_of_mem (Finset.mem_range.mpr hcx), Finset.card_range] at h2
  calc N.card ≤ 2 * (N.image c).card := h1
    _ ≤ 2 * (t - 1 - 1) := Nat.mul_le_mul_left 2 h2
    _ = 2 * (t - 2) := by rw [Nat.sub_sub]

/-- An `s`-clique in a counterexample has two non-adjacent common neighbours. -/
lemma nonedge (ht : 2 ≤ t) (hnot : ¬ ColN G Finset.univ (s + t - 2))
    (hS : ∀ S : Finset (Fin n), IsClq G S → S.card = s → ColN G (Finset.univ \ S) (t - 1))
    (hcf : ∀ K : Finset (Fin n), IsClq G K → K.card = s + t - 1 → False)
    {L : Finset (Fin n)} (hL : IsClq G L) (hLc : L.card = s) :
    ∃ u ∈ Nc G L, ∃ v ∈ Nc G L, u ≠ v ∧ ¬ G.Adj u v := by
  have hN := nc_card hL (r := t - 1)
    (by rw [hLc, show s + (t - 1) - 1 = s + t - 2 by omega]; exact hnot) (hS L hL hLc)
  by_contra hno
  push Not at hno
  have hcl : IsClq G (L ∪ Nc G L) := by
    intro a ha b hb hab
    rcases Finset.mem_union.mp ha with ha | ha <;> rcases Finset.mem_union.mp hb with hb | hb
    · exact hL a ha b hb hab
    · exact ((mem_Nc.mp hb).2 a ha).symm
    · exact (mem_Nc.mp ha).2 b hb
    · exact hno a ha b hb hab
  have hdis : Disjoint L (Nc G L) := Finset.disjoint_left.mpr fun a ha h => (mem_Nc.mp h).1 ha
  have hcard : s + t - 1 ≤ (L ∪ Nc G L).card := by
    rw [Finset.card_union_of_disjoint hdis, hLc]; omega
  obtain ⟨K, hK, hKc⟩ := Finset.exists_subset_card_eq hcard
  exact hcf K (isClq_mono hcl hK) hKc

/-- **Common-neighbourhood bound** (LT Lemma 2.9): a clique `H` inside an `s`-clique has at
least `(t - 1) + 3 (s - |H|)` common neighbours. -/
lemma common_nbrs (ht : 2 ≤ t) (hnot : ¬ ColN G Finset.univ (s + t - 2))
    (hS : ∀ S : Finset (Fin n), IsClq G S → S.card = s → ColN G (Finset.univ \ S) (t - 1))
    (hcf : ∀ K : Finset (Fin n), IsClq G K → K.card = s + t - 1 → False)
    {H L0 : Finset (Fin n)} (hHL0 : H ⊆ L0) (hL0 : IsClq G L0) (hL0c : L0.card = s) :
    t - 1 + 3 * (s - H.card) ≤ (Nc G H).card := by
  set C := Finset.univ.filter (fun L : Finset (Fin n) => H ⊆ L ∧ IsClq G L ∧ L.card = s) with hC
  have hne : C.Nonempty := ⟨L0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hHL0, hL0, hL0c⟩⟩
  obtain ⟨L, hLC, hLmin⟩ := C.exists_min_image (fun L => (Nc G L).card) hne
  obtain ⟨-, hHL, hL, hLc⟩ := Finset.mem_filter.mp hLC
  have hmin : ∀ L', H ⊆ L' → IsClq G L' → L'.card = s → (Nc G L).card ≤ (Nc G L').card :=
    fun L' h1 h2 h3 => hLmin L' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2, h3⟩)
  have hNL := nc_card hL (r := t - 1)
    (by rw [hLc, show s + (t - 1) - 1 = s + t - 2 by omega]; exact hnot) (hS L hL hLc)
  obtain ⟨u, hu, v, hv, huv, hnuv⟩ := nonedge ht hnot hS hcf hL hLc
  have huL : u ∉ L := (mem_Nc.mp hu).1
  -- the first replacement vertex `z j`
  have hz : ∀ j ∈ L \ H, ∃ z, z ∈ Nc G (insert u (L.erase j)) ∧ z ≠ j ∧ z ∉ Nc G L := by
    intro j hj
    obtain ⟨hjL, hjH⟩ := Finset.mem_sdiff.mp hj
    obtain ⟨hcl, hcard⟩ := swap_clq hL hLc hjL hu
    have hH' : H ⊆ insert u (L.erase j) := fun y hy =>
      Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun e => hjH (e ▸ hy), hHL hy⟩)
    have h1 := hmin _ hH' hcl hcard
    by_contra hno
    push Not at hno
    have hsub : Nc G (insert u (L.erase j)) ⊆ insert j (((Nc G L).erase u).erase v) := by
      intro y hy
      by_cases hyj : y = j
      · rw [hyj]; exact Finset.mem_insert_self _ _
      · have hyN := hno y hy hyj
        obtain ⟨hy1, hy2⟩ := mem_Nc.mp hy
        have hyu : y ≠ u := fun e => hy1 (e ▸ Finset.mem_insert_self _ _)
        have hyv : y ≠ v := by
          rintro rfl
          exact hnuv (hy2 u (Finset.mem_insert_self _ _)).symm
        exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hyv, Finset.mem_erase.mpr ⟨hyu, hyN⟩⟩)
    have h2 := Finset.card_le_card hsub
    have h3 := Finset.card_insert_le j (((Nc G L).erase u).erase v)
    have hv' : v ∈ (Nc G L).erase u := Finset.mem_erase.mpr ⟨huv.symm, hv⟩
    rw [Finset.card_erase_of_mem hv', Finset.card_erase_of_mem hu] at h3
    have : 2 ≤ (Nc G L).card := by
      have := Finset.card_le_card (show ({u, v} : Finset (Fin n)) ⊆ Nc G L by
        intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hy
        · exact hu
        · rw [Finset.mem_singleton.mp hy]; exact hv)
      rwa [Finset.card_pair huv] at this
    omega
  choose! z hz1 hz2 hz3 using hz
  have hzj : ∀ j ∈ L \ H, z j ∉ L ∧ ¬ G.Adj (z j) j ∧ ∀ a ∈ L, a ≠ j → G.Adj (z j) a := by
    intro j hj
    obtain ⟨hzn, hza⟩ := mem_Nc.mp (hz1 j hj)
    have hzL : z j ∉ L := by
      intro h
      exact hzn (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hz2 j hj, h⟩))
    have hadj : ∀ a ∈ L, a ≠ j → G.Adj (z j) a := fun a ha haj =>
      hza a (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨haj, ha⟩))
    refine ⟨hzL, fun h => hz3 j hj (mem_Nc.mpr ⟨hzL, fun a ha => ?_⟩), hadj⟩
    by_cases haj : a = j
    · rw [haj]; exact h
    · exact hadj a ha haj
  have hzN : ∀ j ∈ L \ H, z j ∈ Nc G (L.erase j) := by
    intro j hj
    obtain ⟨h1, -, h3⟩ := hzj j hj
    exact mem_Nc.mpr ⟨fun h => h1 (Finset.mem_of_mem_erase h), fun a ha =>
      h3 a (Finset.mem_of_mem_erase ha) (Finset.ne_of_mem_erase ha)⟩
  -- the second replacement vertex `z' j`
  have hz' : ∀ j ∈ L \ H, ∃ z', z' ∈ Nc G (insert (z j) (L.erase j)) ∧ z' ≠ j ∧
      ¬ G.Adj z' j := by
    intro j hj
    obtain ⟨hjL, -⟩ := Finset.mem_sdiff.mp hj
    have hLe : IsClq G (L.erase j) := isClq_mono hL (Finset.erase_subset j L)
    have hcl := isClq_insert hLe (mem_Nc.mp (hzN j hj)).2
    have hzLe : z j ∉ L.erase j := (mem_Nc.mp (hzN j hj)).1
    have hcard : (insert (z j) (L.erase j)).card = s := by
      rw [Finset.card_insert_of_notMem hzLe, Finset.card_erase_of_mem hjL]
      have : 0 < L.card := Finset.card_pos.mpr ⟨j, hjL⟩
      omega
    have hjn : j ∉ insert (z j) (L.erase j) := by
      intro h
      rcases Finset.mem_insert.mp h with h | h
      · exact hz2 j hj h.symm
      · exact Finset.notMem_erase j L h
    obtain ⟨w, hw, hwj, hwj'⟩ := escape ht hnot hS hcl hcard hjn (Finset.mem_insert_self _ _)
      (fun h => (hzj j hj).2.1 h.symm)
    exact ⟨w, hw, hwj, hwj'⟩
  choose! z' hz'1 hz'2 hz'3 using hz'
  have hz'L : ∀ j ∈ L \ H, z' j ∉ L ∧ ∀ a ∈ L, a ≠ j → G.Adj (z' j) a := by
    intro j hj
    obtain ⟨hn, ha⟩ := mem_Nc.mp (hz'1 j hj)
    refine ⟨fun h => hn (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hz'2 j hj, h⟩)),
      fun a haL haj => ha a (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨haj, haL⟩))⟩
  have hz'z : ∀ j ∈ L \ H, G.Adj (z' j) (z j) := fun j hj =>
    (mem_Nc.mp (hz'1 j hj)).2 _ (Finset.mem_insert_self _ _)
  -- counting
  set D := L \ H with hD
  have hDc : D.card = s - H.card := by rw [hD, Finset.card_sdiff_of_subset hHL, hLc]
  have hinj : Set.InjOn z ↑D := by
    intro i hi j hj e
    by_contra hij
    exact (hzj i hi).2.1 (e ▸ (hzj j hj).2.2 i (Finset.mem_sdiff.mp hi).1 hij)
  have hinj' : Set.InjOn z' ↑D := by
    intro i hi j hj e
    by_contra hij
    exact hz'3 i hi (e ▸ (hz'L j hj).2 i (Finset.mem_sdiff.mp hi).1 hij)
  have hd12 : Disjoint D (Nc G L) := Finset.disjoint_left.mpr fun a ha h =>
    (mem_Nc.mp h).1 (Finset.mem_sdiff.mp ha).1
  have hd3 : Disjoint (D ∪ Nc G L) (D.image z) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
    rcases Finset.mem_union.mp ha with ha | ha
    · exact (hzj j hj).1 (Finset.mem_sdiff.mp ha).1
    · exact hz3 j hj ha
  have hd4 : Disjoint (D ∪ Nc G L ∪ D.image z) (D.image z') := by
    rw [Finset.disjoint_left]
    intro a ha hb
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
    rcases Finset.mem_union.mp ha with ha | ha
    · rcases Finset.mem_union.mp ha with ha | ha
      · exact (hz'L j hj).1 (Finset.mem_sdiff.mp ha).1
      · exact hz'3 j hj ((mem_Nc.mp ha).2 j (Finset.mem_sdiff.mp hj).1)
    · obtain ⟨i, hi, e⟩ := Finset.mem_image.mp ha
      by_cases hij : i = j
      · subst hij
        exact (mem_Nc.mp (hz'1 i hj)).1 (e ▸ Finset.mem_insert_self _ _)
      · exact (hzj i hi).2.1 (e ▸ (hz'L j hj).2 i (Finset.mem_sdiff.mp hi).1 hij)
  have hsub : D ∪ Nc G L ∪ D.image z ∪ D.image z' ⊆ Nc G H := by
    intro a ha
    rw [mem_Nc]
    rcases Finset.mem_union.mp ha with ha | ha
    · rcases Finset.mem_union.mp ha with ha | ha
      · rcases Finset.mem_union.mp ha with ha | ha
        · obtain ⟨haL, haH⟩ := Finset.mem_sdiff.mp ha
          exact ⟨haH, fun b hb => hL a haL b (hHL hb) (fun e => haH (e ▸ hb))⟩
        · obtain ⟨h1, h2⟩ := mem_Nc.mp ha
          exact ⟨fun h => h1 (hHL h), fun b hb => h2 b (hHL hb)⟩
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨hjL, hjH⟩ := Finset.mem_sdiff.mp hj
        exact ⟨fun h => (hzj j hj).1 (hHL h), fun b hb =>
          (hzj j hj).2.2 b (hHL hb) (fun e => hjH (e ▸ hb))⟩
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨hjL, hjH⟩ := Finset.mem_sdiff.mp hj
      exact ⟨fun h => (hz'L j hj).1 (hHL h), fun b hb =>
        (hz'L j hj).2 b (hHL hb) (fun e => hjH (e ▸ hb))⟩
  have hc := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hd4, Finset.card_union_of_disjoint hd3,
    Finset.card_union_of_disjoint hd12, Finset.card_image_of_injOn hinj,
    Finset.card_image_of_injOn hinj', hDc] at hc
  omega

end Core

/-! ## Main theorem -/

/-- **Erdős–Lovász Tihany for claw-free graphs containing `K_s`** (Longbrake–Tariq 2024,
Theorem 1.11, Tihany form, ALL `n`, no criticality reduction needed): for `2 ≤ s`, `2 ≤ t`,
`t ≤ 4 s - 3`. -/
theorem tihany_claw_free_of_clique {s t : ℕ} (hs : 2 ≤ s) (ht : 2 ≤ t) (hts : t + 3 ≤ 4 * s)
    (G : SimpleGraph (Fin n)) (hclaw : ClawFree G)
    (hnot : ¬ G.Colorable (s + t - 2)) (hcf : G.CliqueFree (s + t - 1))
    (Q : Finset (Fin n)) (hQ : G.IsClique (Q : Set (Fin n))) (hQc : s ≤ Q.card) :
    ∃ A B : Set (Fin n), Disjoint A B ∧
      ¬ (G.induce A).Colorable (s - 1) ∧ ¬ (G.induce B).Colorable (t - 1) := by
  by_contra hno
  have hS := hS_of_no_split (by omega) G (t - 1) hno
  have hnot' : ¬ ColN G Finset.univ (s + t - 2) := fun h => hnot (colorable_of_colN_univ G h)
  have hcf' : ∀ K : Finset (Fin n), IsClq G K → K.card = s + t - 1 → False :=
    fun K hK hKc => hcf K ⟨fun a ha b hb hab => hK a ha b hb hab, hKc⟩
  obtain ⟨L, hLQ, hLc⟩ := Finset.exists_subset_card_eq hQc
  have hL : IsClq G L := fun a ha b hb hab => hQ (hLQ ha) (hLQ hb) hab
  -- a vertex `u` with an `s`-clique outside its closed neighbourhood
  obtain ⟨u, hu, v, hv, huv, hnuv⟩ := nonedge ht hnot' hS hcf' hL hLc
  obtain ⟨huL, huA⟩ := mem_Nc.mp hu
  obtain ⟨a, haL⟩ : L.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨hT, hTc⟩ := swap_clq hL hLc haL hv
  have huT : u ∉ insert v (L.erase a) := by
    intro h
    rcases Finset.mem_insert.mp h with h | h
    · exact huv h
    · exact huL (Finset.mem_of_mem_erase h)
  obtain ⟨L'', hL'', hL''c, huL'', -, hnb⟩ := clear ht hnot' hS u ∅ _ _ hT hTc huT
    (Finset.empty_subset _) ⟨v, Finset.mem_insert_self _ _, Finset.notMem_empty v, hnuv⟩ le_rfl
  have hdeg := deg_le hclaw hS hL'' hL''c huL'' (fun b hb => hnb b hb (Finset.notMem_empty b))
  -- the `s`-clique `L'` through `u`
  obtain ⟨hL', hL'c⟩ := swap_clq hL hLc haL hu
  have huL' : u ∈ insert u (L.erase a) := Finset.mem_insert_self _ _
  obtain ⟨p, hp, q, hq, hpq, hnpq⟩ := nonedge ht hnot' hS hcf' hL' hL'c
  obtain ⟨hpL', hpA⟩ := mem_Nc.mp hp
  obtain ⟨hqL', hqA⟩ := mem_Nc.mp hq
  have hpu : p ≠ u := fun e => hpL' (e ▸ huL')
  obtain ⟨b, hb⟩ : ((insert u (L.erase a)).erase u).Nonempty :=
    Finset.card_pos.mp (by rw [Finset.card_erase_of_mem huL', hL'c]; omega)
  obtain ⟨hbu, hbL'⟩ := Finset.mem_erase.mp hb
  -- common neighbours of `{p, u}`
  obtain ⟨hL1, hL1c⟩ := swap_clq hL' hL'c hbL' hp
  have hH : ({p, u} : Finset (Fin n)) ⊆ insert p ((insert u (L.erase a)).erase b) := by
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact Finset.mem_insert_self _ _
    · rw [Finset.mem_singleton.mp hy]
      exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun e => hbu e.symm, huL'⟩)
  have hcn := common_nbrs ht hnot' hS hcf' hH hL1 hL1c
  rw [Finset.card_pair hpu] at hcn
  -- neighbours of `u` outside `N[p]`
  obtain ⟨hL0, hL0c⟩ := swap_clq hL' hL'c hbL' hq
  have hpL0 : p ∉ insert q ((insert u (L.erase a)).erase b) := by
    intro h
    rcases Finset.mem_insert.mp h with h | h
    · exact hpq h
    · exact hpL' (Finset.mem_of_mem_erase h)
  have huL0 : ({u} : Finset (Fin n)) ⊆ insert q ((insert u (L.erase a)).erase b) := by
    intro y hy
    rw [Finset.mem_singleton.mp hy]
    exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨fun e => hbu e.symm, huL'⟩)
  have hqu : q ≠ u := fun e => hqL' (e ▸ huL')
  obtain ⟨L2, hL2, hL2c, hpL2, huL2, hnb2⟩ := clear ht hnot' hS p {u} _ _ hL0 hL0c hpL0 huL0
    ⟨q, Finset.mem_insert_self _ _, fun h => hqu (Finset.mem_singleton.mp h), hnpq⟩ le_rfl
  have huL2' : u ∈ L2 := huL2 (Finset.mem_singleton_self u)
  obtain ⟨c, hc⟩ : (L2.erase u).Nonempty :=
    Finset.card_pos.mp (by rw [Finset.card_erase_of_mem huL2', hL2c]; omega)
  have hpc : ¬ G.Adj p c := hnb2 c (Finset.mem_of_mem_erase hc)
    (fun h => Finset.ne_of_mem_erase hc (Finset.mem_singleton.mp h))
  obtain ⟨z, hzN, hzp, hzp'⟩ := escape ht hnot' hS hL2 hL2c hpL2 (Finset.mem_of_mem_erase hc) hpc
  obtain ⟨hzL2, hzA⟩ := mem_Nc.mp hzN
  -- assemble the neighbourhood of `u`
  set Out := insert z (L2.erase u) with hOut
  have hOutc : Out.card = s := by
    rw [hOut, Finset.card_insert_of_notMem (fun h => hzL2 (Finset.mem_of_mem_erase h)),
      Finset.card_erase_of_mem huL2', hL2c]
    omega
  have hOutp : ∀ w ∈ Out, w ≠ p ∧ ¬ G.Adj w p := by
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · exact ⟨hzp, hzp'⟩
    · refine ⟨fun e => hpL2 (e ▸ Finset.mem_of_mem_erase hw), fun h => hnb2 w
        (Finset.mem_of_mem_erase hw) (fun h' => Finset.ne_of_mem_erase hw
          (Finset.mem_singleton.mp h')) h.symm⟩
  have hdis1 : Disjoint (Nc G {p, u}) Out := by
    rw [Finset.disjoint_left]
    intro w hw hwO
    exact (hOutp w hwO).2 ((mem_Nc.mp hw).2 p (Finset.mem_insert_self _ _))
  have hpnot : p ∉ Nc G {p, u} ∪ Out := by
    intro h
    rcases Finset.mem_union.mp h with h | h
    · exact (mem_Nc.mp h).1 (Finset.mem_insert_self _ _)
    · exact (hOutp p h).1 rfl
  have hsub : insert p (Nc G {p, u} ∪ Out) ⊆ Finset.univ.filter (G.Adj u) := by
    intro w hw
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ w, ?_⟩
    rcases Finset.mem_insert.mp hw with rfl | hw
    · exact (hpA u huL').symm
    · rcases Finset.mem_union.mp hw with hw | hw
      · exact ((mem_Nc.mp hw).2 u (Finset.mem_insert_of_mem (Finset.mem_singleton_self u))).symm
      · rcases Finset.mem_insert.mp hw with rfl | hw
        · exact (hzA u huL2').symm
        · exact hL2 u huL2' w (Finset.mem_of_mem_erase hw) (Finset.ne_of_mem_erase hw).symm
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hpnot, Finset.card_union_of_disjoint hdis1, hOutc] at h1
  omega

/-- **Capstone**: Tihany for claw-free graphs with `max(s, t) ≤ 4 min(s, t) - 3` containing
`K_min(s,t)`. -/
theorem tihany_claw_free_of_min_clique {s t : ℕ} (hs : 2 ≤ s) (ht : 2 ≤ t)
    (hts : t + 3 ≤ 4 * s) (hst : s + 3 ≤ 4 * t) (G : SimpleGraph (Fin n)) (hclaw : ClawFree G)
    (hnot : ¬ G.Colorable (s + t - 2)) (hcf : G.CliqueFree (s + t - 1))
    (Q : Finset (Fin n)) (hQ : G.IsClique (Q : Set (Fin n))) (hQc : min s t ≤ Q.card) :
    ∃ A B : Set (Fin n), Disjoint A B ∧
      ¬ (G.induce A).Colorable (s - 1) ∧ ¬ (G.induce B).Colorable (t - 1) := by
  rcases le_total s t with h | h
  · exact tihany_claw_free_of_clique hs ht hts G hclaw hnot hcf Q hQ (by rwa [min_eq_left h] at hQc)
  · obtain ⟨B, A, hBA, hB, hA⟩ := tihany_claw_free_of_clique ht hs hst G hclaw
      (by rwa [Nat.add_comm]) (by rwa [Nat.add_comm]) Q hQ (by rwa [min_eq_right h] at hQc)
    exact ⟨A, B, hBA.symm, hA, hB⟩
/-- Self-contained `R(3, 3) ≤ 6`: every triangle-free induced subset of size `≥ 6` has an
independent triple. -/
lemma ramsey_3_3_ind {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (hS : 6 ≤ S.card)
    (htf : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, G.Adj x y → G.Adj x z → ¬ G.Adj y z) :
    ∃ I ⊆ S, I.card = 3 ∧ ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y := by
  obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq hS
  obtain ⟨v, hvT⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
  let N := (T.erase v).filter (G.Adj v)
  let M := (T.erase v).filter (fun w => ¬ G.Adj v w)
  have hsum : N.card + M.card = 5 := by
    have h1 := Finset.card_filter_add_card_filter_not (s := T.erase v) (p := G.Adj v)
    rw [Finset.card_erase_of_mem hvT, hTcard] at h1; exact h1
  by_cases hN3 : 3 ≤ N.card
  · obtain ⟨I, hIN, hIcard⟩ := Finset.exists_subset_card_eq hN3
    refine ⟨I, hIN.trans ((Finset.filter_subset _ _).trans ((Finset.erase_subset _ _).trans hTS)), hIcard, ?_⟩
    intro x hx y hy hxy
    have hxN := Finset.mem_filter.mp (hIN hx)
    have hyN := Finset.mem_filter.mp (hIN hy)
    exact htf v (hTS hvT) x (hTS (Finset.mem_of_mem_erase hxN.1))
      y (hTS (Finset.mem_of_mem_erase hyN.1)) hxN.2 hyN.2 hxy
  · have hM3 : 3 ≤ M.card := by omega
    obtain ⟨M3, hM3M, hM3card⟩ := Finset.exists_subset_card_eq hM3
    obtain ⟨a, b, c, hab, hac, hbc, hM3eq⟩ := Finset.card_eq_three.mp hM3card
    have hmem : ∀ x, x ∈ ({a, b, c} : Finset (Fin n)) → x ∈ T.erase v ∧ ¬ G.Adj v x := by
      intro x hx; rw [← hM3eq] at hx; exact Finset.mem_filter.mp (hM3M hx)
    obtain ⟨haT, hna⟩ := hmem a (by simp)
    obtain ⟨hbT, hnb⟩ := hmem b (by simp)
    obtain ⟨hcT, hnc⟩ := hmem c (by simp)
    have mk_ind : ∀ x y : Fin n, x ≠ y → x ∈ T.erase v → y ∈ T.erase v →
        ¬ G.Adj v x → ¬ G.Adj v y → ¬ G.Adj x y →
        ∃ I ⊆ S, I.card = 3 ∧ ∀ p ∈ I, ∀ q ∈ I, ¬ G.Adj p q := fun x y hxy hxT hyT hnx hny hnxy => by
      refine ⟨{v, x, y}, ?_, ?_, ?_⟩
      · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact hTS hvT
        · exact hTS (Finset.mem_of_mem_erase hxT)
        · exact hTS (Finset.mem_of_mem_erase hyT)
      · rw [Finset.card_insert_of_notMem, Finset.card_pair hxy]
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨(Finset.mem_erase.mp hxT).1.symm, (Finset.mem_erase.mp hyT).1.symm⟩
      · intro p hp q hq hpq
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
        rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
        · exact G.loopless.irrefl _ hpq
        · exact hnx hpq
        · exact hny hpq
        · exact hnx hpq.symm
        · exact G.loopless.irrefl _ hpq
        · exact hnxy hpq
        · exact hny hpq.symm
        · exact hnxy hpq.symm
        · exact G.loopless.irrefl _ hpq
    by_cases h1 : G.Adj a b
    · by_cases h2 : G.Adj a c
      · by_cases h3 : G.Adj b c
        · exact (htf a (hTS (Finset.mem_of_mem_erase haT)) b (hTS (Finset.mem_of_mem_erase hbT))
            c (hTS (Finset.mem_of_mem_erase hcT)) h1 h2 h3).elim
        · exact mk_ind b c hbc hbT hcT hnb hnc h3
      · exact mk_ind a c hac haT hcT hna hnc h2
    · exact mk_ind a b hab haT hbT hna hnb h1

/-- Parity of degree sum on any finite subset: `∑ v ∈ T, |{w ∈ T : G.Adj v w}|` is even. -/
private lemma even_sum_deg {n : ℕ} (G : SimpleGraph (Fin n)) (T : Finset (Fin n)) :
    Even (∑ v ∈ T, (T.filter (G.Adj v)).card) := by
  have h := (G.induce (T : Set (Fin n))).sum_degrees_eq_twice_card_edges
  have heq : ∑ v ∈ T, (T.filter (G.Adj v)).card =
      ∑ x : ↥(T : Set (Fin n)), (G.induce (T : Set (Fin n))).degree x := by
    rw [← Finset.sum_attach T (fun v => (T.filter (G.Adj v)).card)]
    refine Finset.sum_bij (fun x _ => ⟨x.1, x.2⟩) (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => Subtype.ext (congrArg Subtype.val h))
      (fun y _ => ⟨⟨y.1, y.2⟩, Finset.mem_attach _ _, rfl⟩) fun x _ => ?_
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun w hw => ⟨w, (Finset.mem_filter.mp hw).1⟩) ?_ ?_ ?_
    · intro w hw; simp [(Finset.mem_filter.mp hw).2]
    · intro w₁ _ w₂ _ h; exact congrArg Subtype.val h
    · intro y hy; exact ⟨y.1, Finset.mem_filter.mpr ⟨y.2, by simpa using hy⟩, rfl⟩
  rw [heq, h]; exact ⟨_, by ring⟩

/-- Self-contained `R(3, 4) ≤ 9`: every `K_4`-free induced subset of size `≥ 9` contains an
independent triple. -/
lemma ramsey_3_4_ind {n : ℕ} (G : SimpleGraph (Fin n))
    (hK4 : ∀ a b c d : Fin n, G.Adj a b → G.Adj a c → G.Adj a d →
      G.Adj b c → G.Adj b d → ¬ G.Adj c d)
    (S : Finset (Fin n)) (hS : 9 ≤ S.card) :
    ∃ I ⊆ S, I.card = 3 ∧ ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y := by
  obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq hS
  by_contra hno
  have hall5 : ∀ v ∈ T, (T.filter (G.Adj v)).card = 5 := fun v hvT => by
    let N := T.filter (G.Adj v)
    let M := (T.erase v).filter (fun w => ¬ G.Adj v w)
    have hN_eq : (T.erase v).filter (G.Adj v) = N := by
      ext w; simp only [N, Finset.mem_filter, Finset.mem_erase]
      exact ⟨fun ⟨⟨_, h1⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨h2.ne.symm, h1⟩, h2⟩⟩
    have hsum : N.card + M.card = 8 := by
      have h1 := Finset.card_filter_add_card_filter_not (s := T.erase v) (p := G.Adj v)
      rw [hN_eq, Finset.card_erase_of_mem hvT, hTcard] at h1; exact h1
    have hN_le5 : N.card ≤ 5 := by
      by_contra h6
      have hNtf : ∀ x ∈ N, ∀ y ∈ N, ∀ z ∈ N, G.Adj x y → G.Adj x z → ¬ G.Adj y z :=
        fun x hx y hy z hz hxy hxz hyz =>
          hK4 v x y z (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
            (Finset.mem_filter.mp hz).2 hxy hxz hyz
      obtain ⟨I, hIN, hIcard, hIind⟩ := ramsey_3_3_ind G N (by omega) hNtf
      exact hno ⟨I, hIN.trans ((Finset.filter_subset _ _).trans hTS), hIcard, hIind⟩
    have hM_clq : ∀ x ∈ M, ∀ y ∈ M, x ≠ y → G.Adj x y := fun x hx y hy hxy => by
      by_contra hnxy
      have hx' := Finset.mem_filter.mp hx; have hy' := Finset.mem_filter.mp hy
      refine hno ⟨{v, x, y}, ?_, ?_, ?_⟩
      · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact hTS hvT
        · exact hTS (Finset.mem_of_mem_erase hx'.1)
        · exact hTS (Finset.mem_of_mem_erase hy'.1)
      · rw [Finset.card_insert_of_notMem, Finset.card_pair hxy]
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨(Finset.mem_erase.mp hx'.1).1.symm, (Finset.mem_erase.mp hy'.1).1.symm⟩
      · intro p hp q hq hpq
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
        rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
        · exact G.loopless.irrefl _ hpq
        · exact hx'.2 hpq
        · exact hy'.2 hpq
        · exact hx'.2 hpq.symm
        · exact G.loopless.irrefl _ hpq
        · exact hnxy hpq
        · exact hy'.2 hpq.symm
        · exact hnxy hpq.symm
        · exact G.loopless.irrefl _ hpq
    have hM_le3 : M.card ≤ 3 := by
      by_contra h4
      obtain ⟨M4, hM4M, hM4card⟩ := Finset.exists_subset_card_eq (by omega : 4 ≤ M.card)
      obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < M4.card)
      have ha1 := Finset.card_erase_of_mem ha; rw [hM4card] at ha1
      obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < (M4.erase a).card)
      have hb1 := Finset.card_erase_of_mem hb; rw [ha1] at hb1
      obtain ⟨c, hc⟩ := Finset.card_pos.mp (by omega : 0 < ((M4.erase a).erase b).card)
      have hc1 := Finset.card_erase_of_mem hc; rw [hb1] at hc1
      obtain ⟨d, hd⟩ := Finset.card_pos.mp (by omega : 0 < (((M4.erase a).erase b).erase c).card)
      have hbc : b ≠ c := (Finset.mem_erase.mp hc).1.symm
      have hab : a ≠ b := (Finset.mem_erase.mp hb).1.symm
      have hac : a ≠ c := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hc)).1.symm
      have hcd : c ≠ d := (Finset.mem_erase.mp hd).1.symm
      have hbd : b ≠ d := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hd)).1.symm
      have had : a ≠ d := (Finset.mem_erase.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hd))).1.symm
      have haM := hM4M ha
      have hbM := hM4M (Finset.mem_of_mem_erase hb)
      have hcM := hM4M (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hc))
      have hdM := hM4M (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hd)))
      exact hK4 a b c d (hM_clq a haM b hbM hab) (hM_clq a haM c hcM hac) (hM_clq a haM d hdM had)
        (hM_clq b hbM c hcM hbc) (hM_clq b hbM d hdM hbd) (hM_clq c hcM d hdM hcd)
    show N.card = 5; omega
  have hev := even_sum_deg G T
  have hsum45 : ∑ v ∈ T, (T.filter (G.Adj v)).card = 45 := by
    calc ∑ v ∈ T, (T.filter (G.Adj v)).card = ∑ _v ∈ T, 5 := Finset.sum_congr rfl hall5
      _ = T.card * 5 := by simp
      _ = 45 := by rw [hTcard]
  rw [hsum45] at hev
  obtain ⟨r, hr⟩ := hev; omega


/-! ## Unconditional corollaries for small `s` -/

/-- Greedy colouring: maximum degree `≤ d` gives a proper `(d + 1)`-colouring. -/
lemma colN_of_maxdeg (G : SimpleGraph (Fin n)) (d : ℕ)
    (hd : ∀ v, (Finset.univ.filter (G.Adj v)).card ≤ d) : ColN G Finset.univ (d + 1) := by
  suffices h : ∀ S : Finset (Fin n), ColN G S (d + 1) from h _
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, fun v hv => absurd hv (Finset.notMem_empty v),
      fun a ha => absurd ha (Finset.notMem_empty a)⟩
  | insert v S hvS ih =>
    obtain ⟨c, hcb, hcp⟩ := ih
    set U := (S.filter (G.Adj v)).image c with hU
    have hUc : U.card < (Finset.range (d + 1)).card := by
      rw [Finset.card_range, hU]
      have h1 := Finset.card_image_le (s := S.filter (G.Adj v)) (f := c)
      have h2 : (S.filter (G.Adj v)).card ≤ (Finset.univ.filter (G.Adj v)).card :=
        Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ S))
      have := hd v
      omega
    obtain ⟨col, hcol, hcolU⟩ := Finset.exists_mem_notMem_of_card_lt_card hUc
    have hfree : ∀ b ∈ S, G.Adj v b → c b ≠ col := by
      intro b hb hvb e
      exact hcolU (Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨hb, hvb⟩, e⟩)
    refine ⟨Function.update c v col, ?_, ?_⟩
    · intro w hw
      by_cases hwv : w = v
      · rw [hwv, Function.update_self]; exact Finset.mem_range.mp hcol
      · rw [Function.update_of_ne hwv]
        exact hcb w ((Finset.mem_insert.mp hw).resolve_left hwv)
    · intro a ha b hb hab
      by_cases hav : a = v <;> by_cases hbv : b = v
      · exact absurd (hav.trans hbv.symm) hab.ne
      · rw [hav, Function.update_self, Function.update_of_ne hbv]
        have hbS := (Finset.mem_insert.mp hb).resolve_left hbv
        exact fun e => hfree b hbS (hav ▸ hab) e.symm
      · rw [hbv, Function.update_self, Function.update_of_ne hav]
        have haS := (Finset.mem_insert.mp ha).resolve_left hav
        exact hfree a haS (hbv ▸ hab.symm)
      · rw [Function.update_of_ne hav, Function.update_of_ne hbv]
        exact hcp a ((Finset.mem_insert.mp ha).resolve_left hav) b
          ((Finset.mem_insert.mp hb).resolve_left hbv) hab

lemma clique_of_le {G : SimpleGraph (Fin n)} {m : ℕ}
    (h : ∀ Q : Finset (Fin n), G.IsClique (Q : Set (Fin n)) → m ≤ Q.card → False)
    (K : Finset (Fin n)) (hK : ∀ a ∈ K, ∀ b ∈ K, a ≠ b → G.Adj a b) (hKc : m ≤ K.card) : False :=
  h K (fun a ha b hb hab => hK a ha b hb hab) hKc

/-- Small cliques from pairwise adjacencies. -/
lemma clq3 {G : SimpleGraph (Fin n)} {a b c : Fin n} (hab : G.Adj a b) (hac : G.Adj a c)
    (hbc : G.Adj b c) :
    (∀ x ∈ ({a, b, c} : Finset (Fin n)), ∀ y ∈ ({a, b, c} : Finset (Fin n)), x ≠ y → G.Adj x y) ∧
      3 ≤ ({a, b, c} : Finset (Fin n)).card := by
  refine ⟨?_, ?_⟩
  · intro x hx y hy hxy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      first | exact absurd rfl hxy | assumption | exact G.adj_symm (by assumption)
  · have h1 : a ∉ ({b, c} : Finset (Fin n)) := by simp [hab.ne, hac.ne]
    have := Finset.card_insert_of_notMem h1
    rw [Finset.card_pair hbc.ne] at this
    omega

lemma clq4 {G : SimpleGraph (Fin n)} {a b c d : Fin n} (hab : G.Adj a b) (hac : G.Adj a c)
    (had : G.Adj a d) (hbc : G.Adj b c) (hbd : G.Adj b d) (hcd : G.Adj c d) :
    (∀ x ∈ ({a, b, c, d} : Finset (Fin n)), ∀ y ∈ ({a, b, c, d} : Finset (Fin n)), x ≠ y →
      G.Adj x y) ∧ 4 ≤ ({a, b, c, d} : Finset (Fin n)).card := by
  refine ⟨?_, ?_⟩
  · intro x hx y hy hxy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
      first | exact absurd rfl hxy | assumption | exact G.adj_symm (by assumption)
  · have h1 : a ∉ ({b, c, d} : Finset (Fin n)) := by simp [hab.ne, hac.ne, had.ne]
    have h2 : b ∉ ({c, d} : Finset (Fin n)) := by simp [hbc.ne, hbd.ne]
    have e1 := Finset.card_insert_of_notMem h1
    have e2 := Finset.card_insert_of_notMem h2
    rw [Finset.card_pair hcd.ne] at e2
    omega

/-- **`(2, t)`-Tihany for ALL claw-free graphs, `2 ≤ t ≤ 5`.** -/
theorem tihany_2_t_claw_free {t : ℕ} (ht : 2 ≤ t) (ht5 : t ≤ 5) (G : SimpleGraph (Fin n))
    (hclaw : ClawFree G) (hnot : ¬ G.Colorable (2 + t - 2)) (hcf : G.CliqueFree (2 + t - 1)) :
    ∃ A B : Set (Fin n), Disjoint A B ∧
      ¬ (G.induce A).Colorable 1 ∧ ¬ (G.induce B).Colorable (t - 1) := by
  by_cases hE : ∃ x y : Fin n, G.Adj x y
  · obtain ⟨x, y, hxy⟩ := hE
    have hQ : G.IsClique (({x, y} : Finset (Fin n)) : Set (Fin n)) := by
      intro a ha b hb hab
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact absurd rfl hab
      · exact hxy
      · exact hxy.symm
      · exact absurd rfl hab
    exact tihany_claw_free_of_clique (s := 2) le_rfl ht (by omega) G hclaw hnot hcf _ hQ
      (Finset.card_pair hxy.ne).ge
  · push Not at hE
    exact absurd (colorable_of_colN_univ G ((colN_of_maxdeg G 0 (fun v => by
      rw [Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun w _ => hE v w)).mono (by omega))) hnot

/-- **`(3, t)`-Tihany for ALL claw-free graphs, `2 ≤ t ≤ 9`.** -/
theorem tihany_3_t_claw_free {t : ℕ} (ht : 2 ≤ t) (ht9 : t ≤ 9) (G : SimpleGraph (Fin n))
    (hclaw : ClawFree G) (hnot : ¬ G.Colorable (3 + t - 2)) (hcf : G.CliqueFree (3 + t - 1)) :
    ∃ A B : Set (Fin n), Disjoint A B ∧
      ¬ (G.induce A).Colorable 2 ∧ ¬ (G.induce B).Colorable (t - 1) := by
  by_cases h3 : ∃ Q : Finset (Fin n), G.IsClique (Q : Set (Fin n)) ∧ 3 ≤ Q.card
  · obtain ⟨Q, hQ, hQc⟩ := h3
    exact tihany_claw_free_of_clique (s := 3) (by norm_num) ht (by omega) G hclaw hnot hcf Q hQ hQc
  · push Not at h3
    have hno : ∀ Q : Finset (Fin n), G.IsClique (Q : Set (Fin n)) → 3 ≤ Q.card → False :=
      fun Q hQ hQc => absurd hQc (by have := h3 Q hQ; omega)
    have hdeg : ∀ v, (Finset.univ.filter (G.Adj v)).card ≤ 2 := by
      intro v
      by_contra h
      push Not at h
      obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := Finset.two_lt_card_iff.mp h
      have hva := (Finset.mem_filter.mp ha).2
      have hvb := (Finset.mem_filter.mp hb).2
      have hvc := (Finset.mem_filter.mp hc).2
      rcases hclaw v a b c hva hvb hvc hab hac hbc with h | h | h
      · exact clique_of_le hno _ (clq3 hva hvb h).1 (clq3 hva hvb h).2
      · exact clique_of_le hno _ (clq3 hva hvc h).1 (clq3 hva hvc h).2
      · exact clique_of_le hno _ (clq3 hvb hvc h).1 (clq3 hvb hvc h).2
    exact (hnot (colorable_of_colN_univ G ((colN_of_maxdeg G 2 hdeg).mono (by omega)))).elim

/-- **`(4, t)`-Tihany for ALL claw-free graphs, `4 ≤ t ≤ 13`** (via `R(3, 3) = 6`). -/
theorem tihany_4_t_claw_free {t : ℕ} (ht : 4 ≤ t) (ht13 : t ≤ 13) (G : SimpleGraph (Fin n))
    (hclaw : ClawFree G) (hnot : ¬ G.Colorable (4 + t - 2)) (hcf : G.CliqueFree (4 + t - 1)) :
    ∃ A B : Set (Fin n), Disjoint A B ∧
      ¬ (G.induce A).Colorable 3 ∧ ¬ (G.induce B).Colorable (t - 1) := by
  by_cases h4 : ∃ Q : Finset (Fin n), G.IsClique (Q : Set (Fin n)) ∧ 4 ≤ Q.card
  · obtain ⟨Q, hQ, hQc⟩ := h4
    exact tihany_claw_free_of_clique (s := 4) (by norm_num) (by omega) (by omega) G hclaw hnot hcf
      Q hQ hQc
  · push Not at h4
    have hno : ∀ Q : Finset (Fin n), G.IsClique (Q : Set (Fin n)) → 4 ≤ Q.card → False :=
      fun Q hQ hQc => absurd hQc (by have := h4 Q hQ; omega)
    have hdeg : ∀ v, (Finset.univ.filter (G.Adj v)).card ≤ 5 := by
      intro v
      by_contra h
      push Not at h
      set N := Finset.univ.filter (G.Adj v) with hN
      have hvN : ∀ x ∈ N, G.Adj v x := fun x hx => (Finset.mem_filter.mp hx).2
      obtain ⟨I, hIN, hIc, hIind⟩ := ramsey_3_3_ind G N (by omega) (by
        intro x hx y hy z hz hxy hxz hyz
        exact clique_of_le hno _ (clq4 (hvN x hx) (hvN y hy) (hvN z hz) hxy hxz hyz).1
          (clq4 (hvN x hx) (hvN y hy) (hvN z hz) hxy hxz hyz).2)
      obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ :=
        Finset.two_lt_card_iff.mp (show 2 < I.card by omega)
      rcases hclaw v a b c (hvN a (hIN ha)) (hvN b (hIN hb)) (hvN c (hIN hc)) hab hac hbc with
        h | h | h
      · exact hIind a ha b hb h
      · exact hIind a ha c hc h
      · exact hIind b hb c hc h
    exact (hnot (colorable_of_colN_univ G ((colN_of_maxdeg G 5 hdeg).mono (by omega)))).elim

/-- The graph `G` restricted to the vertex set `S` (as a graph on the same vertex type). -/
def restr (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : SimpleGraph (Fin n) where
  Adj a b := G.Adj a b ∧ a ∈ S ∧ b ∈ S
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

/-- **`(5, t)`-Tihany for ALL claw-free graphs, `6 ≤ t ≤ 17`** (via `R(3, 4) = 9`). -/
theorem tihany_5_t_claw_free {t : ℕ} (ht : 6 ≤ t) (ht17 : t ≤ 17) (G : SimpleGraph (Fin n))
    (hclaw : ClawFree G) (hnot : ¬ G.Colorable (5 + t - 2)) (hcf : G.CliqueFree (5 + t - 1)) :
    ∃ A B : Set (Fin n), Disjoint A B ∧
      ¬ (G.induce A).Colorable 4 ∧ ¬ (G.induce B).Colorable (t - 1) := by
  by_cases h5 : ∃ Q : Finset (Fin n), G.IsClique (Q : Set (Fin n)) ∧ 5 ≤ Q.card
  · obtain ⟨Q, hQ, hQc⟩ := h5
    exact tihany_claw_free_of_clique (s := 5) (by norm_num) (by omega) (by omega) G hclaw hnot hcf
      Q hQ hQc
  · push Not at h5
    have hdeg : ∀ v, (Finset.univ.filter (G.Adj v)).card ≤ 8 := by
      intro v
      by_contra h
      push Not at h
      set N := Finset.univ.filter (G.Adj v) with hN
      have hvN : ∀ x ∈ N, G.Adj v x := fun x hx => (Finset.mem_filter.mp hx).2
      obtain ⟨I, hIN, hIc, hIind⟩ := ramsey_3_4_ind (restr G N) (by
        intro a b c d hab hac had hbc hbd hcd
        have hva := hvN a hab.2.1
        have hvb := hvN b hab.2.2
        have hvc := hvN c hac.2.2
        have hvd := hvN d had.2.2
        have hQ : G.IsClique (({v, a, b, c, d} : Finset (Fin n)) : Set (Fin n)) := by
          intro x hx y hy hxy
          simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
            Set.mem_singleton_iff] at hx hy
          rcases hx with rfl | rfl | rfl | rfl | rfl <;>
            rcases hy with rfl | rfl | rfl | rfl | rfl <;>
            first
            | exact absurd rfl hxy
            | assumption
            | exact G.adj_symm (by assumption)
            | exact hab.1 | exact hac.1 | exact had.1 | exact hbc.1 | exact hbd.1 | exact hcd.1
            | exact hab.1.symm | exact hac.1.symm | exact had.1.symm | exact hbc.1.symm
            | exact hbd.1.symm | exact hcd.1.symm
        have hcard : 5 ≤ ({v, a, b, c, d} : Finset (Fin n)).card := by
          have h1 : v ∉ ({a, b, c, d} : Finset (Fin n)) := by simp [hva.ne, hvb.ne, hvc.ne, hvd.ne]
          have h2 : a ∉ ({b, c, d} : Finset (Fin n)) := by simp [hab.1.ne, hac.1.ne, had.1.ne]
          have h3 : b ∉ ({c, d} : Finset (Fin n)) := by simp [hbc.1.ne, hbd.1.ne]
          have e1 := Finset.card_insert_of_notMem h1
          have e2 := Finset.card_insert_of_notMem h2
          have e3 := Finset.card_insert_of_notMem h3
          rw [Finset.card_pair hcd.1.ne] at e3
          omega
        have := h5 _ hQ
        omega) N (by omega)
      obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ :=
        Finset.two_lt_card_iff.mp (show 2 < I.card by omega)
      have hind : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y := fun x hx y hy h =>
        hIind x hx y hy ⟨h, hIN hx, hIN hy⟩
      rcases hclaw v a b c (hvN a (hIN ha)) (hvN b (hIN hb)) (hvN c (hIN hc)) hab hac hbc with
        h | h | h
      · exact hind a ha b hb h
      · exact hind a ha c hc h
      · exact hind b hb c hc h
    exact (hnot (colorable_of_colN_univ G ((colN_of_maxdeg G 8 hdeg).mono (by omega)))).elim

end Erdos628TihanyClawFreeClique

/-! ## Claw-free Tihany for ALL `s ≤ t ≤ 4s − 3`, modulo Chudnovsky–Seymour -/

namespace Erdos628ClawFreeTihanyModCS

open Erdos628TihanyAlpha2 (ColN IsClq Alpha2)

variable {n : ℕ}

/-- `G[W]` is connected. -/
def Conn (G : SimpleGraph (Fin n)) (W : Finset (Fin n)) : Prop :=
  ∀ D ⊆ W, D.Nonempty → (W \ D).Nonempty → ∃ p ∈ D, ∃ q ∈ W \ D, G.Adj p q

/-- **Chudnovsky–Seymour (Claw-free graphs VI. Colouring, JCTB 100 (2010))**: every connected
claw-free graph with three pairwise non-adjacent vertices has `χ ≤ 2ω`. Stated for induced
vertex sets `W` of graphs on `Fin m`, with `w` any upper bound on the clique number. -/
def CSHyp : Prop :=
  ∀ (m : ℕ) (H : SimpleGraph (Fin m)) (W : Finset (Fin m)) (w : ℕ),
    (∀ x ∈ W, ∀ a ∈ W, ∀ b ∈ W, ∀ c ∈ W, H.Adj x a → H.Adj x b → H.Adj x c →
      a ≠ b → a ≠ c → b ≠ c → H.Adj a b ∨ H.Adj a c ∨ H.Adj b c) →
    Conn H W →
    (∃ x ∈ W, ∃ y ∈ W, ∃ z ∈ W, x ≠ y ∧ y ≠ z ∧ x ≠ z ∧
      ¬ H.Adj x y ∧ ¬ H.Adj y z ∧ ¬ H.Adj x z) →
    (∀ K ⊆ W, IsClq H K → K.card ≤ w) →
    ColN H W (2 * w)

/-- A vertex-critical non-colourable set is connected. -/
lemma conn_of_crit {G : SimpleGraph (Fin n)} {W : Finset (Fin n)} {k : ℕ}
    (hW : ¬ ColN G W k) (hcrit : ∀ v ∈ W, ColN G (W.erase v) k) : Conn G W := by
  intro D hDW hD hE
  by_contra hno
  push Not at hno
  apply hW
  obtain ⟨u, hu⟩ := hD
  obtain ⟨v, hv⟩ := hE
  have hvW : v ∈ W := (Finset.mem_sdiff.mp hv).1
  have hvD : v ∉ D := (Finset.mem_sdiff.mp hv).2
  obtain ⟨c1, hc1, hp1⟩ := hcrit v hvW
  obtain ⟨c2, hc2, hp2⟩ := hcrit u (hDW hu)
  have m1 : ∀ x ∈ W, x ∈ D → x ∈ W.erase v := fun x hx hxD =>
    Finset.mem_erase.mpr ⟨fun e => hvD (e ▸ hxD), hx⟩
  have m2 : ∀ x ∈ W, x ∉ D → x ∈ W.erase u := fun x hx hxD =>
    Finset.mem_erase.mpr ⟨fun e => hxD (e ▸ hu), hx⟩
  refine ⟨fun x => if x ∈ D then c1 x else c2 x, ?_, ?_⟩
  · intro x hx
    by_cases hxD : x ∈ D
    · simp only [hxD, if_true]; exact hc1 x (m1 x hx hxD)
    · simp only [hxD, if_false]; exact hc2 x (m2 x hx hxD)
  · intro a ha b hb hab
    by_cases haD : a ∈ D <;> by_cases hbD : b ∈ D
    · simp only [haD, hbD, if_true]; exact hp1 a (m1 a ha haD) b (m1 b hb hbD) hab
    · exact absurd hab (hno a haD b (Finset.mem_sdiff.mpr ⟨hb, hbD⟩))
    · exact absurd hab.symm (hno b hbD a (Finset.mem_sdiff.mpr ⟨ha, haD⟩))
    · simp only [haD, hbD, if_false]; exact hp2 a (m2 a ha haD) b (m2 b hb hbD) hab

/-- **Claw-free Tihany for `s ≤ t ≤ 4s − 3`, modulo Chudnovsky–Seymour.** -/
theorem tihany_claw_free_mod_CS (hCS : CSHyp) {s t : ℕ} (hs : 2 ≤ s) (hst : s ≤ t)
    (hts : t + 3 ≤ 4 * s) (G : SimpleGraph (Fin n))
    (hclaw : Erdos628TihanyClawFreeClique.ClawFree G)
    (hnot : ¬ G.Colorable (s + t - 2)) (hcf : G.CliqueFree (s + t - 1)) :
    ∃ A B : Set (Fin n), Disjoint A B ∧
      ¬ (G.induce A).Colorable (s - 1) ∧ ¬ (G.induce B).Colorable (t - 1) := by
  by_cases hQ : ∃ Q : Finset (Fin n), G.IsClique (Q : Set (Fin n)) ∧ s ≤ Q.card
  · obtain ⟨Q, hQ, hQc⟩ := hQ
    exact Erdos628TihanyClawFreeClique.tihany_claw_free_of_clique hs (by omega) hts G hclaw
      hnot hcf Q hQ hQc
  push Not at hQ
  have hU : ¬ ColN G Finset.univ (s + t - 2) :=
    fun h => hnot (Erdos628TihanyAlpha2.colorable_of_colN_univ G h)
  obtain ⟨W, -, hWnot, hWcrit⟩ := Erdos628TihanyAlpha2.exists_critical hU
  by_cases hα : Alpha2 G W
  · obtain ⟨A, -, B, -, hAB, hA, hB⟩ := Erdos628TihanyAlpha2.tihany_alpha2_sets _ W rfl hα s t
      hs (by omega) hWnot (fun K _ hK hc => hcf K ⟨fun a ha b hb hab => hK a ha b hb hab, hc⟩)
    refine ⟨(A : Set (Fin n)), (B : Set (Fin n)), Finset.disjoint_coe.mpr hAB, ?_, ?_⟩
    · intro h
      exact hA (Erdos628TihanyAlpha2.colN_of_induce G (fun x hx => hx) h)
    · intro h
      exact hB (Erdos628TihanyAlpha2.colN_of_induce G (fun x hx => hx) h)
  · exfalso
    unfold Alpha2 at hα
    push Not at hα
    obtain ⟨x, hx, y, hy, z, hz, hxy, hyz, hxz, h1, h2, h3⟩ := hα
    have hcol := hCS n G W (s - 1) (fun x _ a _ b _ c _ => hclaw x a b c)
      (conn_of_crit hWnot hWcrit) ⟨x, hx, y, hy, z, hz, hxy, hyz, hxz, h1, h2, h3⟩
      (fun K _ hK => by
        have := hQ K (fun a ha b hb hab => hK a ha b hb hab)
        omega)
    exact hWnot (Erdos628TihanyAlpha2.ColN.mono hcol (by omega))

/-- **Capstone (ALL `n`)**: claw-free Tihany for every `(s, t)` with `max ≤ 4 min − 3`, modulo
Chudnovsky–Seymour. -/
theorem tihany_claw_free_mod_CS_sym (hCS : CSHyp) {s t : ℕ} (hs : 2 ≤ s) (ht : 2 ≤ t)
    (hts : t + 3 ≤ 4 * s) (hst : s + 3 ≤ 4 * t) (G : SimpleGraph (Fin n))
    (hclaw : Erdos628TihanyClawFreeClique.ClawFree G)
    (hnot : ¬ G.Colorable (s + t - 2)) (hcf : G.CliqueFree (s + t - 1)) :
    ∃ A B : Set (Fin n), Disjoint A B ∧
      ¬ (G.induce A).Colorable (s - 1) ∧ ¬ (G.induce B).Colorable (t - 1) := by
  rcases le_total s t with h | h
  · exact tihany_claw_free_mod_CS hCS hs h hts G hclaw hnot hcf
  · obtain ⟨B, A, hBA, hB, hA⟩ := tihany_claw_free_mod_CS hCS ht h hst G hclaw
      (by rwa [Nat.add_comm]) (by rwa [Nat.add_comm])
    exact ⟨A, B, hBA.symm, hA, hB⟩

/-- **Diagonal case**: claw-free `(s, s)`-Tihany for ALL `s ≥ 2`, modulo Chudnovsky–Seymour. -/
theorem tihany_claw_free_diag_mod_CS (hCS : CSHyp) {s : ℕ} (hs : 2 ≤ s)
    (G : SimpleGraph (Fin n)) (hclaw : Erdos628TihanyClawFreeClique.ClawFree G)
    (hnot : ¬ G.Colorable (s + s - 2)) (hcf : G.CliqueFree (s + s - 1)) :
    ∃ A B : Set (Fin n), Disjoint A B ∧
      ¬ (G.induce A).Colorable (s - 1) ∧ ¬ (G.induce B).Colorable (s - 1) :=
  tihany_claw_free_mod_CS hCS hs le_rfl (by omega) G hclaw hnot hcf

end Erdos628ClawFreeTihanyModCS
