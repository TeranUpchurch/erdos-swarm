import Mathlib

/-!
# Erdős Problem #628 — Erdős–Lovász Tihany for line graphs of multigraphs, ALL `(s, t)`

**Main theorem (`tihany_line_graph`, ALL `n`, ALL `s, t ≥ 2`)**: let `ea, eb : Fin n → Fin m`
describe a loopless multigraph on `Fin m` with edge set `Fin n` (edge `e` joins `ea e ≠ eb e`;
parallel edges allowed), and let `LG ea eb` be its line graph. If `LG ea eb` is not
`(s + t − 2)`-colourable and has no `K_{s+t−1}`, it has vertex-disjoint induced subgraphs of
chromatic number `≥ s` and `≥ t`.

**Corollary (`dc_line_graph`, ALL `k ≥ 3`)**: the Double-Critical Graph Conjecture holds for line
graphs of multigraphs: none is `K_k`-free, `k`-chromatic and double-critical.

This formalizes Kostochka–Stiebitz, *Partitions and edge colourings of multigraphs* (EJC 15, 2008,
N25), in edge-colouring language, from a vertex-critical edge set `E` of a minimal counterexample:
* `Ctx.miss` (KS (a)): after removing an `s`-star at `v`, some colour is missing at `v`.
* `Ctx.core` / `Ctx.star_b` (KS (b)): recolouring one `γ`-edge gives an `(s + t − 2)`-colouring
  unless the two ends of the star are joined by a `γ`-edge.
* `Ctx.nbr_adj`, `Ctx.no_three`, `Ctx.two_nbrs` (KS (c)); the connectivity step of KS is replaced
  by `Ctx.separate` (a clique of edges not touching the rest of `E` contradicts criticality), and
  Shannon's bound by the greedy bound `χ' ≤ 2Δ − 1` (`Ctx.exists_deg`).
* `Ctx.case1` (`s ≥ 3`): the triangle argument of KS Case 1.
* `Ctx.case2` (`s = 2`): a simplified Kempe-chain argument. Uncolour the `β`-edge `yz` too, so all
  three triangle vertices miss `β`; an `α/β`-chain has at most two ends (`orb_two`), so one
  triangle vertex has a chain avoiding the other two (`orb_three`); swap it (`kempe`) and close
  the triangle (`Ctx.tri_finish`). Chains are orbits of the product of two involutions
  (`pc`), reusing the orbit lemmas of the `α ≤ 2` file.

Pure math, standard Lean 4 axioms only.
-/

open SimpleGraph Finset
open scoped Classical

namespace Erdos628TihanyLineGraph

variable {m n : ℕ}

/-! ## Colourings of vertex subsets -/

/-- `G[S]` has a proper colouring with colours `< k`. -/
def ColN (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (k : ℕ) : Prop :=
  ∃ c : Fin n → ℕ, (∀ v ∈ S, c v < k) ∧ ∀ a ∈ S, ∀ b ∈ S, G.Adj a b → c a ≠ c b

/-- `K` is a clique. -/
def IsClq (G : SimpleGraph (Fin n)) (K : Finset (Fin n)) : Prop :=
  ∀ a ∈ K, ∀ b ∈ K, a ≠ b → G.Adj a b

lemma ColN.mono {G : SimpleGraph (Fin n)} {S : Finset (Fin n)} {a b : ℕ} (h : ColN G S a)
    (hab : a ≤ b) : ColN G S b := by
  obtain ⟨c, hc, hp⟩ := h
  exact ⟨c, fun v hv => lt_of_lt_of_le (hc v hv) hab, hp⟩

lemma ColN.sub {G : SimpleGraph (Fin n)} {S T : Finset (Fin n)} {k : ℕ} (h : ColN G S k)
    (hTS : T ⊆ S) : ColN G T k := by
  obtain ⟨c, hc, hp⟩ := h
  exact ⟨c, fun v hv => hc v (hTS hv), fun a ha b hb => hp a (hTS ha) b (hTS hb)⟩

lemma card_le_of_clique {G : SimpleGraph (Fin n)} {K : Finset (Fin n)} {k : ℕ}
    (hK : IsClq G K) (h : ColN G K k) : K.card ≤ k := by
  obtain ⟨c, hc, hp⟩ := h
  have := Finset.card_le_card_of_injOn c (t := Finset.range k)
    (fun a ha => Finset.mem_range.mpr (hc a ha))
    (by
      intro a ha b hb e
      by_contra hne
      exact hp a ha b hb (hK a ha b hb hne) e)
  simpa using this

lemma isClq_mono {G : SimpleGraph (Fin n)} {K L : Finset (Fin n)} (h : IsClq G L) (hKL : K ⊆ L) :
    IsClq G K := fun a ha b hb hab => h a (hKL ha) b (hKL hb) hab

/-- A clique with at most `k` vertices is `k`-colourable (injective colouring). -/
lemma colN_of_small (G : SimpleGraph (Fin n)) (K : Finset (Fin n)) {k : ℕ} (hk : K.card ≤ k) :
    ColN G K k := by
  let e := K.equivFin
  refine ⟨fun x => if h : x ∈ K then (e ⟨x, h⟩).val else 0, ?_, ?_⟩
  · intro v hv
    simp only [dif_pos hv]
    exact lt_of_lt_of_le (e _).isLt hk
  · intro a ha b hb hab h
    simp only [dif_pos ha, dif_pos hb] at h
    have := e.injective (Fin.ext h)
    exact hab.ne (congrArg Subtype.val this)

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

/-- Greedy colouring of a subset of bounded degree. -/
lemma colN_of_maxdeg (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (d : ℕ)
    (hd : ∀ v ∈ S, (S.filter (G.Adj v)).card ≤ d) : ColN G S (d + 1) := by
  suffices h : ∀ T : Finset (Fin n), T ⊆ S → ColN G T (d + 1) from h S le_rfl
  intro T
  induction T using Finset.induction_on with
  | empty => intro _; exact ⟨fun _ => 0, fun v hv => absurd hv (Finset.notMem_empty v),
      fun a ha => absurd ha (Finset.notMem_empty a)⟩
  | insert v T hvT ih =>
    intro hTS
    obtain ⟨c, hcb, hcp⟩ := ih ((Finset.subset_insert v T).trans hTS)
    have hvS : v ∈ S := hTS (Finset.mem_insert_self v T)
    have hUc : ((T.filter (G.Adj v)).image c).card < (Finset.range (d + 1)).card := by
      rw [Finset.card_range]
      have h1 := Finset.card_image_le (s := T.filter (G.Adj v)) (f := c)
      have h2 : (T.filter (G.Adj v)).card ≤ (S.filter (G.Adj v)).card :=
        Finset.card_le_card (Finset.filter_subset_filter _ ((Finset.subset_insert v T).trans hTS))
      have := hd v hvS
      omega
    obtain ⟨col, hcol, hcolU⟩ := Finset.exists_mem_notMem_of_card_lt_card hUc
    have hfree : ∀ b ∈ T, G.Adj v b → c b ≠ col := by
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

/-! ## Multigraphs and their line graphs -/

section Line

variable (ea eb : Fin n → Fin m)

/-- Edge `e` is incident with vertex `u`. -/
def Inc (e : Fin n) (u : Fin m) : Prop := ea e = u ∨ eb e = u

/-- The line graph of the multigraph with edges `Fin n` and endpoints `ea e, eb e`. -/
def LG : SimpleGraph (Fin n) where
  Adj e f := e ≠ f ∧ ∃ u, Inc ea eb e u ∧ Inc ea eb f u
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.elim fun u hu => ⟨u, hu.2, hu.1⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

variable {ea eb}

lemma lg_adj {e f : Fin n} {u : Fin m} (hef : e ≠ f) (he : Inc ea eb e u) (hf : Inc ea eb f u) :
    (LG ea eb).Adj e f := ⟨hef, u, he, hf⟩

/-- No edge has three distinct ends. -/
lemma inc_three {e : Fin n} {a b c : Fin m} (ha : Inc ea eb e a) (hb : Inc ea eb e b)
    (hc : Inc ea eb e c) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : False := by
  unfold Inc at ha hb hc
  rcases ha with rfl | rfl <;> rcases hb with h | h <;> rcases hc with h' | h' <;>
    simp_all

/-- An edge through `u` and `v ≠ u` has ends exactly `u, v`. -/
lemma inc_two {e : Fin n} {u v w : Fin m} (hu : Inc ea eb e u) (hv : Inc ea eb e v) (huv : u ≠ v)
    (hw : Inc ea eb e w) : w = u ∨ w = v := by
  by_contra h
  push Not at h
  exact inc_three hu hv hw huv (Ne.symm h.1) (Ne.symm h.2)

/-- Edges inside a three-element vertex set form a clique of the line graph. -/
lemma clq_tri (hne : ∀ e, ea e ≠ eb e) {K : Finset (Fin n)} {u x y : Fin m}
    (hK : ∀ e ∈ K, ∀ w, Inc ea eb e w → w = u ∨ w = x ∨ w = y) : IsClq (LG ea eb) K := by
  intro e he f hf hef
  refine ⟨hef, ?_⟩
  by_contra hno
  push Not at hno
  have h1 : ea f ≠ ea e := fun h => hno (ea e) (Or.inl rfl) (Or.inl h)
  have h2 : ea f ≠ eb e := fun h => hno (eb e) (Or.inr rfl) (Or.inl h)
  have h3 : eb f ≠ ea e := fun h => hno (ea e) (Or.inl rfl) (Or.inr h)
  have h4 : eb f ≠ eb e := fun h => hno (eb e) (Or.inr rfl) (Or.inr h)
  have hsub : ({ea e, eb e, ea f, eb f} : Finset (Fin m)) ⊆ {u, x, y} := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw ⊢
    rcases hw with rfl | rfl | rfl | rfl
    · exact hK e he _ (Or.inl rfl)
    · exact hK e he _ (Or.inr rfl)
    · exact hK f hf _ (Or.inl rfl)
    · exact hK f hf _ (Or.inr rfl)
  have hc1 := Finset.card_le_card hsub
  have hc2 : ({u, x, y} : Finset (Fin m)).card ≤ 3 := Finset.card_le_three
  have hA : ea e ∉ ({eb e, ea f, eb f} : Finset (Fin m)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    push Not
    exact ⟨hne e, Ne.symm h1, Ne.symm h3⟩
  have hB : eb e ∉ ({ea f, eb f} : Finset (Fin m)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    push Not
    exact ⟨Ne.symm h2, Ne.symm h4⟩
  have e1 := Finset.card_insert_of_notMem hA
  have e2 := Finset.card_insert_of_notMem hB
  rw [Finset.card_pair (hne f)] at e2
  omega

/-- Edges through a common vertex form a clique. -/
lemma clq_star {K : Finset (Fin n)} {u : Fin m} (hK : ∀ e ∈ K, Inc ea eb e u) :
    IsClq (LG ea eb) K := fun e he f hf hef => lg_adj hef (hK e he) (hK f hf)

/-- The edges of `E` at `u`. -/
noncomputable def star (E : Finset (Fin n)) (u : Fin m) : Finset (Fin n) :=
  E.filter (fun e => Inc ea eb e u)

lemma mem_star {E : Finset (Fin n)} {u : Fin m} {e : Fin n} :
    e ∈ star (ea := ea) (eb := eb) E u ↔ e ∈ E ∧ Inc ea eb e u := by
  simp [star]

/-- In a proper colouring, two edges at a vertex with the same colour coincide. -/
lemma col_unique {F : Finset (Fin n)} {c : Fin n → ℕ}
    (hcp : ∀ a ∈ F, ∀ b ∈ F, (LG ea eb).Adj a b → c a ≠ c b) {e f : Fin n} (he : e ∈ F)
    (hf : f ∈ F) {u : Fin m} (heu : Inc ea eb e u) (hfu : Inc ea eb f u) (h : c e = c f) : e = f := by
  by_contra hne
  exact hcp e he f hf (lg_adj hne heu hfu) h

end Line

/-! ## The minimal counterexample context -/

/-- `c` properly colours the edge set `F` (as vertices of the line graph). -/
abbrev Prp (ea eb : Fin n → Fin m) (F : Finset (Fin n)) (c : Fin n → ℕ) : Prop :=
  ∀ a ∈ F, ∀ b ∈ F, (LG ea eb).Adj a b → c a ≠ c b

/-- The context of a minimal counterexample: `E` is a minimal non-`(s+t-2)`-colourable edge set,
the line graph has no `K_{s+t-1}`, and removing any `s`-clique leaves a `(t-1)`-colourable rest. -/
structure Ctx (ea eb : Fin n → Fin m) (s t : ℕ) (E : Finset (Fin n)) : Prop where
  hne : ∀ e, ea e ≠ eb e
  hs : 2 ≤ s
  hst : s ≤ t
  hnot : ¬ ColN (LG ea eb) E (s + t - 2)
  hmin : ∀ e ∈ E, ColN (LG ea eb) (E.erase e) (s + t - 2)
  hcf : ∀ K : Finset (Fin n), IsClq (LG ea eb) K → s + t - 1 ≤ K.card → False
  hS : ∀ Q : Finset (Fin n), IsClq (LG ea eb) Q → Q.card = s → ColN (LG ea eb) (E \ Q) (t - 1)

section Context

variable {ea eb : Fin n → Fin m} {s t : ℕ} {E : Finset (Fin n)}

lemma Ctx.clq_le (C : Ctx ea eb s t E) {K : Finset (Fin n)} (hK : IsClq (LG ea eb) K) :
    K.card ≤ s + t - 2 := by
  by_contra h
  exact C.hcf K hK (by omega)

/-- **Separation**: a nonempty clique of edges not adjacent to the rest of `E` is impossible. -/
lemma Ctx.separate (C : Ctx ea eb s t E) {E1 : Finset (Fin n)} (h1 : E1 ⊆ E) (hne1 : E1.Nonempty)
    (hcl : IsClq (LG ea eb) E1) (hsep : ∀ e ∈ E1, ∀ f ∈ E, f ∉ E1 → ¬ (LG ea eb).Adj e f) :
    False := by
  obtain ⟨c1, hc1b, hc1p⟩ := colN_of_small (LG ea eb) E1 (C.clq_le hcl)
  obtain ⟨e0, he0⟩ := hne1
  obtain ⟨c2, hc2b, hc2p⟩ := (C.hmin e0 (h1 he0)).sub (T := E \ E1) (fun x hx =>
    Finset.mem_erase.mpr ⟨fun h => (Finset.mem_sdiff.mp hx).2 (h ▸ he0), (Finset.mem_sdiff.mp hx).1⟩)
  apply C.hnot
  refine ⟨fun e => if e ∈ E1 then c1 e else c2 e, ?_, ?_⟩
  · intro e he
    by_cases h : e ∈ E1
    · simp only [if_pos h]; exact hc1b e h
    · simp only [if_neg h]; exact hc2b e (Finset.mem_sdiff.mpr ⟨he, h⟩)
  · intro a ha b hb hab
    by_cases h1a : a ∈ E1 <;> by_cases h1b : b ∈ E1
    · simp only [if_pos h1a, if_pos h1b]; exact hc1p a h1a b h1b hab
    · exact absurd hab (hsep a h1a b hb h1b)
    · exact absurd hab.symm (hsep b h1b a ha h1a)
    · simp only [if_neg h1a, if_neg h1b]
      exact hc2p a (Finset.mem_sdiff.mpr ⟨ha, h1a⟩) b (Finset.mem_sdiff.mpr ⟨hb, h1b⟩) hab

lemma Ctx.deg_le (C : Ctx ea eb s t E) (u : Fin m) :
    (star (ea := ea) (eb := eb) E u).card ≤ s + t - 2 :=
  C.clq_le (clq_star fun _ he => (mem_star.mp he).2)

/-- **Some vertex has degree `≥ s`** (greedy colouring, using `s ≤ t`). -/
lemma Ctx.exists_deg (C : Ctx ea eb s t E) : ∃ u, s ≤ (star (ea := ea) (eb := eb) E u).card := by
  by_contra h
  push Not at h
  apply C.hnot
  have hd : ∀ e ∈ E, (E.filter ((LG ea eb).Adj e)).card ≤ 2 * s - 4 := by
    intro e he
    have hsub : E.filter ((LG ea eb).Adj e) ⊆ ((star (ea := ea) (eb := eb) E (ea e)).erase e) ∪
        ((star (ea := ea) (eb := eb) E (eb e)).erase e) := by
      intro f hf
      obtain ⟨hfE, hadj⟩ := Finset.mem_filter.mp hf
      obtain ⟨hef, u, heu, hfu⟩ := hadj
      rcases heu with rfl | rfl
      · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hef.symm, mem_star.mpr ⟨hfE, hfu⟩⟩)
      · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hef.symm, mem_star.mpr ⟨hfE, hfu⟩⟩)
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_union_le ((star (ea := ea) (eb := eb) E (ea e)).erase e)
      ((star (ea := ea) (eb := eb) E (eb e)).erase e)
    have h3 := Finset.card_erase_of_mem (mem_star.mpr ⟨he, Or.inl rfl⟩ :
      e ∈ star (ea := ea) (eb := eb) E (ea e))
    have h4 := Finset.card_erase_of_mem (mem_star.mpr ⟨he, Or.inr rfl⟩ :
      e ∈ star (ea := ea) (eb := eb) E (eb e))
    have h5 := h (ea e)
    have h6 := h (eb e)
    omega
  exact (colN_of_maxdeg (LG ea eb) E (2 * s - 4) hd).mono (by have := C.hs; have := C.hst; omega)

end Context

/-! ## Other ends of edges -/

section Oth

variable {ea eb : Fin n → Fin m}

/-- The other end of the edge `e` seen from `v`. -/
def oth (ea eb : Fin n → Fin m) (e : Fin n) (v : Fin m) : Fin m := if ea e = v then eb e else ea e

lemma inc_oth {e : Fin n} {v : Fin m} (_h : Inc ea eb e v) : Inc ea eb e (oth ea eb e v) := by
  unfold oth Inc
  by_cases h1 : ea e = v
  · rw [if_pos h1]; exact Or.inr rfl
  · rw [if_neg h1]; exact Or.inl rfl

lemma oth_ne (hne : ∀ e, ea e ≠ eb e) {e : Fin n} {v : Fin m} (h : Inc ea eb e v) :
    oth ea eb e v ≠ v := by
  unfold oth
  by_cases h1 : ea e = v
  · rw [if_pos h1]; intro h2; exact hne e (h1.trans h2.symm)
  · rw [if_neg h1]
    intro h2
    exact hne e (h2.trans (h.resolve_left h1).symm)

lemma ends {e : Fin n} {v w : Fin m} (h : Inc ea eb e v) (hw : Inc ea eb e w) :
    w = v ∨ w = oth ea eb e v := by
  unfold oth
  by_cases h1 : ea e = v
  · rw [if_pos h1]
    rcases hw with hw | hw
    · left; rw [← hw, h1]
    · right; rw [hw]
  · rw [if_neg h1]
    have h2 : eb e = v := h.resolve_left h1
    rcases hw with hw | hw
    · right; rw [hw]
    · left; rw [← hw, h2]

lemma oth_oth (hne : ∀ e, ea e ≠ eb e) {e : Fin n} {v : Fin m} (h : Inc ea eb e v) :
    oth ea eb e (oth ea eb e v) = v := by
  unfold oth
  by_cases h1 : ea e = v
  · rw [if_pos h1, if_neg (hne e)]; exact h1
  · rw [if_neg h1, if_pos rfl]; exact h.resolve_left h1

end Oth

/-! ## The Kostochka–Stiebitz recolouring lemmas -/

section Context2

variable {ea eb : Fin n → Fin m} {s t : ℕ} {E : Finset (Fin n)}

/-- **(a)** After removing an `s`-star at `v`, some colour `< t - 1` is missing at `v`. -/
lemma Ctx.miss (C : Ctx ea eb s t E) {E' : Finset (Fin n)} (hE'E : E' ⊆ E) (hE'c : E'.card = s)
    {v : Fin m} (hv : ∀ e ∈ E', Inc ea eb e v) {φ : Fin n → ℕ}
    (_hφb : ∀ e ∈ E \ E', φ e < t - 1) :
    ∃ γ < t - 1, ∀ e ∈ E \ E', Inc ea eb e v → φ e ≠ γ := by
  have hsub : (E \ E').filter (fun e => Inc ea eb e v) ∪ E' ⊆ star (ea := ea) (eb := eb) E v := by
    intro e he
    rcases Finset.mem_union.mp he with he | he
    · obtain ⟨he1, he2⟩ := Finset.mem_filter.mp he
      exact mem_star.mpr ⟨(Finset.mem_sdiff.mp he1).1, he2⟩
    · exact mem_star.mpr ⟨hE'E he, hv e he⟩
  have hdisj : Disjoint ((E \ E').filter (fun e => Inc ea eb e v)) E' := by
    rw [Finset.disjoint_left]
    intro e he he'
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp he).1).2 he'
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj] at h1
  have h2 := C.deg_le v
  have h3 := Finset.card_image_le (s := (E \ E').filter (fun e => Inc ea eb e v)) (f := φ)
  have hst := C.hst
  have hs := C.hs
  have hlt : (((E \ E').filter (fun e => Inc ea eb e v)).image φ).card <
      (Finset.range (t - 1)).card := by
    rw [Finset.card_range]; omega
  obtain ⟨γ, hγ, hγS⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨γ, Finset.mem_range.mp hγ, fun e he hev h => hγS ?_⟩
  exact Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨he, hev⟩, h⟩

/-- **Recolouring core** (Kostochka–Stiebitz): let `E'` be an `s`-clique, `φ` a `(t-1)`-colouring of
the rest, `ex ≠ ey ∈ E'` with `ex` joining `v ≠ x`, `γ` a colour missing at `v` such that no
`γ`-edge at `x` touches `ey`.  Then `E` would be `(s+t-2)`-colourable. -/
lemma Ctx.core (C : Ctx ea eb s t E) {E' : Finset (Fin n)} (_hE'E : E' ⊆ E) (hE'c : E'.card = s)
    {φ : Fin n → ℕ} (hφb : ∀ e ∈ E \ E', φ e < t - 1) (hφp : Prp ea eb (E \ E') φ)
    {ex ey : Fin n} (hex : ex ∈ E') (hey : ey ∈ E') (hxy : ex ≠ ey) {v x : Fin m}
    (hexv : Inc ea eb ex v) (hexx : Inc ea eb ex x) (hvx : v ≠ x) {γ : ℕ} (hγ : γ < t - 1)
    (hγv : ∀ e ∈ E \ E', Inc ea eb e v → φ e ≠ γ)
    (hfx : ∀ f ∈ E \ E', φ f = γ → Inc ea eb f x → ¬ (LG ea eb).Adj f ey) : False := by
  have hs := C.hs
  have hst := C.hst
  set D := (E'.erase ex).erase ey with hD
  have hDc : D.card = s - 2 := by
    rw [hD, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxy.symm, hey⟩),
      Finset.card_erase_of_mem hex, hE'c]
    omega
  have hsplit : ∀ e ∈ E', e ≠ ex → e ≠ ey → e ∈ D := fun e he h1 h2 =>
    Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, he⟩⟩
  have hDx : ∀ e ∈ D, e ≠ ex := fun e he => (Finset.mem_erase.mp (Finset.mem_erase.mp he).2).1
  have hDy : ∀ e ∈ D, e ≠ ey := fun e he => (Finset.mem_erase.mp he).1
  have hexend : ∀ w, Inc ea eb ex w → w = v ∨ w = x := fun w hw => inc_two hexv hexx hvx hw
  let g1 : Fin n → ℕ := fun e => if e = ex then γ else if e = ey then t - 1 else
    if h : e ∈ D then t + (D.equivFin ⟨e, h⟩).val else 0
  let g2 : Fin n → ℕ := fun e => if φ e = γ ∧ Inc ea eb e x then t - 1 else φ e
  have g1x : g1 ex = γ := by simp only [g1, if_pos rfl]
  have g1y : g1 ey = t - 1 := by simp only [g1, if_neg hxy.symm, ↓reduceIte]
  have g1D : ∀ e (h : e ∈ D), g1 e = t + (D.equivFin ⟨e, h⟩).val := by
    intro e h
    simp only [g1, if_neg (hDx e h), if_neg (hDy e h), dif_pos h]
  have g1b : ∀ e, g1 e < s + t - 2 := by
    intro e
    simp only [g1]
    split_ifs with h1 h2 h3
    · omega
    · omega
    · have := (D.equivFin ⟨e, h3⟩).isLt; omega
    · omega
  have hcl : ∀ e ∈ E', e = ex ∨ e = ey ∨ e ∈ D := by
    intro e he
    by_cases h1 : e = ex
    · exact Or.inl h1
    by_cases h2 : e = ey
    · exact Or.inr (Or.inl h2)
    exact Or.inr (Or.inr (hsplit e he h1 h2))
  have g1inj : ∀ a ∈ E', ∀ b ∈ E', g1 a = g1 b → a = b := by
    intro a ha b hb h
    rcases hcl a ha with h1 | h1 | h1 <;> rcases hcl b hb with h2 | h2 | h2
    · rw [h1, h2]
    · rw [h1, h2, g1x, g1y] at h; omega
    · rw [h1, g1x, g1D b h2] at h; omega
    · rw [h1, h2, g1x, g1y] at h; omega
    · rw [h1, h2]
    · rw [h1, g1y, g1D b h2] at h; omega
    · rw [h2, g1x, g1D a h1] at h; omega
    · rw [h2, g1y, g1D a h1] at h; omega
    · rw [g1D a h1, g1D b h2] at h
      have h3 : D.equivFin ⟨a, h1⟩ = D.equivFin ⟨b, h2⟩ := Fin.ext (by omega)
      exact congrArg Subtype.val (D.equivFin.injective h3)
  have g2le : ∀ e ∈ E \ E', g2 e ≤ t - 1 := by
    intro e he
    have := hφb e he
    simp only [g2]
    split_ifs <;> omega
  have g2p : Prp ea eb (E \ E') g2 := by
    intro a ha b hb hab h
    have hpa := hφb a ha
    have hpb := hφb b hb
    have hpp := hφp a ha b hb hab
    by_cases h1 : φ a = γ ∧ Inc ea eb a x
    · by_cases h2 : φ b = γ ∧ Inc ea eb b x
      · exact hpp (h1.1.trans h2.1.symm)
      · simp only [g2, if_pos h1, if_neg h2] at h; omega
    · by_cases h2 : φ b = γ ∧ Inc ea eb b x
      · simp only [g2, if_neg h1, if_pos h2] at h; omega
      · simp only [g2, if_neg h1, if_neg h2] at h; exact hpp h
  have mixed : ∀ a ∈ E', ∀ b ∈ E \ E', (LG ea eb).Adj a b → g1 a ≠ g2 b := by
    intro a ha b hb hab h
    have hpb := hφb b hb
    rcases hcl a ha with h1 | h1 | h1
    · rw [h1, g1x] at h
      rw [h1] at hab
      by_cases hc : φ b = γ ∧ Inc ea eb b x
      · simp only [g2, if_pos hc] at h; omega
      · simp only [g2, if_neg hc] at h
        obtain ⟨-, w, hw1, hw2⟩ := hab
        rcases hexend w hw1 with hw | hw
        · rw [hw] at hw2; exact hγv b hb hw2 h.symm
        · rw [hw] at hw2; exact hc ⟨h.symm, hw2⟩
    · rw [h1, g1y] at h
      rw [h1] at hab
      by_cases hc : φ b = γ ∧ Inc ea eb b x
      · exact hfx b hb hc.1 hc.2 hab.symm
      · simp only [g2, if_neg hc] at h; omega
    · rw [g1D a h1] at h
      by_cases hc : φ b = γ ∧ Inc ea eb b x
      · simp only [g2, if_pos hc] at h; omega
      · simp only [g2, if_neg hc] at h; omega
  apply C.hnot
  refine ⟨fun e => if e ∈ E' then g1 e else g2 e, ?_, ?_⟩
  · intro e he
    dsimp only
    split_ifs with h
    · exact g1b e
    · have := g2le e (Finset.mem_sdiff.mpr ⟨he, h⟩)
      omega
  · intro a ha b hb hab
    dsimp only
    by_cases hA : a ∈ E' <;> by_cases hB : b ∈ E'
    · rw [if_pos hA, if_pos hB]; intro h; exact hab.ne (g1inj a hA b hB h)
    · rw [if_pos hA, if_neg hB]; exact mixed a hA b (Finset.mem_sdiff.mpr ⟨hb, hB⟩) hab
    · rw [if_neg hA, if_pos hB]
      intro h
      exact mixed b hB a (Finset.mem_sdiff.mpr ⟨ha, hA⟩) hab.symm h.symm
    · rw [if_neg hA, if_neg hB]
      exact g2p a (Finset.mem_sdiff.mpr ⟨ha, hA⟩) b (Finset.mem_sdiff.mpr ⟨hb, hB⟩) hab

/-- **(b)** For an `s`-star at `v` and a colour `γ` missing at `v`, any two ends `x ≠ y` of the
star are joined by a `γ`-edge. -/
lemma Ctx.star_b (C : Ctx ea eb s t E) {E' : Finset (Fin n)} (hE'E : E' ⊆ E) (hE'c : E'.card = s)
    {v : Fin m} (hv : ∀ e ∈ E', Inc ea eb e v) {φ : Fin n → ℕ} (hφb : ∀ e ∈ E \ E', φ e < t - 1)
    (hφp : Prp ea eb (E \ E') φ) {γ : ℕ} (hγ : γ < t - 1)
    (hγv : ∀ e ∈ E \ E', Inc ea eb e v → φ e ≠ γ) {ex ey : Fin n} (hex : ex ∈ E') (hey : ey ∈ E')
    {x y : Fin m} (hexx : Inc ea eb ex x) (heyy : Inc ea eb ey y) (hxv : x ≠ v) (hyv : y ≠ v)
    (hxy : x ≠ y) : ∃ e ∈ E \ E', φ e = γ ∧ Inc ea eb e x ∧ Inc ea eb e y := by
  by_contra hno
  push Not at hno
  have hexy : ex ≠ ey := by
    intro h
    rw [← h] at heyy
    exact inc_three (hv ex hex) hexx heyy hxv.symm hyv.symm hxy
  refine C.core hE'E hE'c hφb hφp hex hey hexy (hv ex hex) hexx hxv.symm hγ hγv ?_
  intro f hf hfγ hfx hadj
  obtain ⟨-, w, hfw, hyw⟩ := hadj
  rcases inc_two (hv ey hey) heyy hyv.symm hyw with h | h
  · rw [h] at hfw; exact hγv f hf hfw hfγ
  · rw [h] at hfw; exact hno f hf hfγ hfx hfw

/-- **(c1)** Two neighbours of a vertex of degree `≥ s` are adjacent. -/
lemma Ctx.nbr_adj (C : Ctx ea eb s t E) {w x y : Fin m} {ex ey : Fin n} (hexE : ex ∈ E)
    (heyE : ey ∈ E) (hexw : Inc ea eb ex w) (hexx : Inc ea eb ex x) (heyw : Inc ea eb ey w)
    (heyy : Inc ea eb ey y) (hxw : x ≠ w) (hyw : y ≠ w) (hxy : x ≠ y)
    (hdeg : s ≤ (star (ea := ea) (eb := eb) E w).card) :
    ∃ e ∈ E, Inc ea eb e x ∧ Inc ea eb e y := by
  have hsub : ({ex, ey} : Finset (Fin n)) ⊆ star (ea := ea) (eb := eb) E w := by
    intro e he
    rcases Finset.mem_insert.mp he with h | h
    · rw [h]; exact mem_star.mpr ⟨hexE, hexw⟩
    · rw [Finset.mem_singleton.mp h]; exact mem_star.mpr ⟨heyE, heyw⟩
  obtain ⟨E', h1, h2, h3⟩ := Finset.exists_subsuperset_card_eq hsub
    (Finset.card_le_two.trans C.hs) hdeg
  have hE'E : E' ⊆ E := fun e he => (mem_star.mp (h2 he)).1
  have hE'w : ∀ e ∈ E', Inc ea eb e w := fun e he => (mem_star.mp (h2 he)).2
  obtain ⟨φ, hφb, hφp⟩ := C.hS E' (clq_star hE'w) h3
  obtain ⟨γ, hγ, hγv⟩ := C.miss hE'E h3 hE'w hφb
  obtain ⟨e, he, -, h4, h5⟩ := C.star_b hE'E h3 hE'w hφb hφp hγ hγv
    (h1 (Finset.mem_insert_self ex {ey})) (h1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self ey)))
    hexx heyy hxw hyw hxy
  exact ⟨e, (Finset.mem_sdiff.mp he).1, h4, h5⟩

/-- **(c2)** For `s ≥ 3`, a vertex of degree `≥ s` has no three distinct neighbours. -/
lemma Ctx.no_three (C : Ctx ea eb s t E) (hs3 : 3 ≤ s) {w x y z : Fin m} {ex ey ez : Fin n}
    (hexE : ex ∈ E) (heyE : ey ∈ E) (hezE : ez ∈ E)
    (hexw : Inc ea eb ex w) (hexx : Inc ea eb ex x) (heyw : Inc ea eb ey w) (heyy : Inc ea eb ey y)
    (hezw : Inc ea eb ez w) (hezz : Inc ea eb ez z)
    (hxw : x ≠ w) (hyw : y ≠ w) (hzw : z ≠ w) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hdeg : s ≤ (star (ea := ea) (eb := eb) E w).card) : False := by
  have hsub : ({ex, ey, ez} : Finset (Fin n)) ⊆ star (ea := ea) (eb := eb) E w := by
    intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with h | h | h
    · rw [h]; exact mem_star.mpr ⟨hexE, hexw⟩
    · rw [h]; exact mem_star.mpr ⟨heyE, heyw⟩
    · rw [h]; exact mem_star.mpr ⟨hezE, hezw⟩
  obtain ⟨E', h1, h2, h3⟩ := Finset.exists_subsuperset_card_eq hsub
    (Finset.card_le_three.trans hs3) hdeg
  have hE'E : E' ⊆ E := fun e he => (mem_star.mp (h2 he)).1
  have hE'w : ∀ e ∈ E', Inc ea eb e w := fun e he => (mem_star.mp (h2 he)).2
  obtain ⟨φ, hφb, hφp⟩ := C.hS E' (clq_star hE'w) h3
  obtain ⟨γ, hγ, hγv⟩ := C.miss hE'E h3 hE'w hφb
  have mx : ex ∈ E' := h1 (by simp)
  have my : ey ∈ E' := h1 (by simp)
  have mz : ez ∈ E' := h1 (by simp)
  obtain ⟨f1, hf1, hf1γ, hf1x, hf1y⟩ :=
    C.star_b hE'E h3 hE'w hφb hφp hγ hγv mx my hexx heyy hxw hyw hxy
  obtain ⟨f2, hf2, hf2γ, hf2x, hf2z⟩ :=
    C.star_b hE'E h3 hE'w hφb hφp hγ hγv mx mz hexx hezz hxw hzw hxz
  have hne : f1 ≠ f2 := by
    intro h
    rw [← h] at hf2z
    exact inc_three hf1x hf1y hf2z hxy hxz hyz
  exact hφp f1 hf1 f2 hf2 (lg_adj hne hf1x hf2x) (hf1γ.trans hf2γ.symm)

/-- **(c3)** A vertex of degree `≥ s` has two distinct neighbours (uses criticality). -/
lemma Ctx.two_nbrs (C : Ctx ea eb s t E) {w : Fin m}
    (hdeg : s ≤ (star (ea := ea) (eb := eb) E w).card) :
    ∃ ex ∈ E, ∃ ey ∈ E, ∃ x y : Fin m, Inc ea eb ex w ∧ Inc ea eb ex x ∧ Inc ea eb ey w ∧
      Inc ea eb ey y ∧ x ≠ w ∧ y ≠ w ∧ x ≠ y := by
  have hs := C.hs
  obtain ⟨e0, he0⟩ : (star (ea := ea) (eb := eb) E w).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨he0E, he0w⟩ := mem_star.mp he0
  obtain ⟨w', hw'⟩ : ∃ w', w' = oth ea eb e0 w := ⟨_, rfl⟩
  have hw'w : w' ≠ w := hw' ▸ oth_ne C.hne he0w
  have he0w' : Inc ea eb e0 w' := hw' ▸ inc_oth he0w
  by_contra hno
  have hall : ∀ e ∈ E, Inc ea eb e w → Inc ea eb e w' := by
    intro e he hew
    by_contra hew'
    apply hno
    refine ⟨e0, he0E, e, he, w', oth ea eb e w, he0w, he0w', hew, inc_oth hew, hw'w,
      oth_ne C.hne hew, ?_⟩
    intro h
    rw [h] at hew'
    exact hew' (inc_oth hew)
  by_cases hx : ∃ f ∈ E, ∃ x, Inc ea eb f w' ∧ Inc ea eb f x ∧ x ≠ w ∧ x ≠ w'
  · obtain ⟨f, hfE, x, hfw', hfx, hxw, hxw'⟩ := hx
    have hdeg' : s ≤ (star (ea := ea) (eb := eb) E w').card := by
      have hsub : star (ea := ea) (eb := eb) E w ⊆ star (ea := ea) (eb := eb) E w' := fun e he =>
        mem_star.mpr ⟨(mem_star.mp he).1, hall e (mem_star.mp he).1 (mem_star.mp he).2⟩
      exact hdeg.trans (Finset.card_le_card hsub)
    obtain ⟨e, heE, hew, hex⟩ :=
      C.nbr_adj he0E hfE he0w' he0w hfw' hfx hw'w.symm hxw' (Ne.symm hxw) hdeg'
    exact inc_three hew hex (hall e heE hew) (Ne.symm hxw) hw'w.symm hxw'
  · push Not at hx
    refine C.separate (E1 := star (ea := ea) (eb := eb) E w') (fun e he => (mem_star.mp he).1)
      ⟨e0, mem_star.mpr ⟨he0E, he0w'⟩⟩ (clq_star fun e he => (mem_star.mp he).2) ?_
    intro e he f hfE hf hadj
    obtain ⟨-, u, heu, hfu⟩ := hadj
    apply hf
    refine mem_star.mpr ⟨hfE, ?_⟩
    have heu' : u = w ∨ u = w' := by
      by_contra h
      push Not at h
      exact h.2 (hx e (mem_star.mp he).1 u (mem_star.mp he).2 heu h.1)
    rcases heu' with h | h
    · rw [h] at hfu; exact hall f hfE hfu
    · rw [h] at hfu; exact hfu

/-- **Case `s ≥ 3`, core**: `u` of degree `≥ s` with neighbours exactly `x, y`, and `x` having a
third neighbour `z`. -/
lemma Ctx.case1_core (C : Ctx ea eb s t E) (hs3 : 3 ≤ s) {u x y z : Fin m} {ex exy f : Fin n}
    (hxu : x ≠ u) (hyu : y ≠ u) (hxy : x ≠ y)
    (hdeg : s ≤ (star (ea := ea) (eb := eb) E u).card)
    (hu : ∀ e ∈ E, Inc ea eb e u → Inc ea eb e x ∨ Inc ea eb e y)
    (hexE : ex ∈ E) (hexu : Inc ea eb ex u) (hexx : Inc ea eb ex x)
    (hexyE : exy ∈ E) (hexyx : Inc ea eb exy x) (hexyy : Inc ea eb exy y)
    (hfE : f ∈ E) (hfx : Inc ea eb f x) (hfz : Inc ea eb f z) (hzu : z ≠ u) (hzx : z ≠ x)
    (hzy : z ≠ y) : False := by
  have hs := C.hs
  have hst := C.hst
  have hdx : (star (ea := ea) (eb := eb) E x).card < s := by
    by_contra h
    push Not at h
    exact C.no_three hs3 hexE hexyE hfE hexx hexu hexyx hexyy hfx hfz hxu.symm hxy.symm hzx
      hyu.symm hzu.symm hzy.symm h
  have hE1x : E.filter (fun e => Inc ea eb e x ∧ (Inc ea eb e u ∨ Inc ea eb e y)) ⊆
      star (ea := ea) (eb := eb) E x := fun e he => by
    obtain ⟨h1, h2, -⟩ := Finset.mem_filter.mp he
    exact mem_star.mpr ⟨h1, h2⟩
  set E1 := E.filter (fun e => Inc ea eb e x ∧ (Inc ea eb e u ∨ Inc ea eb e y)) with hE1
  set E2 := E.filter (fun e => Inc ea eb e u ∧ Inc ea eb e y) with hE2
  have hdisj : Disjoint E1 E2 := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    obtain ⟨-, h1, -⟩ := Finset.mem_filter.mp he1
    obtain ⟨-, h2, h3⟩ := Finset.mem_filter.mp he2
    exact inc_three h1 h2 h3 hxu hxy hyu.symm
  have hcov : star (ea := ea) (eb := eb) E u ⊆ E1 ∪ E2 := by
    intro e he
    obtain ⟨heE, heu⟩ := mem_star.mp he
    rcases hu e heE heu with h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨heE, h, Or.inl heu⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨heE, heu, h⟩)
  have c1 := Finset.card_le_card hE1x
  have c2 := Finset.card_le_card hcov
  rw [Finset.card_union_of_disjoint hdisj] at c2
  have hexE1 : ex ∈ E1 := Finset.mem_filter.mpr ⟨hexE, hexx, Or.inl hexu⟩
  have c3 : 1 ≤ E1.card := Finset.card_pos.mpr ⟨ex, hexE1⟩
  obtain ⟨E2', hE2'2, hE2'c⟩ := Finset.exists_subset_card_eq (s := E2) (n := s - E1.card)
    (by omega)
  obtain ⟨e2, he2⟩ : E2'.Nonempty := Finset.card_pos.mp (by omega)
  have he2E2 := hE2'2 he2
  obtain ⟨-, he2u, he2y⟩ := Finset.mem_filter.mp he2E2
  have hdisj' : Disjoint E1 E2' := Finset.disjoint_of_subset_right hE2'2 hdisj
  have hE'c : (E1 ∪ E2').card = s := by
    rw [Finset.card_union_of_disjoint hdisj', hE2'c]; omega
  have hE'E : E1 ∪ E2' ⊆ E := by
    intro e he
    rcases Finset.mem_union.mp he with h | h
    · exact (Finset.mem_filter.mp h).1
    · exact (Finset.mem_filter.mp (hE2'2 h)).1
  have htri : ∀ e ∈ (E1 ∪ E2') ∪ star (ea := ea) (eb := eb) E u, ∀ w, Inc ea eb e w →
      w = u ∨ w = x ∨ w = y := by
    intro e he w hw
    rcases Finset.mem_union.mp he with he | he
    · rcases Finset.mem_union.mp he with he | he
      · obtain ⟨-, h1, h2⟩ := Finset.mem_filter.mp he
        rcases h2 with h2 | h2
        · rcases inc_two h2 h1 hxu.symm hw with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
        · rcases inc_two h1 h2 hxy hw with h | h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr h)
      · obtain ⟨-, h1, h2⟩ := Finset.mem_filter.mp (hE2'2 he)
        rcases inc_two h1 h2 hyu.symm hw with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
    · obtain ⟨heE, heu⟩ := mem_star.mp he
      rcases hu e heE heu with h2 | h2
      · rcases inc_two heu h2 hxu.symm hw with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      · rcases inc_two heu h2 hyu.symm hw with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
  have hE'cl : IsClq (LG ea eb) (E1 ∪ E2') :=
    clq_tri C.hne (fun e he w hw => htri e (Finset.mem_union_left _ he) w hw)
  obtain ⟨φ, hφb, hφp⟩ := C.hS (E1 ∪ E2') hE'cl hE'c
  have hmiss : ∃ γ < t - 1, ∀ e ∈ E \ (E1 ∪ E2'), Inc ea eb e u → φ e ≠ γ := by
    by_contra hno
    push Not at hno
    have hK : IsClq (LG ea eb) ((E1 ∪ E2') ∪ (E \ (E1 ∪ E2')).filter (fun e => Inc ea eb e u)) := by
      refine clq_tri C.hne (fun e he w hw => htri e ?_ w hw)
      rcases Finset.mem_union.mp he with h | h
      · exact Finset.mem_union_left _ h
      · obtain ⟨h1, h2⟩ := Finset.mem_filter.mp h
        exact Finset.mem_union_right _ (mem_star.mpr ⟨(Finset.mem_sdiff.mp h1).1, h2⟩)
    have hdS : Disjoint (E1 ∪ E2') ((E \ (E1 ∪ E2')).filter (fun e => Inc ea eb e u)) := by
      rw [Finset.disjoint_left]
      intro e he hS'
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hS').1).2 he
    have hcov2 : Finset.range (t - 1) ⊆
        ((E \ (E1 ∪ E2')).filter (fun e => Inc ea eb e u)).image φ := by
      intro γ hγ
      obtain ⟨e, he, heu, hγe⟩ := hno γ (Finset.mem_range.mp hγ)
      exact Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨he, heu⟩, hγe⟩
    have k1 := Finset.card_le_card hcov2
    have k2 := Finset.card_image_le (s := (E \ (E1 ∪ E2')).filter (fun e => Inc ea eb e u)) (f := φ)
    have k3 := C.clq_le hK
    rw [Finset.card_union_of_disjoint hdS] at k3
    rw [Finset.card_range] at k1
    omega
  obtain ⟨γ, hγ, hγu⟩ := hmiss
  have hexE' : ex ∈ E1 ∪ E2' := Finset.mem_union_left _ hexE1
  have he2E' : e2 ∈ E1 ∪ E2' := Finset.mem_union_right _ he2
  have hne2 : ex ≠ e2 := fun h => Finset.disjoint_left.mp hdisj hexE1 (h ▸ he2E2)
  refine C.core hE'E hE'c hφb hφp hexE' he2E' hne2 hexu hexx hxu.symm hγ hγu ?_
  intro f' hf' hf'γ hf'x hadj
  obtain ⟨-, w, hf'w, he2w⟩ := hadj
  rcases inc_two he2u he2y hyu.symm he2w with h | h
  · rw [h] at hf'w; exact hγu f' hf' hf'w hf'γ
  · rw [h] at hf'w
    exact (Finset.mem_sdiff.mp hf').2 (Finset.mem_union_left _
      (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hf').1, hf'x, Or.inr hf'w⟩))

/-- **Case `s ≥ 3`** of Kostochka–Stiebitz. -/
lemma Ctx.case1 (C : Ctx ea eb s t E) (hs3 : 3 ≤ s) : False := by
  obtain ⟨u, hdeg⟩ := C.exists_deg
  obtain ⟨ex, hexE, ey, heyE, x, y, hexu, hexx, heyu, heyy, hxu, hyu, hxy⟩ := C.two_nbrs hdeg
  have hu : ∀ e ∈ E, Inc ea eb e u → Inc ea eb e x ∨ Inc ea eb e y := by
    intro e he heu
    by_contra h
    push Not at h
    have hz : oth ea eb e u ≠ u := oth_ne C.hne heu
    have hzx : oth ea eb e u ≠ x := fun h' => h.1 (h' ▸ inc_oth heu)
    have hzy : oth ea eb e u ≠ y := fun h' => h.2 (h' ▸ inc_oth heu)
    exact C.no_three hs3 hexE heyE he hexu hexx heyu heyy heu (inc_oth heu) hxu hyu hz hxy
      hzx.symm hzy.symm hdeg
  obtain ⟨exy, hexyE, hexyx, hexyy⟩ := C.nbr_adj hexE heyE hexu hexx heyu heyy hxu hyu hxy hdeg
  by_cases hX : ∃ f ∈ E, ∃ z, Inc ea eb f x ∧ Inc ea eb f z ∧ z ≠ u ∧ z ≠ x ∧ z ≠ y
  · obtain ⟨f, hfE, z, hfx, hfz, hzu, hzx, hzy⟩ := hX
    exact C.case1_core hs3 hxu hyu hxy hdeg hu hexE hexu hexx hexyE hexyx hexyy hfE hfx hfz
      hzu hzx hzy
  by_cases hY : ∃ f ∈ E, ∃ z, Inc ea eb f y ∧ Inc ea eb f z ∧ z ≠ u ∧ z ≠ x ∧ z ≠ y
  · obtain ⟨f, hfE, z, hfy, hfz, hzu, hzx, hzy⟩ := hY
    exact C.case1_core hs3 hyu hxu hxy.symm hdeg (fun e he heu => (hu e he heu).symm) heyE heyu
      heyy hexyE hexyy hexyx hfE hfy hfz hzu hzy hzx
  push Not at hX hY
  have hend : ∀ e ∈ E.filter (fun e => Inc ea eb e u ∨ Inc ea eb e x ∨ Inc ea eb e y), ∀ w,
      Inc ea eb e w → w = u ∨ w = x ∨ w = y := by
    intro e he w hw
    obtain ⟨heE, h⟩ := Finset.mem_filter.mp he
    by_contra hw'
    push Not at hw'
    rcases h with h | h | h
    · rcases hu e heE h with h2 | h2
      · exact hw'.2.1 ((inc_two h h2 hxu.symm hw).resolve_left hw'.1)
      · exact hw'.2.2 ((inc_two h h2 hyu.symm hw).resolve_left hw'.1)
    · exact hw'.2.2 (hX e heE w h hw hw'.1 hw'.2.1)
    · exact hw'.2.2 (hY e heE w h hw hw'.1 hw'.2.1)
  refine C.separate (E1 := E.filter (fun e => Inc ea eb e u ∨ Inc ea eb e x ∨ Inc ea eb e y))
    (Finset.filter_subset _ _) ⟨ex, Finset.mem_filter.mpr ⟨hexE, Or.inl hexu⟩⟩
    (clq_tri C.hne hend) ?_
  intro e he f hfE hf hadj
  obtain ⟨-, w, hew, hfw⟩ := hadj
  apply hf
  refine Finset.mem_filter.mpr ⟨hfE, ?_⟩
  rcases hend e he w hew with h | h | h
  · rw [h] at hfw; exact Or.inl hfw
  · rw [h] at hfw; exact Or.inr (Or.inl hfw)
  · rw [h] at hfw; exact Or.inr (Or.inr hfw)

end Context2



/-! ## Alternating orbits of two pairings -/

section Orbit

variable (p q : Fin m → Fin m)

/-- The orbit of `v` under `p ∘ q`. -/
noncomputable def orb (v : Fin m) : Finset (Fin m) := Finset.univ.filter (fun x => ∃ i, (p ∘ q)^[i] v = x)

variable {p q}

lemma mem_orb {v x : Fin m} : x ∈ orb p q v ↔ ∃ i, (p ∘ q)^[i] v = x := by
  simp [orb]

lemma orb_self (v : Fin m) : v ∈ orb p q v := mem_orb.mpr ⟨0, rfl⟩

lemma comp_inv (hp : ∀ x, p (p x) = x) (hq : ∀ x, q (q x) = x) (x : Fin m) :
    (p ∘ q) ((q ∘ p) x) = x := by
  simp only [Function.comp_apply, hq, hp]

lemma iter_p (hp : ∀ x, p (p x) = x) {v : Fin m} (hv : p v = v) :
    ∀ i, p ((p ∘ q)^[i] v) = (q ∘ p)^[i] v := by
  intro i
  induction i with
  | zero => simpa using hv
  | succ i ih =>
    rw [Function.iterate_succ_apply' (p ∘ q), Function.iterate_succ_apply' (q ∘ p), ← ih]
    simp only [Function.comp_apply, hp]

lemma iter_q (hp : ∀ x, p (p x) = x) {v : Fin m} (hv : p v = v) (i : ℕ) :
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
  let e : Equiv.Perm (Fin m) :=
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

lemma orb_closed (hp : ∀ x, p (p x) = x) (hq : ∀ x, q (q x) = x) {v : Fin m} (hv : p v = v) :
    ∀ x ∈ orb p q v, p x ∈ orb p q v ∧ q x ∈ orb p q v := by
  obtain ⟨N, hN, hper⟩ := exists_period hp hq
  intro x hx
  obtain ⟨i, rfl⟩ := mem_orb.mp hx
  refine ⟨mem_orb.mpr ⟨(N - 1) * i, ?_⟩, mem_orb.mpr ⟨(N - 1) * (i + 1), ?_⟩⟩
  · rw [iter_p hp hv, psi_iter hp hq hN hper]
  · rw [iter_q (q := q) hp hv, psi_iter hp hq hN hper]

lemma orb_trans (hp : ∀ x, p (p x) = x) (hq : ∀ x, q (q x) = x) {v u x : Fin m}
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
lemma orb_parity (hp : ∀ x, p (p x) = x) (hq : ∀ x, q (q x) = x) {v u w : Fin m}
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


/-- An orbit of `p ∘ q` through a `p`-fixed point contains at most two `p`-fixed points. -/
lemma orb_two (hp : ∀ x, p (p x) = x) (hq : ∀ x, q (q x) = x) {v u u' : Fin m}
    (hv : p v = v) (hu : u ∈ orb p q v) (hpu : p u = u) (hu' : u' ∈ orb p q v)
    (hpu' : p u' = u') : u = v ∨ u' = v ∨ u = u' := by
  obtain ⟨i, rfl⟩ := mem_orb.mp hu
  obtain ⟨j, rfl⟩ := mem_orb.mp hu'
  have hA : Function.IsPeriodicPt (p ∘ q) (i + i) v := by
    show (p ∘ q)^[i + i] v = v
    rw [Function.iterate_add_apply]
    conv_lhs => rw [← hpu, iter_p hp hv]
    exact iter_inv hp hq i v
  have hB : Function.IsPeriodicPt (p ∘ q) (j + j) v := by
    show (p ∘ q)^[j + j] v = v
    rw [Function.iterate_add_apply]
    conv_lhs => rw [← hpu', iter_p hp hv]
    exact iter_inv hp hq j v
  obtain ⟨N0, hN0, hper⟩ := exists_period hp hq
  have hmem : v ∈ Function.periodicPts (p ∘ q) := Function.mk_mem_periodicPts hN0 (hper v)
  have hN := Function.minimalPeriod_pos_of_mem_periodicPts hmem
  have h1 := hA.minimalPeriod_dvd
  have h2 := hB.minimalPeriod_dvd
  rw [← Function.iterate_mod_minimalPeriod_eq (n := i),
    ← Function.iterate_mod_minimalPeriod_eq (n := j)]
  generalize Function.minimalPeriod (p ∘ q) v = N at h1 h2 hN ⊢
  have key : ∀ k, N ∣ k + k → k % N = 0 ∨ 2 * (k % N) = N := by
    intro k hk
    have e0 := Nat.div_add_mod k N
    have e1 : k + k = N * (2 * (k / N)) + 2 * (k % N) := by
      rw [show N * (2 * (k / N)) = 2 * (N * (k / N)) by ring]; omega
    have hk2 : N ∣ 2 * (k % N) := by
      rw [e1] at hk
      exact (Nat.dvd_add_right (dvd_mul_right N _)).mp hk
    obtain ⟨c, hc⟩ := hk2
    have hlt : k % N < N := Nat.mod_lt k hN
    have hc2 : c < 2 := by
      by_contra hc2
      push Not at hc2
      have : N * 2 ≤ N * c := Nat.mul_le_mul_left N hc2
      omega
    interval_cases c <;> omega
  rcases key i h1 with hi | hi <;> rcases key j h2 with hj | hj
  · left; rw [hi]; rfl
  · left; rw [hi]; rfl
  · right; left; rw [hj]; rfl
  · right; right; rw [show i % N = j % N by omega]

/-- Of three `p`-fixed points, one has an orbit avoiding the other two. -/
lemma orb_three (hp : ∀ x, p (p x) = x) (hq : ∀ x, q (q x) = x) {x y z : Fin m}
    (hx : p x = x) (hy : p y = y) (hz : p z = z) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    (y ∉ orb p q x ∧ z ∉ orb p q x) ∨ (x ∉ orb p q y ∧ z ∉ orb p q y) ∨
      (x ∉ orb p q z ∧ y ∉ orb p q z) := by
  by_cases h1 : y ∈ orb p q x
  · have hz' : z ∉ orb p q x := by
      intro h2
      rcases orb_two hp hq hx h1 hy h2 hz with h | h | h
      · exact hxy h.symm
      · exact hxz h.symm
      · exact hyz h
    right; right
    constructor
    · intro h; exact hz' (orb_trans hp hq (orb_self x) h)
    · intro h; exact hz' (orb_trans hp hq h1 h)
  · by_cases h2 : z ∈ orb p q x
    · right; left
      constructor
      · intro h; exact h1 (orb_trans hp hq (orb_self x) h)
      · intro h; exact h1 (orb_trans hp hq h2 h)
    · left; exact ⟨h1, h2⟩

end Orbit

/-! ## Kempe chains of an edge colouring -/

section Kempe

variable {ea eb : Fin n → Fin m}

/-- The `γ`-partner of `v`: the other end of the `γ`-coloured edge of `F` at `v`, or `v`. -/
noncomputable def pc (ea eb : Fin n → Fin m) (F : Finset (Fin n)) (c : Fin n → ℕ) (γ : ℕ)
    (v : Fin m) : Fin m :=
  if h : ∃ e ∈ F, c e = γ ∧ Inc ea eb e v then oth ea eb (Classical.choose h) v else v

lemma pc_eq {F : Finset (Fin n)} {c : Fin n → ℕ} (hcp : Prp ea eb F c) {γ : ℕ} {e : Fin n}
    {v : Fin m} (he : e ∈ F) (hce : c e = γ) (hev : Inc ea eb e v) :
    pc ea eb F c γ v = oth ea eb e v := by
  have h : ∃ e ∈ F, c e = γ ∧ Inc ea eb e v := ⟨e, he, hce, hev⟩
  unfold pc
  rw [dif_pos h]
  obtain ⟨h1, h2, h3⟩ := Classical.choose_spec h
  rw [col_unique hcp h1 he h3 hev (h2.trans hce.symm)]

lemma pc_fix {F : Finset (Fin n)} {c : Fin n → ℕ} {γ : ℕ} {v : Fin m}
    (hno : ∀ e ∈ F, Inc ea eb e v → c e ≠ γ) : pc ea eb F c γ v = v := by
  unfold pc
  rw [dif_neg]
  rintro ⟨e, he, hce, hev⟩
  exact hno e he hev hce

lemma pc_inv (hne : ∀ e, ea e ≠ eb e) {F : Finset (Fin n)} {c : Fin n → ℕ} (hcp : Prp ea eb F c)
    {γ : ℕ} : ∀ v, pc ea eb F c γ (pc ea eb F c γ v) = v := by
  intro v
  by_cases h : ∃ e ∈ F, c e = γ ∧ Inc ea eb e v
  · obtain ⟨e, he, hce, hev⟩ := h
    rw [pc_eq hcp he hce hev, pc_eq hcp he hce (inc_oth hev), oth_oth hne hev]
  · have hf : pc ea eb F c γ v = v := by unfold pc; rw [dif_neg h]
    rw [hf, hf]

/-- **Kempe swap**: interchanging `α` and `β` on the `α/β`-chain of a vertex `u` missing `β`
gives a proper colouring in which `u` misses `α`, changing no edge at a vertex off the chain. -/
lemma kempe (hne : ∀ e, ea e ≠ eb e) {F : Finset (Fin n)} {c : Fin n → ℕ} (hcp : Prp ea eb F c)
    {α β : ℕ} (hab : α ≠ β) {u : Fin m} (hu : ∀ e ∈ F, Inc ea eb e u → c e ≠ β) :
    ∃ c' : Fin n → ℕ, Prp ea eb F c' ∧ (∀ e ∈ F, c' e = c e ∨ c' e = α ∨ c' e = β) ∧
      (∀ e ∈ F, Inc ea eb e u → c' e ≠ α) ∧
      (∀ e ∈ F, ∀ w, Inc ea eb e w → w ∉ orb (pc ea eb F c β) (pc ea eb F c α) u →
        c' e = c e) := by
  have hp : ∀ x, pc ea eb F c β (pc ea eb F c β x) = x := pc_inv hne hcp
  have hq : ∀ x, pc ea eb F c α (pc ea eb F c α x) = x := pc_inv hne hcp
  have hpu : pc ea eb F c β u = u := pc_fix hu
  have K1 : ∀ e ∈ F, (c e = α ∨ c e = β) → ∀ w, Inc ea eb e w →
      w ∈ orb (pc ea eb F c β) (pc ea eb F c α) u → ∀ z, Inc ea eb e z →
      z ∈ orb (pc ea eb F c β) (pc ea eb F c α) u := by
    intro e he hc w hw hwO z hz
    rcases ends hw hz with h | h
    · rw [h]; exact hwO
    · rw [h]
      rcases hc with hc | hc
      · rw [← pc_eq hcp he hc hw]
        exact (orb_closed (p := pc ea eb F c β) (q := pc ea eb F c α) hp hq hpu w hwO).2
      · rw [← pc_eq hcp he hc hw]
        exact (orb_closed (p := pc ea eb F c β) (q := pc ea eb F c α) hp hq hpu w hwO).1
  have sw_mem : ∀ x : ℕ, (if x = α then β else α) = α ∨ (if x = α then β else α) = β := by
    intro x; split_ifs <;> simp
  refine ⟨fun e => if (c e = α ∨ c e = β) ∧ ea e ∈ orb (pc ea eb F c β) (pc ea eb F c α) u then
    (if c e = α then β else α) else c e, ?_, ?_, ?_, ?_⟩
  · intro a ha b hb hadj
    have hcab := hcp a ha b hb hadj
    obtain ⟨-, w, haw, hbw⟩ := hadj
    dsimp only
    by_cases hA : (c a = α ∨ c a = β) ∧ ea a ∈ orb (pc ea eb F c β) (pc ea eb F c α) u <;>
      by_cases hB : (c b = α ∨ c b = β) ∧ ea b ∈ orb (pc ea eb F c β) (pc ea eb F c α) u
    · rw [if_pos hA, if_pos hB]
      intro h
      rcases hA.1 with h1 | h1 <;> rcases hB.1 with h2 | h2
      · exact hcab (h1.trans h2.symm)
      · rw [if_pos h1, if_neg (by rw [h2]; exact Ne.symm hab)] at h; exact hab h.symm
      · rw [if_neg (by rw [h1]; exact Ne.symm hab), if_pos h2] at h; exact hab h
      · exact hcab (h1.trans h2.symm)
    · rw [if_pos hA, if_neg hB]
      intro h
      apply hB
      have hwO := K1 a ha hA.1 (ea a) (Or.inl rfl) hA.2 w haw
      have hcb : c b = α ∨ c b = β := by
        rcases sw_mem (c a) with h' | h'
        · left; rw [← h, h']
        · right; rw [← h, h']
      exact ⟨hcb, K1 b hb hcb w hbw hwO (ea b) (Or.inl rfl)⟩
    · rw [if_neg hA, if_pos hB]
      intro h
      apply hA
      have hwO := K1 b hb hB.1 (ea b) (Or.inl rfl) hB.2 w hbw
      have hca : c a = α ∨ c a = β := by
        rcases sw_mem (c b) with h' | h'
        · left; rw [h, h']
        · right; rw [h, h']
      exact ⟨hca, K1 a ha hca w haw hwO (ea a) (Or.inl rfl)⟩
    · rw [if_neg hA, if_neg hB]; exact hcab
  · intro e _he
    dsimp only
    split_ifs <;> simp
  · intro e he heu h
    dsimp only at h
    have huO : u ∈ orb (pc ea eb F c β) (pc ea eb F c α) u := orb_self u
    by_cases hA : (c e = α ∨ c e = β) ∧ ea e ∈ orb (pc ea eb F c β) (pc ea eb F c α) u
    · rw [if_pos hA] at h
      by_cases h1 : c e = α
      · rw [if_pos h1] at h; exact hab h.symm
      · exact hu e he heu (hA.1.resolve_left h1)
    · rw [if_neg hA] at h
      exact hA ⟨Or.inl h, K1 e he (Or.inl h) u heu huO (ea e) (Or.inl rfl)⟩
  · intro e he w hew hwO
    dsimp only
    rw [if_neg]
    rintro ⟨hc, hO⟩
    exact hwO (K1 e he hc (ea e) (Or.inl rfl) hO w hew)

end Kempe

/-! ## The case `s = 2` -/

section Context3

variable {ea eb : Fin n → Fin m} {s t : ℕ} {E : Finset (Fin n)}

/-- **Closing a triangle**: `a1, a2` join `u` to `v, w`, the edge `eh` joins `v, w`; `ψ` colours the
rest with `β` missing at `v, w`, `α` missing at `u`, and no `α`-edge joining `v, w`. -/
lemma Ctx.tri_finish (C : Ctx ea eb s t E) (hs2 : s = 2) {u v w : Fin m} (huv : u ≠ v)
    (huw : u ≠ w) (hvw : v ≠ w) {a1 a2 eh : Fin n} (ha1 : a1 ∈ E) (ha2 : a2 ∈ E) (hh : eh ∈ E)
    (ha1u : Inc ea eb a1 u) (ha1v : Inc ea eb a1 v) (ha2u : Inc ea eb a2 u)
    (ha2w : Inc ea eb a2 w) (hhv : Inc ea eb eh v) (hhw : Inc ea eb eh w)
    {F : Finset (Fin n)} (hF : ∀ e, e ∈ F ↔ e ∈ E ∧ e ≠ a1 ∧ e ≠ a2 ∧ e ≠ eh)
    {ψ : Fin n → ℕ} (hψb : ∀ e ∈ F, ψ e < t - 1) (hψp : Prp ea eb F ψ) {α β : ℕ}
    (hα : α < t - 1) (hβ : β < t - 1) (hαβ : α ≠ β)
    (hβv : ∀ e ∈ F, Inc ea eb e v → ψ e ≠ β) (hβw : ∀ e ∈ F, Inc ea eb e w → ψ e ≠ β)
    (hαu : ∀ e ∈ F, Inc ea eb e u → ψ e ≠ α)
    (hαvw : ∀ e ∈ F, Inc ea eb e v → Inc ea eb e w → ψ e ≠ α) : False := by
  have hhu : ¬ Inc ea eb eh u := fun hu => inc_three hu hhv hhw huv huw hvw
  have h12 : a1 ≠ a2 := by
    intro e; rw [← e] at ha2w; exact inc_three ha1u ha1v ha2w huv huw hvw
  have hh1 : eh ≠ a1 := by intro e; rw [e] at hhu; exact hhu ha1u
  have hh2 : eh ≠ a2 := by intro e; rw [e] at hhu; exact hhu ha2u
  have m1 : a1 ∈ ({a1, a2} : Finset (Fin n)) := Finset.mem_insert_self a1 {a2}
  have m2 : a2 ∈ ({a1, a2} : Finset (Fin n)) :=
    Finset.mem_insert_of_mem (Finset.mem_singleton_self a2)
  have hE''E : ({a1, a2} : Finset (Fin n)) ⊆ E := by
    intro e he
    rcases Finset.mem_insert.mp he with h | h
    · rw [h]; exact ha1
    · rw [Finset.mem_singleton.mp h]; exact ha2
  have hE''c : ({a1, a2} : Finset (Fin n)).card = s := by rw [hs2, Finset.card_pair h12]
  have hE''u : ∀ e ∈ ({a1, a2} : Finset (Fin n)), Inc ea eb e u := by
    intro e he
    rcases Finset.mem_insert.mp he with h | h
    · rw [h]; exact ha1u
    · rw [Finset.mem_singleton.mp h]; exact ha2u
  have hmem : ∀ e, e ∈ E \ ({a1, a2} : Finset (Fin n)) ↔ e = eh ∨ e ∈ F := by
    intro e
    rw [Finset.mem_sdiff, hF e]
    constructor
    · rintro ⟨he, hn⟩
      by_cases heh : e = eh
      · exact Or.inl heh
      · refine Or.inr ⟨he, fun h1 => hn ?_, fun h2 => hn ?_, heh⟩
        · rw [h1]; exact m1
        · rw [h2]; exact m2
    · rintro (heh | ⟨he, h1, h2, -⟩)
      · rw [heh]
        refine ⟨hh, fun hm => ?_⟩
        rcases Finset.mem_insert.mp hm with h' | h'
        · exact hh1 h'
        · exact hh2 (Finset.mem_singleton.mp h')
      · refine ⟨he, fun hm => ?_⟩
        rcases Finset.mem_insert.mp hm with h' | h'
        · exact h1 h'
        · exact h2 (Finset.mem_singleton.mp h')
  have hψ1h : Function.update ψ eh β eh = β := Function.update_self eh β ψ
  have hψ1F : ∀ e ∈ F, Function.update ψ eh β e = ψ e := fun e he =>
    Function.update_of_ne ((hF e).mp he).2.2.2 β ψ
  have hb1 : ∀ e ∈ E \ ({a1, a2} : Finset (Fin n)), Function.update ψ eh β e < t - 1 := by
    intro e he
    rcases (hmem e).mp he with h | he'
    · rw [h, hψ1h]; exact hβ
    · rw [hψ1F e he']; exact hψb e he'
  have hp1 : Prp ea eb (E \ ({a1, a2} : Finset (Fin n))) (Function.update ψ eh β) := by
    intro a ha b hb hab
    rcases (hmem a).mp ha with ha' | ha' <;> rcases (hmem b).mp hb with hb' | hb'
    · exact absurd (ha'.trans hb'.symm) hab.ne
    · rw [ha', hψ1h, hψ1F b hb']
      rw [ha'] at hab
      obtain ⟨-, z, hz1, hz2⟩ := hab
      rcases inc_two hhv hhw hvw hz1 with hz | hz
      · rw [hz] at hz2; exact (hβv b hb' hz2).symm
      · rw [hz] at hz2; exact (hβw b hb' hz2).symm
    · rw [hb', hψ1h, hψ1F a ha']
      rw [hb'] at hab
      obtain ⟨-, z, hz1, hz2⟩ := hab
      rcases inc_two hhv hhw hvw hz2 with hz | hz
      · rw [hz] at hz1; exact hβv a ha' hz1
      · rw [hz] at hz1; exact hβw a ha' hz1
    · rw [hψ1F a ha', hψ1F b hb']; exact hψp a ha' b hb' hab
  have hαu1 : ∀ e ∈ E \ ({a1, a2} : Finset (Fin n)), Inc ea eb e u →
      Function.update ψ eh β e ≠ α := by
    intro e he heu
    rcases (hmem e).mp he with h | he'
    · rw [h] at heu; exact absurd heu hhu
    · rw [hψ1F e he']; exact hαu e he' heu
  obtain ⟨f, hf, hfα, hfv, hfw⟩ := C.star_b hE''E hE''c hE''u hb1 hp1 hα hαu1 m1 m2 ha1v ha2w
    huv.symm huw.symm hvw
  rcases (hmem f).mp hf with h | hf'
  · rw [h, hψ1h] at hfα; exact hαβ hfα.symm
  · rw [hψ1F f hf'] at hfα; exact hαvw f hf' hfv hfw hfα

/-- Kempe swap at `u` followed by `tri_finish`. -/
lemma Ctx.fin2 (C : Ctx ea eb s t E) (hs2 : s = 2) {u v w : Fin m} (huv : u ≠ v) (huw : u ≠ w)
    (hvw : v ≠ w) {a1 a2 eh : Fin n} (ha1 : a1 ∈ E) (ha2 : a2 ∈ E) (hh : eh ∈ E)
    (ha1u : Inc ea eb a1 u) (ha1v : Inc ea eb a1 v) (ha2u : Inc ea eb a2 u)
    (ha2w : Inc ea eb a2 w) (hhv : Inc ea eb eh v) (hhw : Inc ea eb eh w)
    {F : Finset (Fin n)} (hF : ∀ e, e ∈ F ↔ e ∈ E ∧ e ≠ a1 ∧ e ≠ a2 ∧ e ≠ eh)
    {φ : Fin n → ℕ} (hφb : ∀ e ∈ F, φ e < t - 1) (hφp : Prp ea eb F φ) {α β : ℕ}
    (hα : α < t - 1) (hβ : β < t - 1) (hαβ : α ≠ β)
    (hβu : ∀ e ∈ F, Inc ea eb e u → φ e ≠ β) (hβv : ∀ e ∈ F, Inc ea eb e v → φ e ≠ β)
    (hβw : ∀ e ∈ F, Inc ea eb e w → φ e ≠ β)
    (hαvw : ∀ e ∈ F, Inc ea eb e v → Inc ea eb e w → φ e ≠ α)
    (hvO : v ∉ orb (pc ea eb F φ β) (pc ea eb F φ α) u)
    (hwO : w ∉ orb (pc ea eb F φ β) (pc ea eb F φ α) u) : False := by
  obtain ⟨ψ, hψp, hψv, hψu, hψo⟩ := kempe C.hne hφp hαβ hβu
  have hψb : ∀ e ∈ F, ψ e < t - 1 := by
    intro e he
    rcases hψv e he with h | h | h
    · rw [h]; exact hφb e he
    · rw [h]; exact hα
    · rw [h]; exact hβ
  have hψβv : ∀ e ∈ F, Inc ea eb e v → ψ e ≠ β := fun e he hev => by
    rw [hψo e he v hev hvO]; exact hβv e he hev
  have hψβw : ∀ e ∈ F, Inc ea eb e w → ψ e ≠ β := fun e he hew => by
    rw [hψo e he w hew hwO]; exact hβw e he hew
  have hψαvw : ∀ e ∈ F, Inc ea eb e v → Inc ea eb e w → ψ e ≠ α := fun e he hev hew => by
    rw [hψo e he v hev hvO]; exact hαvw e he hev hew
  exact C.tri_finish hs2 huv huw hvw ha1 ha2 hh ha1u ha1v ha2u ha2w hhv hhw hF hψb hψp hα hβ hαβ
    hψβv hψβw hψu hψαvw

/-- **Case `s = 2`** of Kostochka–Stiebitz (Kempe chains). -/
lemma Ctx.case2 (C : Ctx ea eb s t E) (hs2 : s = 2) : False := by
  have hst := C.hst
  obtain ⟨x, hdeg⟩ := C.exists_deg
  obtain ⟨ey, heyE, ez, hezE, y, z, heyx, heyy, hezx, hezz, hyx, hzx, hyz⟩ := C.two_nbrs hdeg
  have hne_yz : ey ≠ ez := by
    intro h; rw [← h] at hezz; exact inc_three heyx heyy hezz hyx.symm hzx.symm hyz
  have my : ey ∈ ({ey, ez} : Finset (Fin n)) := Finset.mem_insert_self ey {ez}
  have mz : ez ∈ ({ey, ez} : Finset (Fin n)) :=
    Finset.mem_insert_of_mem (Finset.mem_singleton_self ez)
  have hE'E : ({ey, ez} : Finset (Fin n)) ⊆ E := by
    intro e he
    rcases Finset.mem_insert.mp he with h | h
    · rw [h]; exact heyE
    · rw [Finset.mem_singleton.mp h]; exact hezE
  have hE'c : ({ey, ez} : Finset (Fin n)).card = s := by rw [hs2, Finset.card_pair hne_yz]
  have hE'x : ∀ e ∈ ({ey, ez} : Finset (Fin n)), Inc ea eb e x := by
    intro e he
    rcases Finset.mem_insert.mp he with h | h
    · rw [h]; exact heyx
    · rw [Finset.mem_singleton.mp h]; exact hezx
  obtain ⟨φ, hφb, hφp⟩ := C.hS {ey, ez} (clq_star hE'x) hE'c
  have hKcl : IsClq (LG ea eb)
      (E.filter (fun e => ∀ w, Inc ea eb e w → w = x ∨ w = y ∨ w = z)) :=
    clq_tri C.hne (fun e he => (Finset.mem_filter.mp he).2)
  have hE'K : ({ey, ez} : Finset (Fin n)) ⊆
      E.filter (fun e => ∀ w, Inc ea eb e w → w = x ∨ w = y ∨ w = z) := by
    intro e he
    rcases Finset.mem_insert.mp he with h | h
    · rw [h]
      refine Finset.mem_filter.mpr ⟨heyE, fun w hw => ?_⟩
      rcases inc_two heyx heyy hyx.symm hw with h' | h'
      · exact Or.inl h'
      · exact Or.inr (Or.inl h')
    · rw [Finset.mem_singleton.mp h]
      refine Finset.mem_filter.mpr ⟨hezE, fun w hw => ?_⟩
      rcases inc_two hezx hezz hzx.symm hw with h' | h'
      · exact Or.inl h'
      · exact Or.inr (Or.inr h')
  have hKc := C.clq_le hKcl
  have hlt : (((E.filter (fun e => ∀ w, Inc ea eb e w → w = x ∨ w = y ∨ w = z)) \
      {ey, ez}).image φ).card < (Finset.range (t - 1)).card := by
    rw [Finset.card_range]
    have := Finset.card_image_le (s := (E.filter (fun e => ∀ w, Inc ea eb e w →
      w = x ∨ w = y ∨ w = z)) \ {ey, ez}) (f := φ)
    have := Finset.card_sdiff_of_subset hE'K
    omega
  obtain ⟨α, hαr, hαK⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hα : α < t - 1 := Finset.mem_range.mp hαr
  have hαK' : ∀ e ∈ (E.filter (fun e => ∀ w, Inc ea eb e w → w = x ∨ w = y ∨ w = z)) \
      {ey, ez}, φ e ≠ α := fun e he h => hαK (Finset.mem_image.mpr ⟨e, he, h⟩)
  obtain ⟨β, hβ, hβx⟩ := C.miss hE'E hE'c hE'x hφb
  obtain ⟨es, hesE', hesβ, hesy, hesz⟩ :=
    C.star_b hE'E hE'c hE'x hφb hφp hβ hβx my mz heyy hezz hyx hzx hyz
  have hesE : es ∈ E := (Finset.mem_sdiff.mp hesE').1
  have hesN : es ∉ ({ey, ez} : Finset (Fin n)) := (Finset.mem_sdiff.mp hesE').2
  have hesK : es ∈ E.filter (fun e => ∀ w, Inc ea eb e w → w = x ∨ w = y ∨ w = z) :=
    Finset.mem_filter.mpr ⟨hesE, fun w hw => Or.inr (inc_two hesy hesz hyz hw)⟩
  have hαβ : α ≠ β := fun h =>
    hαK' es (Finset.mem_sdiff.mpr ⟨hesK, hesN⟩) (hesβ.trans h.symm)
  have hFsub : (E \ {ey, ez}).erase es ⊆ E \ {ey, ez} := Finset.erase_subset _ _
  have hFb : ∀ e ∈ (E \ {ey, ez}).erase es, φ e < t - 1 := fun e he => hφb e (hFsub he)
  have hFp : Prp ea eb ((E \ {ey, ez}).erase es) φ := fun a ha b hb =>
    hφp a (hFsub ha) b (hFsub hb)
  have hβx' : ∀ e ∈ (E \ {ey, ez}).erase es, Inc ea eb e x → φ e ≠ β := fun e he =>
    hβx e (hFsub he)
  have hβy' : ∀ e ∈ (E \ {ey, ez}).erase es, Inc ea eb e y → φ e ≠ β := by
    intro e he hey h
    exact hφp e (hFsub he) es hesE' (lg_adj (Finset.mem_erase.mp he).1 hey hesy)
      (h.trans hesβ.symm)
  have hβz' : ∀ e ∈ (E \ {ey, ez}).erase es, Inc ea eb e z → φ e ≠ β := by
    intro e he hez h
    exact hφp e (hFsub he) es hesE' (lg_adj (Finset.mem_erase.mp he).1 hez hesz)
      (h.trans hesβ.symm)
  have hαF : ∀ e ∈ (E \ {ey, ez}).erase es, ∀ a b, (a = x ∨ a = y ∨ a = z) →
      (b = x ∨ b = y ∨ b = z) → a ≠ b → Inc ea eb e a → Inc ea eb e b → φ e ≠ α := by
    intro e he a b ha hb hab hea heb
    apply hαK' e
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (hFsub he)).1,
      fun w hw => ?_⟩, (Finset.mem_sdiff.mp (hFsub he)).2⟩
    rcases inc_two hea heb hab hw with h | h
    · rw [h]; exact ha
    · rw [h]; exact hb
  have hmemF : ∀ e, e ∈ (E \ {ey, ez}).erase es ↔ e ∈ E ∧ e ≠ ey ∧ e ≠ ez ∧ e ≠ es := by
    intro e
    simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    tauto
  have hp := pc_inv (F := (E \ {ey, ez}).erase es) (c := φ) (γ := β) C.hne hFp
  have hq := pc_inv (F := (E \ {ey, ez}).erase es) (c := φ) (γ := α) C.hne hFp
  rcases orb_three hp hq (pc_fix hβx') (pc_fix hβy') (pc_fix hβz') hyx.symm hzx.symm hyz with
    ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · -- the chain of `x` avoids `y, z`
    exact C.fin2 hs2 hyx.symm hzx.symm hyz heyE hezE hesE heyx heyy hezx hezz hesy hesz
      (fun e => (hmemF e).trans (by tauto)) hFb hFp hα hβ hαβ hβx' hβy' hβz'
      (fun e he hey hez => hαF e he y z (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl)) hyz hey hez)
      h1 h2
  · -- the chain of `y` avoids `x, z`
    exact C.fin2 hs2 hyx hyz hzx.symm heyE hesE hezE heyy heyx hesy hesz hezx hezz
      (fun e => (hmemF e).trans (by tauto)) hFb hFp hα hβ hαβ hβy' hβx' hβz'
      (fun e he hex hez => hαF e he x z (Or.inl rfl) (Or.inr (Or.inr rfl)) hzx.symm hex hez)
      h1 h2
  · -- the chain of `z` avoids `x, y`
    exact C.fin2 hs2 hzx hyz.symm hyx.symm hezE hesE heyE hezz hezx hesz hesy heyx heyy
      (fun e => (hmemF e).trans (by tauto)) hFb hFp hα hβ hαβ hβz' hβx' hβy'
      (fun e he hex hey => hαF e he x y (Or.inl rfl) (Or.inr (Or.inl rfl)) hyx.symm hex hey)
      h1 h2

end Context3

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

/-! ## Main theorems -/

lemma main_le {s t : ℕ} (hs : 2 ≤ s) (hst : s ≤ t) (ea eb : Fin n → Fin m)
    (hne : ∀ e, ea e ≠ eb e) (hnot : ¬ (LG ea eb).Colorable (s + t - 2))
    (hcf : (LG ea eb).CliqueFree (s + t - 1)) :
    ∃ A B : Set (Fin n), Disjoint A B ∧ ¬ ((LG ea eb).induce A).Colorable (s - 1) ∧
      ¬ ((LG ea eb).induce B).Colorable (t - 1) := by
  by_contra hno
  have hS := hS_of_no_split (by omega) (LG ea eb) (t - 1) hno
  have hnot' : ¬ ColN (LG ea eb) Finset.univ (s + t - 2) :=
    fun h => hnot (colorable_of_colN_univ _ h)
  obtain ⟨E, -, hE, hmin⟩ := exists_critical hnot'
  have C : Ctx ea eb s t E :=
    { hne := hne, hs := hs, hst := hst, hnot := hE, hmin := hmin,
      hcf := fun K hK hKc => by
        obtain ⟨K', hK'K, hK'c⟩ := Finset.exists_subset_card_eq hKc
        exact hcf K' ⟨fun a ha b hb hab => hK a (hK'K ha) b (hK'K hb) hab, hK'c⟩
      hS := fun Q hQ hQc => (hS Q hQ hQc).sub (fun x hx =>
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, (Finset.mem_sdiff.mp hx).2⟩) }
  rcases (by omega : s = 2 ∨ 3 ≤ s) with h | h
  · exact C.case2 h
  · exact C.case1 h

/-- **Erdős–Lovász Tihany for line graphs of multigraphs, ALL `(s, t)`** (Kostochka–Stiebitz 2008;
ALL `n`): the edges `Fin n` of a loopless multigraph on `Fin m` (edge `e` joins `ea e ≠ eb e`) whose
line graph has `χ > s + t - 2` and no `K_{s+t-1}` split into disjoint `A, B` with `χ(A) ≥ s`,
`χ(B) ≥ t`. -/
theorem tihany_line_graph {s t : ℕ} (hs : 2 ≤ s) (ht : 2 ≤ t) (ea eb : Fin n → Fin m)
    (hne : ∀ e, ea e ≠ eb e) (hnot : ¬ (LG ea eb).Colorable (s + t - 2))
    (hcf : (LG ea eb).CliqueFree (s + t - 1)) :
    ∃ A B : Set (Fin n), Disjoint A B ∧ ¬ ((LG ea eb).induce A).Colorable (s - 1) ∧
      ¬ ((LG ea eb).induce B).Colorable (t - 1) := by
  rcases le_total s t with hst | hts
  · exact main_le hs hst ea eb hne hnot hcf
  · obtain ⟨A, B, hAB, hA, hB⟩ := main_le ht hts ea eb hne (by rwa [Nat.add_comm t s])
      (by rwa [Nat.add_comm t s])
    exact ⟨B, A, hAB.symm, hB, hA⟩

/-- **Double-Critical Graph Conjecture for line graphs of multigraphs, ALL `k`**: no `K_k`-free
`k`-chromatic double-critical line graph of a multigraph exists. -/
theorem dc_line_graph {k : ℕ} (hk : 3 ≤ k) (ea eb : Fin n → Fin m) (hne : ∀ e, ea e ≠ eb e)
    (hnot : ¬ (LG ea eb).Colorable (k - 1)) (hcf : (LG ea eb).CliqueFree k)
    (hdc : ∀ x y : Fin n, (LG ea eb).Adj x y →
      ((LG ea eb).induce ({x, y} : Set (Fin n))ᶜ).Colorable (k - 2)) : False := by
  obtain ⟨A, B, hAB, hA, hB⟩ := tihany_line_graph (s := 2) (t := k - 1) le_rfl (by omega) ea eb hne
    (by rwa [show 2 + (k - 1) - 2 = k - 1 by omega]) (by rwa [show 2 + (k - 1) - 1 = k by omega])
  have hedge : ∃ x ∈ A, ∃ y ∈ A, (LG ea eb).Adj x y := by
    by_contra hno
    push Not at hno
    exact hA ⟨Coloring.mk (fun _ => 0) (fun {a b} hab _ => hno a.1 a.2 b.1 b.2 hab)⟩
  obtain ⟨x, hx, y, hy, hxy⟩ := hedge
  apply hB
  obtain ⟨Cl⟩ := hdc x y hxy
  have hBT : ∀ z ∈ B, z ∈ ({x, y} : Set (Fin n))ᶜ := by
    intro z hz
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨fun e => Set.disjoint_left.mp hAB (e ▸ hx) hz,
      fun e => Set.disjoint_left.mp hAB (e ▸ hy) hz⟩
  rw [show k - 1 - 1 = k - 2 by omega]
  exact ⟨Coloring.mk (fun v => Cl ⟨v.1, hBT v.1 v.2⟩) (fun {a b} hab => Cl.valid
    (show ((LG ea eb).induce ({x, y} : Set (Fin n))ᶜ).Adj ⟨a.1, hBT a.1 a.2⟩ ⟨b.1, hBT b.1 b.2⟩
      from hab))⟩

end Erdos628TihanyLineGraph
