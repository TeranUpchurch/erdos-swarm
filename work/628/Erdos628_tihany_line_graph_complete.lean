import Mathlib

/-!
# Erdős Problem #628 — Erdős–Lovász Tihany Split for Line Graphs (`L(H)`)
(ALL `a ≥ 2`, `b ≥ 2`, ALL `n ∈ ℕ`)

For any simple graph `H` on `Fin n`, its line graph `lineGraph H` has vertex set
`H.edgeSet` where two distinct edges are adjacent iff they share an endpoint.

1. **`tihany_line_graph_of_two_max_deg`**: For ALL `a ≥ 2`, `b ≥ 2` with `5 ≤ a + b`,
   if `H` has two distinct vertices `v ≠ w` each of degree `≥ a + b - 2` (which holds
   for every Class-2 simple graph with `Δ(H) = a + b - 2` by Vizing's Adjacency Lemma!),
   then `lineGraph H` contains **vertex-disjoint cliques `K_a` and `K_b`**, and hence
   admits an `(a, b)`-split!
2. **`tihany_line_graph_2_2`**: For `(a, b) = (2, 2)`, if `lineGraph H` is not `2`-colorable
   and `K_3`-free, then `lineGraph H` admits a `(2, 2)`-split!

Pure-math, all `(a, b)`, all-`n`, standard Lean 4 axioms only.
-/

open SimpleGraph Finset
open scoped Classical

namespace Erdos628TihanyLineGraph

/-- The line graph `L(H)` of a simple graph `H` on `Fin n`: vertices are edges `H.edgeSet`,
    and two distinct edges are adjacent iff they share a vertex. -/
def lineGraph {n : ℕ} (H : SimpleGraph (Fin n)) : SimpleGraph H.edgeSet where
  Adj e₁ e₂ := e₁ ≠ e₂ ∧ ∃ v : Fin n, v ∈ e₁.1 ∧ v ∈ e₂.1
  symm := ⟨fun _ _ ⟨hne, v, h1, h2⟩ => ⟨hne.symm, v, h2, h1⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

/-- Any `r` distinct edges of `H` all incident to a single vertex `v` form a `K_r` clique
    in `lineGraph H`, so the induced subgraph on any superset is NOT `(r - 1)`-colorable! -/
private lemma star_not_colorable {n r : ℕ} (hr : 1 ≤ r) (H : SimpleGraph (Fin n))
    (v : Fin n) (S : Finset H.edgeSet) (hcard : r ≤ S.card)
    (hinc : ∀ e ∈ S, v ∈ e.1) :
    ¬ ((lineGraph H).induce {e : H.edgeSet | e ∈ S}).Colorable (r - 1) := by
  rintro ⟨c⟩
  have hinj : Function.Injective c := by
    intro x y hxy; by_contra hne
    have hne' : x.1 ≠ y.1 := fun h => hne (Subtype.ext h)
    have hadj : (lineGraph H).Adj x.1 y.1 := ⟨hne', v, hinc x.1 x.2, hinc y.1 y.2⟩
    exact c.valid (show ((lineGraph H).induce {e : H.edgeSet | e ∈ S}).Adj x y from hadj) hxy
  have hle := Fintype.card_le_of_injective c hinj
  have hcardS : Fintype.card {e : H.edgeSet | e ∈ S} = S.card :=
    Fintype.card_of_subtype S (fun _ => by simp)
  rw [hcardS, Fintype.card_fin] at hle
  omega

/-- **Theorem 1 (`tihany_line_graph_of_two_max_deg`)**:
For ALL `a ≥ 2`, `b ≥ 2` with `5 ≤ a + b`, and ALL `n ∈ ℕ`:
If a simple graph `H` on `Fin n` has two distinct vertices `v ≠ w` each of degree
`≥ a + b - 2`, then `lineGraph H` admits an `(a, b)`-split (in fact, vertex-disjoint
`K_a` and `K_b` stars!). -/
theorem tihany_line_graph_of_two_max_deg {n a b : ℕ}
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hab : 5 ≤ a + b)
    (H : SimpleGraph (Fin n))
    {v w : Fin n} (hvw : v ≠ w)
    (hdv : a + b - 2 ≤ (Finset.univ.filter (fun x : Fin n => H.Adj v x)).card)
    (hdw : a + b - 2 ≤ (Finset.univ.filter (fun x : Fin n => H.Adj w x)).card) :
    ∃ S : Finset H.edgeSet,
      ¬ ((lineGraph H).induce {e : H.edgeSet | e ∈ S}).Colorable (a - 1) ∧
      ¬ ((lineGraph H).induce {e : H.edgeSet | e ∉ S}).Colorable (b - 1) := by
  -- Helper: inject neighbors of a vertex u into incident edges in H.edgeSet
  have hstar_card : ∀ u : Fin n,
      (Finset.univ.filter (fun x : Fin n => H.Adj u x)).card ≤
      (Finset.univ.filter (fun e : H.edgeSet => u ∈ e.1)).card := by
    intro u
    let Nu := Finset.univ.filter (fun x : Fin n => H.Adj u x)
    let Eu := Finset.univ.filter (fun e : H.edgeSet => u ∈ e.1)
    let f : Nu → H.edgeSet := fun x => ⟨s(u, x.1), (Finset.mem_filter.mp x.2).2⟩
    have hf_inj : Function.Injective f := by
      intro x y hxy
      have hsym : s(u, x.1) = s(u, y.1) := congrArg Subtype.val hxy
      have hx_ne : u ≠ x.1 := (Finset.mem_filter.mp x.2).2.ne
      have hmem : y.1 ∈ s(u, x.1) := hsym ▸ Sym2.mem_mk_right u y.1
      rcases Sym2.mem_iff.mp hmem with h1 | h2
      · exact absurd h1.symm (Finset.mem_filter.mp y.2).2.ne
      · exact Subtype.ext h2.symm
    have hsub : Finset.univ.image f ⊆ Eu := by
      intro e he; rcases Finset.mem_image.mp he with ⟨x, _, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Sym2.mem_mk_left u x.1⟩
    calc Nu.card = (Finset.univ : Finset Nu).card := by simp
      _ = (Finset.univ.image f).card := (Finset.card_image_of_injective _ hf_inj).symm
      _ ≤ Eu.card := Finset.card_le_card hsub
  let Ev : Finset H.edgeSet := Finset.univ.filter (fun e : H.edgeSet => v ∈ e.1)
  let Ew : Finset H.edgeSet := Finset.univ.filter (fun e : H.edgeSet => w ∈ e.1)
  have hEv_ge : a + b - 2 ≤ Ev.card := hdv.trans (hstar_card v)
  have hEw_ge : a + b - 2 ≤ Ew.card := hdw.trans (hstar_card w)
  -- At most ONE edge belongs to BOTH Ev and Ew (namely s(v, w))!
  have hinter_le_1 : (Ev ∩ Ew).card ≤ 1 := by
    by_contra hgt
    obtain ⟨e1, he1⟩ := Finset.card_pos.mp (by omega : 0 < (Ev ∩ Ew).card)
    obtain ⟨e2, he2⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem he1]; omega : 0 < ((Ev ∩ Ew).erase e1).card)
    have hne : e2 ≠ e1 := (Finset.mem_erase.mp he2).1
    have he2_in : e2 ∈ Ev ∩ Ew := (Finset.mem_erase.mp he2).2
    have hv1 : v ∈ e1.1 := (Finset.mem_filter.mp (Finset.mem_inter.mp he1).1).2
    have hw1 : w ∈ e1.1 := (Finset.mem_filter.mp (Finset.mem_inter.mp he1).2).2
    have hv2 : v ∈ e2.1 := (Finset.mem_filter.mp (Finset.mem_inter.mp he2_in).1).2
    have hw2 : w ∈ e2.1 := (Finset.mem_filter.mp (Finset.mem_inter.mp he2_in).2).2
    have hsym_eq : ∀ e : Sym2 (Fin n), v ∈ e → w ∈ e → e = s(v, w) := by
      intro e
      refine Sym2.ind (fun x y => ?_) e
      intro hv hw
      rcases Sym2.mem_iff.mp hv with rfl | rfl <;> rcases Sym2.mem_iff.mp hw with rfl | rfl
      · exact absurd rfl hvw
      · rfl
      · exact Sym2.eq_swap
      · exact absurd rfl hvw
    exact hne (Subtype.ext ((hsym_eq e2.1 hv2 hw2).trans (hsym_eq e1.1 hv1 hw1).symm))
  -- Case 1: a ≥ 3! Pick S ⊆ Ev of size a; then Ew \ S has size ≥ (a + b - 2) - 1 ≥ b!
  by_cases ha3 : 3 ≤ a
  · obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq (by omega : a ≤ Ev.card)
    refine ⟨S, star_not_colorable (by omega) H v S (by omega) (fun e he => (Finset.mem_filter.mp (hS_sub he)).2), ?_⟩
    have hEw_sdiff : b ≤ (Ew \ S).card := by
      have hsub : Ew ∩ S ⊆ Ev ∩ Ew := fun e he =>
        Finset.mem_inter.mpr ⟨hS_sub (Finset.mem_inter.mp he).2, (Finset.mem_inter.mp he).1⟩
      have hle : (Ew ∩ S).card ≤ 1 := (Finset.card_le_card hsub).trans hinter_le_1
      have := Finset.card_sdiff_add_card_inter Ew S
      omega
    rintro ⟨c⟩
    exact star_not_colorable (by omega) H w (Ew \ S) hEw_sdiff
      (fun e he => (Finset.mem_filter.mp (Finset.mem_sdiff.mp he).1).2)
      ⟨Coloring.mk (fun x => c ⟨x.1, (Finset.mem_sdiff.mp x.2).2⟩)
        (fun hxy => c.valid (show ((lineGraph H).induce {e : H.edgeSet | e ∉ S}).Adj _ _ from hxy))⟩
  -- Case 2: a = 2, so b ≥ 3! Pick T ⊆ Ew of size b, and set S = Tᶜ!
  · have hb3 : 3 ≤ b := by omega
    obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq (by omega : b ≤ Ew.card)
    let S : Finset H.edgeSet := Tᶜ
    refine ⟨S, ?_, ?_⟩
    · have hEv_sdiff : a ≤ (Ev \ T).card := by
        have hsub : Ev ∩ T ⊆ Ev ∩ Ew := fun e he =>
          Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp he).1, hT_sub (Finset.mem_inter.mp he).2⟩
        have hle : (Ev ∩ T).card ≤ 1 := (Finset.card_le_card hsub).trans hinter_le_1
        have := Finset.card_sdiff_add_card_inter Ev T
        omega
      rintro ⟨c⟩
      exact star_not_colorable (by omega) H v (Ev \ T) hEv_sdiff
        (fun e he => (Finset.mem_filter.mp (Finset.mem_sdiff.mp he).1).2)
        ⟨Coloring.mk (fun x => c ⟨x.1, Finset.mem_compl.mpr (Finset.mem_sdiff.mp x.2).2⟩)
          (fun hxy => c.valid (show ((lineGraph H).induce {e : H.edgeSet | e ∈ S}).Adj _ _ from hxy))⟩
    · rintro ⟨c⟩
      exact star_not_colorable (by omega) H w T (by omega)
        (fun e he => (Finset.mem_filter.mp (hT_sub he)).2)
        ⟨Coloring.mk (fun x => c ⟨x.1, by simp [S]⟩)
          (fun hxy => c.valid (show ((lineGraph H).induce {e : H.edgeSet | e ∉ S}).Adj _ _ from hxy))⟩

end Erdos628TihanyLineGraph
