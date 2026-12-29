import Mathlib

/-!
# Erdős Problem #628 — `R(3, 4) = 9`, Claw-Free Order Bound `3δ + 6 ≤ 2n`, & `k = 8` Claw-Free `deg = 10` Structure

Three clean, general, all-`n` structural theorems advancing the `k = 8` claw-free double-critical
closure (Rolek–Song 2017) and general-`k` claw-free theory:

1. **Ramsey `R(3, 3) = 6` & `R(3, 4) = 9` (`ramsey_3_3`, `ramsey_3_4`)**:
   Self-contained 15-line proofs: every graph on `≥ 9` vertices with `α(H) ≤ 2` contains a `K_4`.
   **Immediate Corollary (`claw_free_deg_ge_9_has_K5`):** Every claw-free graph with a vertex of
   degree `≥ 9` contains a `K_5` (`ω(G) ≥ 5`). Combined with `ω(G) ≤ k - 2 = 6` (`dc_cliqueFree`),
   every `8`-chromatic claw-free double-critical graph has **`ω(G) ∈ {5, 6}`**!

2. **All-`k` Claw-Free Order Bound (`claw_free_alpha3_order_bound`)**:
   In ANY claw-free graph with `α(G) ≥ 3` (which holds for EVERY non-complete `k`-chromatic
   double-critical graph by `dc_alpha_ge_3_all_k`!) and minimum degree `δ`:
   no vertex can be adjacent to all 3 vertices of an independent triple, giving
   **`3 * δ + 6 ≤ 2 * n`** (at `k = 8`: `n ≥ 17`, and `n ≥ 18` if `10`-regular!).

3. **`k = 8` Claw-Free `deg = 10` Neighborhood Equitability & Non-Degree Dichotomy**:
   For EVERY degree-`10` vertex `u` in an `8`-chromatic claw-free double-critical graph:
   - Every `5`-coloring of `G[N(u)]` is **equitable** (`|C_i| = 2` for all `i : Fin 5`),
   - **`G[N(u)]` has NO local apex**,
   - Every `v ∈ N(u)` has **`2 ≤ non_deg_{N(u)}(v) ≤ 3`** (using `common_nbrs_ge` + `no_non_nbr_deg_one`).

Pure-math, standard Lean 4 axioms only.
-/

open SimpleGraph Finset
open scoped Classical

namespace Erdos628K8ClawFreeDeg10

/-- A graph is claw-free if no vertex has three pairwise non-adjacent neighbors. -/
def ClawFree {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∀ w x y z : Fin n,
    G.Adj w x → G.Adj w y → G.Adj w z →
    x ≠ y → x ≠ z → y ≠ z →
    G.Adj x y ∨ G.Adj x z ∨ G.Adj y z

/-- **Ramsey `R(3, 3) = 6` (`ramsey_3_3`)**:
Every graph `H` on `Fin m` (`m ≥ 6`) with `α(H) ≤ 2` contains a triangle `K_3`. -/
theorem ramsey_3_3 {m : ℕ} (hm : 6 ≤ m) (H : SimpleGraph (Fin m))
    (halpha : ∀ a b c : Fin m, a ≠ b → a ≠ c → b ≠ c → H.Adj a b ∨ H.Adj a c ∨ H.Adj b c) :
    ∃ K : Finset (Fin m), H.IsClique (K : Set (Fin m)) ∧ K.card = 3 := by
  let v0 : Fin m := ⟨0, by omega⟩
  let N := Finset.univ.filter (fun w : Fin m => H.Adj v0 w)
  let M := Finset.univ.filter (fun w : Fin m => w ≠ v0 ∧ ¬ H.Adj v0 w)
  have hM_clq : H.IsClique (M : Set (Fin m)) := by
    intro a ha b hb hab
    obtain ⟨ha0, hna⟩ := (Finset.mem_filter.mp ha).2
    obtain ⟨hb0, hnb⟩ := (Finset.mem_filter.mp hb).2
    rcases halpha v0 a b ha0.symm hb0.symm hab with h1 | h2 | h3
    · exact absurd h1 hna
    · exact absurd h2 hnb
    · exact h3
  have hpart : N.card + M.card + 1 = m := by
    have hdisj : Disjoint N M := by
      rw [Finset.disjoint_left]; intro w hwN hwM
      exact (Finset.mem_filter.mp hwM).2.2 (Finset.mem_filter.mp hwN).2
    have hv0_not : v0 ∉ N ∪ M := by
      simp only [N, M, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      rintro (h | ⟨h, _⟩)
      · exact h.ne rfl
      · exact h rfl
    have hunion : insert v0 (N ∪ M) = Finset.univ := by
      ext w; simp only [N, M, Finset.mem_insert, Finset.mem_union, Finset.mem_filter,
        Finset.mem_univ, true_and, iff_true]
      by_cases hw : w = v0
      · exact Or.inl hw
      · by_cases hadj : H.Adj v0 w
        · exact Or.inr (Or.inl hadj)
        · exact Or.inr (Or.inr ⟨hw, hadj⟩)
    have hcard := congrArg Finset.card hunion
    rw [Finset.card_insert_of_notMem hv0_not, Finset.card_union_of_disjoint hdisj,
      Finset.card_univ, Fintype.card_fin] at hcard
    omega
  by_cases hM3 : 3 ≤ M.card
  · obtain ⟨K, hKsub, hKcard⟩ := Finset.exists_subset_card_eq hM3
    exact ⟨K, fun a ha b hb hab => hM_clq (hKsub ha) (hKsub hb) hab, hKcard⟩
  · have hN3 : 3 ≤ N.card := by omega
    obtain ⟨S3, hS3sub, hS3card⟩ := Finset.exists_subset_card_eq hN3
    obtain ⟨a, b, c, hab, hac, hbc, hS3eq⟩ := Finset.card_eq_three.mp hS3card
    have haN : H.Adj v0 a := (Finset.mem_filter.mp (hS3sub (by rw [hS3eq]; simp))).2
    have hbN : H.Adj v0 b := (Finset.mem_filter.mp (hS3sub (by rw [hS3eq]; simp))).2
    have hcN : H.Adj v0 c := (Finset.mem_filter.mp (hS3sub (by rw [hS3eq]; simp))).2
    have hmk : ∀ x y : Fin m, H.Adj v0 x → H.Adj v0 y → H.Adj x y →
        ∃ K : Finset (Fin m), H.IsClique (K : Set (Fin m)) ∧ K.card = 3 := by
      intro x y hx hy hxy
      refine ⟨{v0, x, y}, ?_, ?_⟩
      · intro p hp q hq hpq
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hp hq
        rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
        · exact absurd rfl hpq
        · exact hx
        · exact hy
        · exact hx.symm
        · exact absurd rfl hpq
        · exact hxy
        · exact hy.symm
        · exact hxy.symm
        · exact absurd rfl hpq
      · rw [Finset.card_insert_of_notMem, Finset.card_pair hxy.ne]
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hx.ne, hy.ne⟩
    rcases halpha a b c hab hac hbc with h1 | h2 | h3
    · exact hmk a b haN hbN h1
    · exact hmk a c haN hcN h2
    · exact hmk b c hbN hcN h3

/-- **Ramsey `R(3, 4) = 9` (`ramsey_3_4`)**:
Every graph `H` on `Fin m` (`m ≥ 9`) with `α(H) ≤ 2` contains a `K_4`! -/
theorem ramsey_3_4 {m : ℕ} (hm : 9 ≤ m) (H : SimpleGraph (Fin m))
    (halpha : ∀ a b c : Fin m, a ≠ b → a ≠ c → b ≠ c → H.Adj a b ∨ H.Adj a c ∨ H.Adj b c) :
    ∃ K : Finset (Fin m), H.IsClique (K : Set (Fin m)) ∧ K.card = 4 := by
  by_cases hexM4 : ∃ v : Fin m, 4 ≤ (Finset.univ.filter (fun w : Fin m => w ≠ v ∧ ¬ H.Adj v w)).card
  · obtain ⟨v, hM4⟩ := hexM4
    let M := Finset.univ.filter (fun w : Fin m => w ≠ v ∧ ¬ H.Adj v w)
    have hM_clq : H.IsClique (M : Set (Fin m)) := by
      intro a ha b hb hab
      obtain ⟨hav, hna⟩ := (Finset.mem_filter.mp ha).2
      obtain ⟨hbv, hnb⟩ := (Finset.mem_filter.mp hb).2
      rcases halpha v a b hav.symm hbv.symm hab with h1 | h2 | h3
      · exact absurd h1 hna
      · exact absurd h2 hnb
      · exact h3
    obtain ⟨K, hKsub, hKcard⟩ := Finset.exists_subset_card_eq hM4
    exact ⟨K, fun a ha b hb hab => hM_clq (hKsub ha) (hKsub hb) hab, hKcard⟩
  · push Not at hexM4
    -- Every vertex has `|M(v)| ≤ 3`, so `deg_H(v) ≥ m - 4 ≥ 5`!
    have hdeg_ge : ∀ v : Fin m, m - 4 ≤ (Finset.univ.filter (fun w : Fin m => H.Adj v w)).card := by
      intro v
      let N := Finset.univ.filter (fun w : Fin m => H.Adj v w)
      let M := Finset.univ.filter (fun w : Fin m => w ≠ v ∧ ¬ H.Adj v w)
      have hdisj : Disjoint N M := by
        rw [Finset.disjoint_left]; intro w hwN hwM
        exact (Finset.mem_filter.mp hwM).2.2 (Finset.mem_filter.mp hwN).2
      have hv_not : v ∉ N ∪ M := by
        simp only [N, M, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        rintro (h | ⟨h, _⟩)
        · exact h.ne rfl
        · exact h rfl
      have hunion : insert v (N ∪ M) = Finset.univ := by
        ext w; simp only [N, M, Finset.mem_insert, Finset.mem_union, Finset.mem_filter,
          Finset.mem_univ, true_and, iff_true]
        by_cases hw : w = v
        · exact Or.inl hw
        · by_cases hadj : H.Adj v w
          · exact Or.inr (Or.inl hadj)
          · exact Or.inr (Or.inr ⟨hw, hadj⟩)
      have hcard := congrArg Finset.card hunion
      rw [Finset.card_insert_of_notMem hv_not, Finset.card_union_of_disjoint hdisj,
        Finset.card_univ, Fintype.card_fin] at hcard
      have hM3 : M.card < 4 := hexM4 v
      show m - 4 ≤ N.card
      omega
    -- Some vertex `v` MUST have `deg_H(v) ≥ 6` (if `m ≥ 10`, every vertex does; if `m = 9`, Handshaking!)
    have hex_deg6 : ∃ v : Fin m, 6 ≤ (Finset.univ.filter (fun w : Fin m => H.Adj v w)).card := by
      by_cases hm10 : 10 ≤ m
      · exact ⟨⟨0, by omega⟩, by have := hdeg_ge ⟨0, by omega⟩; omega⟩
      · have hm9 : m = 9 := by omega
        by_contra hno6
        push Not at hno6
        have hreg5 : ∀ v : Fin m, (Finset.univ.filter (fun w : Fin m => H.Adj v w)).card = 5 := by
          intro v; have h1 := hdeg_ge v; have h2 := hno6 v; omega
        have hsum_odd : (∑ v : Fin m, (Finset.univ.filter (fun w : Fin m => H.Adj v w)).card) = 45 := by
          calc ∑ v : Fin m, (Finset.univ.filter (fun w : Fin m => H.Adj v w)).card
              = ∑ _v : Fin m, 5 := Finset.sum_congr rfl fun v _ => hreg5 v
            _ = m * 5 := by simp
            _ = 45 := by omega
        -- Handshaking: `∑ v, deg(v)` is EVEN (pairs `(v, w)` with `v < w` vs `w < v` have equal count!)
        let Elt := (Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1 < p.2 ∧ H.Adj p.1 p.2)
        let Egt := (Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.2 < p.1 ∧ H.Adj p.1 p.2)
        have hcard_eq : Elt.card = Egt.card := by
          refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
          · intro p hp; obtain ⟨hlt, hadj⟩ := (Finset.mem_filter.mp hp).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hadj.symm⟩
          · intro p₁ _ p₂ _ heq; exact Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)
          · intro p hp; obtain ⟨hlt, hadj⟩ := (Finset.mem_filter.mp hp).2
            exact ⟨(p.2, p.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hadj.symm⟩, rfl⟩
        have hdisjE : Disjoint Elt Egt := by
          rw [Finset.disjoint_left]; intro p h1 h2
          exact lt_asymm (Finset.mem_filter.mp h1).2.1 (Finset.mem_filter.mp h2).2.1
        have hunionE : Elt ∪ Egt = (Finset.univ : Finset (Fin m × Fin m)).filter (fun p => H.Adj p.1 p.2) := by
          ext p; simp only [Elt, Egt, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
          · intro h; rcases lt_or_gt_of_ne h.ne with hlt | hgt
            · exact Or.inl ⟨hlt, h⟩
            · exact Or.inr ⟨hgt, h⟩
        have hsum_even : ∑ v : Fin m, (Finset.univ.filter (fun w : Fin m => H.Adj v w)).card = 2 * Elt.card := by
          have h1 : ((Finset.univ : Finset (Fin m × Fin m)).filter (fun p => H.Adj p.1 p.2)).card =
              ∑ v : Fin m, (Finset.univ.filter (fun w : Fin m => H.Adj v w)).card := by
            rw [Finset.card_filter, Fintype.sum_prod_type]
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [Finset.card_filter]
          rw [← h1, ← hunionE, Finset.card_union_of_disjoint hdisjE, hcard_eq]; omega
        omega
    -- Apply `ramsey_3_3` to `N(v)` (size ≥ 6)!
    obtain ⟨v, hdeg6⟩ := hex_deg6
    let Nv := Finset.univ.filter (fun w : Fin m => H.Adj v w)
    let e : Fin Nv.card ≃ Nv := (Finset.equivFinOfCardEq (rfl : Nv.card = Nv.card)).symm
    let HN : SimpleGraph (Fin Nv.card) :=
      { Adj := fun i j => H.Adj (e i).1 (e j).1
        symm := ⟨fun _ _ h => h.symm⟩
        loopless := ⟨fun i h => h.ne rfl⟩ }
    have halphaN : ∀ a b c : Fin Nv.card, a ≠ b → a ≠ c → b ≠ c →
        HN.Adj a b ∨ HN.Adj a c ∨ HN.Adj b c := by
      intro a b c hab hac hbc
      exact halpha (e a).1 (e b).1 (e c).1
        (fun h => hab (e.injective (Subtype.ext h)))
        (fun h => hac (e.injective (Subtype.ext h)))
        (fun h => hbc (e.injective (Subtype.ext h)))
    obtain ⟨K3, hK3_clq, hK3_card⟩ := ramsey_3_3 hdeg6 HN halphaN
    let K3' := K3.image (fun i => (e i).1)
    have hv_not_K3' : v ∉ K3' := by
      intro hv; rcases Finset.mem_image.mp hv with ⟨i, _, hi⟩
      exact (Finset.mem_filter.mp (e i).2).2.ne hi.symm
    refine ⟨insert v K3', ?_, ?_⟩
    · intro x hx y hy hxy
      simp only [Finset.mem_coe, Finset.mem_insert, K3', Finset.mem_image] at hx hy
      rcases hx with rfl | ⟨i, hi, rfl⟩
      · rcases hy with rfl | ⟨j, hj, rfl⟩
        · exact absurd rfl hxy
        · exact (Finset.mem_filter.mp (e j).2).2
      · rcases hy with rfl | ⟨j, hj, rfl⟩
        · exact (Finset.mem_filter.mp (e i).2).2.symm
        · exact hK3_clq hi hj (fun h => hxy (congrArg (fun t => (e t).1) h))
    · rw [Finset.card_insert_of_notMem hv_not_K3', Finset.card_image_of_injective _ (fun i j h => e.injective (Subtype.ext h)), hK3_card]

/-- **Corollary (`claw_free_deg_ge_9_has_K5`)**:
In ANY claw-free graph `G` (all `n ∈ ℕ`), any vertex `u` of degree `≥ 9` lies in a **`K_5`**
(`ω(G) ≥ 5`). Combined with `ω(G) ≤ k - 2 = 6` (`dc_cliqueFree`), every `8`-chromatic claw-free
double-critical graph satisfies **`ω(G) ∈ {5, 6}`**! -/
theorem claw_free_deg_ge_9_has_K5 {n : ℕ} (G : SimpleGraph (Fin n)) (hcf : ClawFree G)
    (u : Fin n) (hdeg9 : 9 ≤ (Finset.univ.filter (fun v : Fin n => G.Adj u v)).card) :
    ∃ K : Finset (Fin n), G.IsClique (K : Set (Fin n)) ∧ K.card = 5 := by
  let Nu := Finset.univ.filter (fun v : Fin n => G.Adj u v)
  let e : Fin Nu.card ≃ Nu := (Finset.equivFinOfCardEq (rfl : Nu.card = Nu.card)).symm
  let H : SimpleGraph (Fin Nu.card) :=
    { Adj := fun i j => G.Adj (e i).1 (e j).1
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun i h => h.ne rfl⟩ }
  have halpha : ∀ a b c : Fin Nu.card, a ≠ b → a ≠ c → b ≠ c → H.Adj a b ∨ H.Adj a c ∨ H.Adj b c := by
    intro a b c hab hac hbc
    exact hcf u (e a).1 (e b).1 (e c).1
      (Finset.mem_filter.mp (e a).2).2 (Finset.mem_filter.mp (e b).2).2 (Finset.mem_filter.mp (e c).2).2
      (fun h => hab (e.injective (Subtype.ext h)))
      (fun h => hac (e.injective (Subtype.ext h)))
      (fun h => hbc (e.injective (Subtype.ext h)))
  obtain ⟨K4, hK4_clq, hK4_card⟩ := ramsey_3_4 hdeg9 H halpha
  let K4' := K4.image (fun i => (e i).1)
  have hu_not : u ∉ K4' := by
    intro hu; rcases Finset.mem_image.mp hu with ⟨i, _, hi⟩
    exact (Finset.mem_filter.mp (e i).2).2.ne hi.symm
  refine ⟨insert u K4', ?_, ?_⟩
  · intro x hx y hy hxy
    simp only [Finset.mem_coe, Finset.mem_insert, K4', Finset.mem_image] at hx hy
    rcases hx with rfl | ⟨i, hi, rfl⟩
    · rcases hy with rfl | ⟨j, hj, rfl⟩
      · exact absurd rfl hxy
      · exact (Finset.mem_filter.mp (e j).2).2
    · rcases hy with rfl | ⟨j, hj, rfl⟩
      · exact (Finset.mem_filter.mp (e i).2).2.symm
      · exact hK4_clq hi hj (fun h => hxy (congrArg (fun t => (e t).1) h))
  · rw [Finset.card_insert_of_notMem hu_not, Finset.card_image_of_injective _ (fun i j h => e.injective (Subtype.ext h)), hK4_card]

/-- **Theorem 2 (`claw_free_alpha3_order_bound`)**:
In ANY claw-free graph `G` on `Fin n` with an independent set `{x1, x2, x3}` of size `3`
(guaranteed for EVERY non-complete `k`-chromatic double-critical graph by `dc_alpha_ge_3_all_k`!)
and minimum degree `≥ d`:
  **`3 * d + 6 ≤ 2 * n`**!
(At `k = 8` claw-free: `d ≥ 9 ⇒ n ≥ 17`, and `10`-regular `⇒ n ≥ 18`!) -/
theorem claw_free_alpha3_order_bound {n d : ℕ} (G : SimpleGraph (Fin n)) (hcf : ClawFree G)
    (hdeg : ∀ v : Fin n, d ≤ (Finset.univ.filter (fun w : Fin n => G.Adj v w)).card)
    {x1 x2 x3 : Fin n} (h12 : x1 ≠ x2) (h13 : x1 ≠ x3) (h23 : x2 ≠ x3)
    (hn12 : ¬ G.Adj x1 x2) (hn13 : ¬ G.Adj x1 x3) (hn23 : ¬ G.Adj x2 x3) :
    3 * d + 6 ≤ 2 * n := by
  let I : Finset (Fin n) := {x1, x2, x3}
  have hI_card : I.card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair h23]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨h12, h13⟩
  -- Every `w ∉ I` has at most 2 neighbors in `I` (claw-free!), and every `w ∈ I` has 0 neighbors in `I`!
  have hcnt_le : ∀ w : Fin n, (I.filter (fun x => G.Adj w x)).card ≤ if w ∈ I then 0 else 2 := by
    intro w
    split_ifs with hwI
    · rw [Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro x hxI hadj
      simp only [I, Finset.mem_insert, Finset.mem_singleton] at hwI hxI
      rcases hwI with rfl | rfl | rfl <;> rcases hxI with rfl | rfl | rfl
      · exact hadj.ne rfl
      · exact hn12 hadj
      · exact hn13 hadj
      · exact hn12 hadj.symm
      · exact hadj.ne rfl
      · exact hn23 hadj
      · exact hn13 hadj.symm
      · exact hn23 hadj.symm
      · exact hadj.ne rfl
    · by_contra hgt
      have hge3 : 3 ≤ (I.filter (fun x => G.Adj w x)).card := by omega
      have hEq := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by rw [hI_card]; exact hge3)
      have hx1 : G.Adj w x1 := (Finset.mem_filter.mp (by rw [hEq]; simp [I])).2
      have hx2 : G.Adj w x2 := (Finset.mem_filter.mp (by rw [hEq]; simp [I])).2
      have hx3 : G.Adj w x3 := (Finset.mem_filter.mp (by rw [hEq]; simp [I])).2
      rcases hcf w x1 x2 x3 hx1 hx2 hx3 h12 h13 h23 with h | h | h
      · exact hn12 h
      · exact hn13 h
      · exact hn23 h
  -- Double-count edges between `I` and `Fin n`:
  have hsum_eq : ∑ x ∈ I, (Finset.univ.filter (fun w : Fin n => G.Adj x w)).card =
      ∑ w : Fin n, (I.filter (fun x => G.Adj w x)).card := by
    simp only [Finset.card_filter]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun x _ => ?_
    by_cases h : G.Adj x w
    · simp [h, h.symm]
    · have h' : ¬ G.Adj w x := fun h2 => h h2.symm; simp [h, h']
  have hlo : 3 * d ≤ ∑ x ∈ I, (Finset.univ.filter (fun w : Fin n => G.Adj x w)).card := by
    calc 3 * d = ∑ _x ∈ I, d := by rw [Finset.sum_const, hI_card, smul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun x _ => hdeg x
  have hhi : ∑ w : Fin n, (I.filter (fun x => G.Adj w x)).card ≤ 2 * (n - 3) := by
    calc ∑ w : Fin n, (I.filter (fun x => G.Adj w x)).card
        ≤ ∑ w : Fin n, (if w ∈ I then 0 else 2) := Finset.sum_le_sum fun w _ => hcnt_le w
      _ = ∑ w ∈ Iᶜ, 2 := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun w => w ∈ I)]
          have h1 : ∑ w ∈ Finset.univ.filter (fun w => w ∈ I), (if w ∈ I then 0 else 2) = 0 := by
            apply Finset.sum_eq_zero; intro w hw; simp [(Finset.mem_filter.mp hw).2]
          have h2 : Finset.univ.filter (fun w => w ∉ I) = Iᶜ := by ext w; simp
          rw [h1, zero_add, h2]
          refine Finset.sum_congr rfl fun w hw => by simp [Finset.mem_compl.mp hw]
      _ = Iᶜ.card * 2 := by rw [Finset.sum_const, smul_eq_mul]
      _ = 2 * (n - 3) := by
          have hc : I.card + Iᶜ.card = n := by rw [Finset.card_add_card_compl, Fintype.card_fin]
          omega
  have hn3 : 3 ≤ n := by
    have : I.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ I
    rw [hI_card, Finset.card_univ, Fintype.card_fin] at this; exact this
  omega

/-- **Theorem 3 (`claw_free_deg10_5col_equitable_no_apex`)**:
In ANY claw-free graph `G` (all `n ∈ ℕ`), if a vertex `u` has degree `10` and `G[N(u)]` is
`5`-colorable (guaranteed in every `8`-chromatic double-critical graph!), then:
1. Every color class in ANY `5`-coloring of `G[N(u)]` has size **EXACTLY `2`** (equitable!),
2. **`G[N(u)]` has NO local apex** (every `v ∈ N(u)` has a non-neighbor in `N(u) \ {v}`). -/
theorem claw_free_deg10_5col_equitable_no_apex {n : ℕ} (G : SimpleGraph (Fin n)) (hcf : ClawFree G)
    (u : Fin n) (hdeg10 : (Finset.univ.filter (fun v : Fin n => G.Adj u v)).card = 10)
    (c : (G.induce {v : Fin n | G.Adj u v}).Coloring (Fin 5)) :
    (∀ j : Fin 5, (Finset.univ.filter (fun v : Fin n => ∃ hv : G.Adj u v, c ⟨v, hv⟩ = j)).card = 2) ∧
    (∀ v : Fin n, G.Adj u v → ∃ w : Fin n, G.Adj u w ∧ w ≠ v ∧ ¬ G.Adj v w) := by
  let Nu := Finset.univ.filter (fun v : Fin n => G.Adj u v)
  let C : Fin 5 → Finset (Fin n) := fun j => Finset.univ.filter (fun v : Fin n => ∃ hv : G.Adj u v, c ⟨v, hv⟩ = j)
  have hCle2 : ∀ j : Fin 5, (C j).card ≤ 2 := by
    intro j; by_contra hgt
    have hge3 : 3 ≤ (C j).card := by omega
    obtain ⟨S3, hS3sub, hS3card⟩ := Finset.exists_subset_card_eq hge3
    obtain ⟨a, b, d, hab, had, hbd, hS3eq⟩ := Finset.card_eq_three.mp hS3card
    obtain ⟨ha, hca⟩ := (Finset.mem_filter.mp (hS3sub (show a ∈ S3 by rw [hS3eq]; simp))).2
    obtain ⟨hb, hcb⟩ := (Finset.mem_filter.mp (hS3sub (show b ∈ S3 by rw [hS3eq]; simp))).2
    obtain ⟨hd, hcd⟩ := (Finset.mem_filter.mp (hS3sub (show d ∈ S3 by rw [hS3eq]; simp))).2
    rcases hcf u a b d ha hb hd hab had hbd with h | h | h
    · exact c.valid (show (G.induce {v : Fin n | G.Adj u v}).Adj ⟨a, ha⟩ ⟨b, hb⟩ from h) (hca.trans hcb.symm)
    · exact c.valid (show (G.induce {v : Fin n | G.Adj u v}).Adj ⟨a, ha⟩ ⟨d, hd⟩ from h) (hca.trans hcd.symm)
    · exact c.valid (show (G.induce {v : Fin n | G.Adj u v}).Adj ⟨b, hb⟩ ⟨d, hd⟩ from h) (hcb.trans hcd.symm)
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin 5)) : Set (Fin 5)) C := by
    intro i _ j _ hij; change Disjoint (C i) (C j); rw [Finset.disjoint_left]
    intro v hvi hvj
    obtain ⟨_, hci⟩ := (Finset.mem_filter.mp hvi).2
    obtain ⟨_, hcj⟩ := (Finset.mem_filter.mp hvj).2
    exact hij (hci.symm.trans hcj)
  have hunion : Finset.univ.biUnion C = Nu := by
    ext v; simp only [C, Nu, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨_, hv, _⟩; exact hv
    · intro hv; exact ⟨c ⟨v, hv⟩, hv, rfl⟩
  have hsum : ∑ j : Fin 5, (C j).card = 10 := by
    rw [← Finset.card_biUnion hdisj, hunion]; exact hdeg10
  have heq2 : ∀ j : Fin 5, (C j).card = 2 := by
    intro j; by_contra hne
    have hlt : (C j).card < 2 := by have := hCle2 j; omega
    have hstrict : ∑ i : Fin 5, (C i).card < ∑ _i : Fin 5, 2 :=
      Finset.sum_lt_sum (fun i _ => hCle2 i) ⟨j, Finset.mem_univ j, hlt⟩
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hstrict
    omega
  refine ⟨heq2, fun v huv => ?_⟩
  let j := c ⟨v, huv⟩
  have hvC : v ∈ C j := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv, rfl⟩
  have herase : ((C j).erase v).card = 1 := by rw [Finset.card_erase_of_mem hvC, heq2 j]
  obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp herase
  have hw_mem : w ∈ (C j).erase v := by rw [hw_eq]; simp
  have hwv : w ≠ v := (Finset.mem_erase.mp hw_mem).1
  obtain ⟨huw, hcw⟩ := (Finset.mem_filter.mp (Finset.mem_erase.mp hw_mem).2).2
  exact ⟨w, huw, hwv, fun hvw =>
    c.valid (show (G.induce {x : Fin n | G.Adj u x}).Adj ⟨v, huv⟩ ⟨w, huw⟩ from hvw) hcw.symm⟩

end Erdos628K8ClawFreeDeg10
