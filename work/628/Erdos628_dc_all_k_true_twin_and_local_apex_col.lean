import Mathlib

/-!
# Erdős Problem #628 — All-`k` True-Twin / Local-Apex Coloring & `k = 8` Claw-Free Reduction

Proves four general, all-`n` structural theorems for double-critical graphs (advancing both
general-`k` theory and the `k = 8` claw-free Rolek–Song closure):

1. **`dc_local_apex_set_outside_edge_col`** (All `k ≥ 4`, all `n`):
   In ANY `k`-chromatic double-critical graph `G`, if `A ⊆ N(u)` is a set of local apexes of `N(u)`
   (every `a ∈ A` is adjacent to every `w ∈ N(u) \ {a}`) AND there is an edge `b₁ ~ b₂` disjoint
   from `N[u] ∪ N(A)`, then **`G[N(u) \ A]` is `(k - 3 - |A|)`-colorable**!
2. **`dc_true_twin_nbr_col`** (All `k ≥ 4`, all `n`):
   In ANY `k`-chromatic double-critical graph `G`, if `u ~ a` are **true twins** (`N[u] = N[a]`)
   and `B(u) = V \ N[u]` contains an edge `b₁ ~ b₂` (automatic whenever `B(u) ≠ ∅`, since
   `χ(G[B(u)]) ≥ 3`), then **`G[N(u) \ {a}]` is `(k - 4)`-colorable**!
3. **`dc_claw_free_true_twin_deg_le`** (All `k ≥ 4`, all `n`):
   In ANY claw-free `k`-chromatic double-critical graph `G`, if `u ~ a` are true twins and `B(u)`
   contains an edge, then **`deg(u) ≤ 2k - 7`**!
   (Instantly rules out true twins with `B(u) ≠ ∅` for `k ∈ {5, 6, 7}` where `δ ≥ k + 1 > 2k - 7`,
   and pins `deg(u) = 9` at `k = 8`!)
4. **`dc_k8_K6_no_2reg_deg9_vertex`** (All `n`):
   No vertex `q` of a `K_6` clique in ANY graph can have `deg(q) = 9` with a `2`-regular
   complement on `N(q)` (since `K_9 - C_9` has `ω = 4 < 5`, proved directly via degree-sum in `H`!).

Pure-math, standard Lean 4 axioms only.
-/

open SimpleGraph Finset
open scoped Classical

namespace Erdos628TrueTwinAndLocalApex

/-- A graph is claw-free if no vertex has three pairwise non-adjacent neighbors. -/
def ClawFree {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∀ w x y z : Fin n,
    G.Adj w x → G.Adj w y → G.Adj w z →
    x ≠ y → x ≠ z → y ≠ z →
    G.Adj x y ∨ G.Adj x z ∨ G.Adj y z

/-- **Theorem 1 (`dc_local_apex_set_outside_edge_col`)**:
For ALL `k ≥ 4` and ALL `n ∈ ℕ`, if `G` is a `k`-chromatic double-critical graph, `A ⊆ N(u)` is
a set of local apexes of `N(u)` (every `a ∈ A` is adjacent to all other vertices of `N(u)`),
and `b₁ ~ b₂` is an edge disjoint from `N[u] ∪ N(A)`, then `G[N(u) \ A]` is `(k - 3 - |A|)`-colorable! -/
theorem dc_local_apex_set_outside_edge_col {n k : ℕ} (hk : 4 ≤ k) (G : SimpleGraph (Fin n))
    (hdc : ∀ x y : Fin n, G.Adj x y → (G.induce ({x, y} : Set (Fin n))ᶜ).Colorable (k - 2))
    (u : Fin n) (A : Finset (Fin n))
    (hA_sub : ∀ a ∈ A, G.Adj u a)
    (hA_apex : ∀ a ∈ A, ∀ w : Fin n, G.Adj u w → w ≠ a → G.Adj a w)
    (b₁ b₂ : Fin n) (hb12 : G.Adj b₁ b₂)
    (hb1_u : b₁ ≠ u) (hb2_u : b₂ ≠ u)
    (hb1_nu : ¬ G.Adj u b₁) (hb2_nu : ¬ G.Adj u b₂)
    (hb1_nA : ∀ a ∈ A, ¬ G.Adj a b₁) (hb2_nA : ∀ a ∈ A, ¬ G.Adj a b₂) :
    (G.induce {w : Fin n | G.Adj u w ∧ w ∉ A}).Colorable (k - 3 - A.card) := by
  obtain ⟨c⟩ := hdc b₁ b₂ hb12
  have hu_mem : u ∈ ({b₁, b₂} : Set (Fin n))ᶜ := by
    simp [hb1_u.symm, hb2_u.symm]
  have hA_mem : ∀ a ∈ A, a ∈ ({b₁, b₂} : Set (Fin n))ᶜ := by
    intro a ha
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨fun h => by subst h; exact hb1_nu (hA_sub a ha),
           fun h => by subst h; exact hb2_nu (hA_sub a ha)⟩
  let S : Finset (Fin n) := insert u A
  have hS_mem : ∀ x ∈ S, x ∈ ({b₁, b₂} : Set (Fin n))ᶜ := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hxA
    · exact hu_mem
    · exact hA_mem x hxA
  have hu_not_A : u ∉ A := fun h => (hA_sub u h).ne rfl
  have hS_card : S.card = A.card + 1 := Finset.card_insert_of_notMem hu_not_A
  -- `c` is injective on `S` because `S` is a clique!
  let colOf : Fin n → Fin (k - 2) := fun x =>
    if hx : x ∈ ({b₁, b₂} : Set (Fin n))ᶜ then c ⟨x, hx⟩ else ⟨0, by omega⟩
  have hcolOf_eq : ∀ x (hx : x ∈ ({b₁, b₂} : Set (Fin n))ᶜ), colOf x = c ⟨x, hx⟩ := by
    intro x hx; dsimp only [colOf]; rw [dif_pos hx]
  have hS_inj : Set.InjOn colOf (S : Set (Fin n)) := by
    intro x hx y hy hxy
    by_contra hne
    have hxy_adj : G.Adj x y := by
      simp only [Finset.mem_coe, S, Finset.mem_insert] at hx hy
      rcases hx with rfl | hxA
      · rcases hy with rfl | hyA
        · exact absurd rfl hne
        · exact hA_sub y hyA
      · rcases hy with rfl | hyA
        · exact (hA_sub x hxA).symm
        · exact hA_apex x hxA y (hA_sub y hyA) (Ne.symm hne)
    have h1 := hcolOf_eq x (hS_mem x hx)
    have h2 := hcolOf_eq y (hS_mem y hy)
    rw [h1, h2] at hxy
    exact c.valid (show (G.induce ({b₁, b₂} : Set (Fin n))ᶜ).Adj ⟨x, hS_mem x hx⟩ ⟨y, hS_mem y hy⟩ from hxy_adj) hxy
  let usedCols : Finset (Fin (k - 2)) := S.image colOf
  have hused_card : usedCols.card = A.card + 1 := by
    rw [Finset.card_image_of_injOn hS_inj, hS_card]
  let remCols : Finset (Fin (k - 2)) := Finset.univ \ usedCols
  have hrem_card : remCols.card = k - 3 - A.card := by
    have hsub : usedCols ⊆ Finset.univ := Finset.subset_univ _
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_univ, Fintype.card_fin, hused_card]
    omega
  -- Map `remCols` bijectively to `Fin (k - 3 - A.card)`
  have hequiv : Nonempty (remCols ≃ Fin (k - 3 - A.card)) := by
    rw [← Fintype.card_eq]
    simp [hrem_card]
  obtain ⟨e⟩ := hequiv
  -- Every `w ∈ N(u) \ A` is in `({b₁, b₂})ᶜ` and its color is in `remCols`
  have hw_mem : ∀ w : Fin n, G.Adj u w → w ∉ A → w ∈ ({b₁, b₂} : Set (Fin n))ᶜ := by
    intro w huw _
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨fun h => by subst h; exact hb1_nu huw, fun h => by subst h; exact hb2_nu huw⟩
  have hw_rem : ∀ w : Fin n, (huw : G.Adj u w) → (hwA : w ∉ A) →
      c ⟨w, hw_mem w huw hwA⟩ ∈ remCols := by
    intro w huw hwA
    rw [Finset.mem_sdiff]
    refine ⟨Finset.mem_univ _, ?_⟩
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨x, hxS, hxc⟩
    rw [hcolOf_eq x (hS_mem x hxS)] at hxc
    have hxw : G.Adj x w := by
      rcases Finset.mem_insert.mp hxS with rfl | hxA
      · exact huw
      · exact hA_apex x hxA w huw (fun h => hwA (h ▸ hxA))
    exact c.valid (show (G.induce ({b₁, b₂} : Set (Fin n))ᶜ).Adj ⟨x, hS_mem x hxS⟩ ⟨w, hw_mem w huw hwA⟩ from hxw) hxc
  refine ⟨Coloring.mk (fun w => e ⟨c ⟨w.1, hw_mem w.1 w.2.1 w.2.2⟩, hw_rem w.1 w.2.1 w.2.2⟩) ?_⟩
  intro x y hxy heq
  have h1 := e.injective heq
  have h2 : c ⟨x.1, hw_mem x.1 x.2.1 x.2.2⟩ = c ⟨y.1, hw_mem y.1 y.2.1 y.2.2⟩ := congrArg Subtype.val h1
  exact c.valid (show (G.induce ({b₁, b₂} : Set (Fin n))ᶜ).Adj ⟨x.1, hw_mem x.1 x.2.1 x.2.2⟩ ⟨y.1, hw_mem y.1 y.2.1 y.2.2⟩ from hxy) h2

/-- **Theorem 2 (`dc_true_twin_nbr_col`)**:
For ALL `k ≥ 4` and ALL `n ∈ ℕ`, if `u ~ a` are true twins (`N[u] = N[a]`) in a `k`-chromatic
double-critical graph `G` and `B(u) = V \ N[u]` contains an edge `b₁ ~ b₂`, then
**`G[N(u) \ {a}]` is `(k - 4)`-colorable**! -/
theorem dc_true_twin_nbr_col {n k : ℕ} (hk : 4 ≤ k) (G : SimpleGraph (Fin n))
    (hdc : ∀ x y : Fin n, G.Adj x y → (G.induce ({x, y} : Set (Fin n))ᶜ).Colorable (k - 2))
    {u a : Fin n} (hua : G.Adj u a)
    (htwin : ∀ w : Fin n, w ≠ u → w ≠ a → (G.Adj u w ↔ G.Adj a w))
    (b₁ b₂ : Fin n) (hb12 : G.Adj b₁ b₂)
    (hb1_u : b₁ ≠ u) (hb2_u : b₂ ≠ u)
    (hb1_nu : ¬ G.Adj u b₁) (hb2_nu : ¬ G.Adj u b₂) :
    (G.induce {w : Fin n | G.Adj u w ∧ w ≠ a}).Colorable (k - 4) := by
  have h1 := dc_local_apex_set_outside_edge_col hk G hdc u {a}
    (by intro x hx; rw [Finset.mem_singleton.mp hx]; exact hua)
    (by intro x hx w huw hwx; rw [Finset.mem_singleton.mp hx] at hwx ⊢
        exact (htwin w huw.ne.symm hwx).mp huw)
    b₁ b₂ hb12 hb1_u hb2_u hb1_nu hb2_nu
    (by intro x hx; rw [Finset.mem_singleton.mp hx]
        intro hab; exact hb1_nu ((htwin b₁ hb1_u (hab.ne.symm)).mpr hab))
    (by intro x hx; rw [Finset.mem_singleton.mp hx]
        intro hab; exact hb2_nu ((htwin b₂ hb2_u (hab.ne.symm)).mpr hab))
  simp only [Finset.card_singleton] at h1
  have hsub : k - 3 - 1 = k - 4 := by omega
  rw [hsub] at h1
  obtain ⟨c⟩ := h1
  refine ⟨Coloring.mk (fun w => c ⟨w.1, w.2.1, by simpa using w.2.2⟩) ?_⟩
  intro x y hxy
  exact c.valid (show (G.induce {w : Fin n | G.Adj u w ∧ w ∉ ({a} : Finset (Fin n))}).Adj
    ⟨x.1, x.2.1, by simpa using x.2.2⟩ ⟨y.1, y.2.1, by simpa using y.2.2⟩ from hxy)

/-- **Theorem 3 (`dc_claw_free_true_twin_deg_le`)**:
For ALL `k ≥ 4` and ALL `n ∈ ℕ`, in ANY claw-free `k`-chromatic double-critical graph `G`,
if `u ~ a` are true twins and `B(u)` contains an edge, then **`deg(u) ≤ 2 * k - 7`**! -/
theorem dc_claw_free_true_twin_deg_le {n k : ℕ} (hk : 4 ≤ k) (G : SimpleGraph (Fin n))
    (hcf : ClawFree G)
    (hdc : ∀ x y : Fin n, G.Adj x y → (G.induce ({x, y} : Set (Fin n))ᶜ).Colorable (k - 2))
    {u a : Fin n} (hua : G.Adj u a)
    (htwin : ∀ w : Fin n, w ≠ u → w ≠ a → (G.Adj u w ↔ G.Adj a w))
    (b₁ b₂ : Fin n) (hb12 : G.Adj b₁ b₂)
    (hb1_u : b₁ ≠ u) (hb2_u : b₂ ≠ u)
    (hb1_nu : ¬ G.Adj u b₁) (hb2_nu : ¬ G.Adj u b₂) :
    (Finset.univ.filter (fun w : Fin n => G.Adj u w)).card ≤ 2 * k - 7 := by
  obtain ⟨c⟩ := dc_true_twin_nbr_col hk G hdc hua htwin b₁ b₂ hb12 hb1_u hb2_u hb1_nu hb2_nu
  let S := Finset.univ.filter (fun w : Fin n => G.Adj u w ∧ w ≠ a)
  let N := Finset.univ.filter (fun w : Fin n => G.Adj u w)
  have hN_card : N.card = S.card + 1 := by
    have haN : a ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hua⟩
    have hSeq : S = N.erase a := by
      ext w; simp [S, N, and_comm]
    rw [hSeq, Finset.card_erase_of_mem haN]
    have hpos : 1 ≤ N.card := Finset.card_pos.mpr ⟨a, haN⟩
    omega
  -- Every color class of `c` on `S` has size ≤ 2 (claw-free at `u`!)
  let C : Fin (k - 4) → Finset (Fin n) := fun col =>
    S.filter (fun w => ∃ hw : G.Adj u w ∧ w ≠ a, c ⟨w, hw⟩ = col)
  have hC_le2 : ∀ col : Fin (k - 4), (C col).card ≤ 2 := by
    intro col
    by_contra hgt
    have h3 : 3 ≤ (C col).card := by omega
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq h3
    obtain ⟨x, y, z, hxy, hxz, hyz, hTeq⟩ := Finset.card_eq_three.mp hTcard
    have hx : x ∈ C col := hTsub (by rw [hTeq]; simp)
    have hy : y ∈ C col := hTsub (by rw [hTeq]; simp)
    have hz : z ∈ C col := hTsub (by rw [hTeq]; simp)
    obtain ⟨_, hxw, hcx⟩ := Finset.mem_filter.mp hx
    obtain ⟨_, hyw, hcy⟩ := Finset.mem_filter.mp hy
    obtain ⟨_, hzw, hcz⟩ := Finset.mem_filter.mp hz
    rcases hcf u x y z hxw.1 hyw.1 hzw.1 hxy hxz hyz with h1 | h2 | h3
    · exact c.valid (show (G.induce {w : Fin n | G.Adj u w ∧ w ≠ a}).Adj ⟨x, hxw⟩ ⟨y, hyw⟩ from h1) (hcx.trans hcy.symm)
    · exact c.valid (show (G.induce {w : Fin n | G.Adj u w ∧ w ≠ a}).Adj ⟨x, hxw⟩ ⟨z, hzw⟩ from h2) (hcx.trans hcz.symm)
    · exact c.valid (show (G.induce {w : Fin n | G.Adj u w ∧ w ≠ a}).Adj ⟨y, hyw⟩ ⟨z, hzw⟩ from h3) (hcy.trans hcz.symm)
  have hS_le : S.card ≤ ∑ col : Fin (k - 4), (C col).card := by
    have hcov : S ⊆ Finset.univ.biUnion C := by
      intro w hw
      have hmem : G.Adj u w ∧ w ≠ a := (Finset.mem_filter.mp hw).2
      exact Finset.mem_biUnion.mpr ⟨c ⟨w, hmem⟩, Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨hw, hmem, rfl⟩⟩
    exact (Finset.card_le_card hcov).trans Finset.card_biUnion_le
  have hsum_le : ∑ col : Fin (k - 4), (C col).card ≤ 2 * (k - 4) := by
    calc ∑ col : Fin (k - 4), (C col).card
        ≤ ∑ _col : Fin (k - 4), 2 := Finset.sum_le_sum (fun col _ => hC_le2 col)
      _ = 2 * (k - 4) := by simp [mul_comm]
  show N.card ≤ 2 * k - 7
  omega

/-- **Theorem 4 (`dc_k8_K6_no_2reg_deg9_vertex`)**:
In ANY graph `G` on `Fin n`, NO vertex `q` of a `K_6` clique can have `deg(q) = 9` with every
`w ∈ N(q)` having `2` non-neighbors in `N(q)` (since `K_9 - C_9` has `ω = 4 < 5`!). -/
theorem dc_k8_K6_no_2reg_deg9_vertex {n : ℕ} (G : SimpleGraph (Fin n))
    (Q : Finset (Fin n)) (hQ : G.IsClique (Q : Set (Fin n))) (hQcard : Q.card = 6)
    (q : Fin n) (hq : q ∈ Q)
    (hdeg : (Finset.univ.filter (fun w : Fin n => G.Adj q w)).card = 9)
    (h2reg : ∀ w : Fin n, G.Adj q w →
      (Finset.univ.filter (fun x : Fin n => G.Adj q x ∧ x ≠ w ∧ ¬ G.Adj w x)).card = 2) :
    False := by
  let Nq := Finset.univ.filter (fun w : Fin n => G.Adj q w)
  let K := Q.erase q
  have hKcard : K.card = 5 := by rw [Finset.card_erase_of_mem hq, hQcard]
  have hKsub : K ⊆ Nq := by
    intro w hw
    obtain ⟨hwne, hwQ⟩ := Finset.mem_erase.mp hw
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hQ hq hwQ (Ne.symm hwne)⟩
  let R := Nq \ K
  have hRcard : R.card = 4 := by
    rw [Finset.card_sdiff_of_subset hKsub, hdeg, hKcard]
  -- Count non-edges `(w, x)` with `w ∈ K` and `x ∈ R`:
  -- Every `w ∈ K` is adjacent to all other vertices of `K`, so ALL 2 of its non-neighbors in `Nq` lie in `R`!
  -- Hence `∑_{w ∈ K} non_deg_R(w) = 5 * 2 = 10`.
  -- On the other hand, every `x ∈ R` has `non_deg_K(x) ≤ non_deg_{Nq}(x) = 2`,
  -- so `∑_{x ∈ R} non_deg_K(x) ≤ 4 * 2 = 8`. Contradiction (`10 ≤ 8`)!
  let E : Finset (Fin n × Fin n) := (K ×ˢ R).filter (fun p => ¬ G.Adj p.1 p.2)
  have hE_left : E.card = ∑ w ∈ K, (R.filter (fun x => ¬ G.Adj w x)).card := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun p _ => ⟨p.1, p.2⟩) ?_ ?_ ?_
    · intro p hp
      obtain ⟨hKR, hna⟩ := Finset.mem_filter.mp hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hKR
      exact Finset.mem_sigma.mpr ⟨hp1, Finset.mem_filter.mpr ⟨hp2, hna⟩⟩
    · intro p1 _ p2 _ heq
      cases p1; cases p2; simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
      exact Prod.ext heq.1 heq.2
    · intro s hs
      obtain ⟨hs1, hs2⟩ := Finset.mem_sigma.mp hs
      obtain ⟨hs2R, hna⟩ := Finset.mem_filter.mp hs2
      exact ⟨(s.1, s.2), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hs1, hs2R⟩, hna⟩, rfl⟩
  have hE_right : E.card = ∑ x ∈ R, (K.filter (fun w => ¬ G.Adj w x)).card := by
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_
    · intro p hp
      obtain ⟨hKR, hna⟩ := Finset.mem_filter.mp hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hKR
      exact Finset.mem_sigma.mpr ⟨hp2, Finset.mem_filter.mpr ⟨hp1, hna⟩⟩
    · intro p1 _ p2 _ heq
      cases p1; cases p2; simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
      exact Prod.ext heq.2 heq.1
    · intro s hs
      obtain ⟨hs1, hs2⟩ := Finset.mem_sigma.mp hs
      obtain ⟨hs2K, hna⟩ := Finset.mem_filter.mp hs2
      exact ⟨(s.2, s.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hs2K, hs1⟩, hna⟩, rfl⟩
  have hleft_val : ∑ w ∈ K, (R.filter (fun x => ¬ G.Adj w x)).card = 10 := by
    have heach : ∀ w ∈ K, (R.filter (fun x => ¬ G.Adj w x)).card = 2 := by
      intro w hw
      have hwq : G.Adj q w := (Finset.mem_filter.mp (hKsub hw)).2
      have hset : R.filter (fun x => ¬ G.Adj w x) =
          Finset.univ.filter (fun x : Fin n => G.Adj q x ∧ x ≠ w ∧ ¬ G.Adj w x) := by
        ext x
        simp only [R, Nq, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨hqx, hxK⟩, hna⟩
          exact ⟨hqx, fun h => hxK (h ▸ hw), hna⟩
        · rintro ⟨hqx, hxw, hna⟩
          refine ⟨⟨hqx, ?_⟩, hna⟩
          intro hxK
          exact hna (hQ (Finset.mem_erase.mp hw).2 (Finset.mem_erase.mp hxK).2 (Ne.symm hxw))
      rw [hset, h2reg w hwq]
    rw [Finset.sum_congr rfl heach, Finset.sum_const, hKcard]; rfl
  have hright_le : ∑ x ∈ R, (K.filter (fun w => ¬ G.Adj w x)).card ≤ 8 := by
    have heach : ∀ x ∈ R, (K.filter (fun w => ¬ G.Adj w x)).card ≤ 2 := by
      intro x hx
      have hxNq : x ∈ Nq := (Finset.mem_sdiff.mp hx).1
      have hxq : G.Adj q x := (Finset.mem_filter.mp hxNq).2
      have hxnotK : x ∉ K := (Finset.mem_sdiff.mp hx).2
      have hsub : K.filter (fun w => ¬ G.Adj w x) ⊆
          Finset.univ.filter (fun w : Fin n => G.Adj q w ∧ w ≠ x ∧ ¬ G.Adj x w) := by
        intro w hw
        obtain ⟨hwK, hna⟩ := Finset.mem_filter.mp hw
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp (hKsub hwK)).2,
          fun h => hxnotK (h ▸ hwK),
          fun h => hna h.symm⟩
      calc (K.filter (fun w => ¬ G.Adj w x)).card
          ≤ (Finset.univ.filter (fun w : Fin n => G.Adj q w ∧ w ≠ x ∧ ¬ G.Adj x w)).card :=
            Finset.card_le_card hsub
        _ = 2 := h2reg x hxq
    calc ∑ x ∈ R, (K.filter (fun w => ¬ G.Adj w x)).card
        ≤ ∑ _x ∈ R, 2 := Finset.sum_le_sum heach
      _ = 8 := by rw [Finset.sum_const, hRcard]; rfl
  omega

end Erdos628TrueTwinAndLocalApex
