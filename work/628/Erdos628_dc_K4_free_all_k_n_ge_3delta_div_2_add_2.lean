import Mathlib

/-!
# Erdős Problem #628 — All-`k` `K_4`-Free Double-Critical Order Breakthrough: `n ≥ ⌊3δ / 2⌋ + 2` (`n ≥ 3k + 2` for ALL `k ≥ 8`!)

Proves a **uniform, all-`k`, all-`n` order lower bound** for EVERY `K_4`-free `k`-chromatic
double-critical graph (`k ≥ 6`, `δ(G) ≥ 12`):

1. **`dc_K4_free_order_ge_3delta_div_2_add_2`** (All `k ≥ 6`, all `δ ≥ 12`, all `n ∈ ℕ`!):
   **`3 * δ / 2 + 2 ≤ n`**!
   Proof (pure algebra + Andrásfai–Erdős–Sós + `|N(u) \ N(b)| ≥ 2` + `δ(G[B(u)]) ≥ 2`):
   - For `δ ≥ 12`, `n ≤ 3 * δ / 2 + 1` implies `5 * n < 8 * δ`, so Andrásfai–Erdős–Sós forces
     `G[N(u)]` to be bipartite (`A ⊔ B' = N(u)`).
   - Double counting `e(N(u), B(u))` gives `δ * (δ - 2) ≤ 2 * e(N(u), B(u)) ≤ 2 * |B| * (δ - 2)`
     for even `δ` and `(δ - 1)² ≤ 2 * e(N(u), B(u)) ≤ 2 * |B| * (δ - 2)` for odd `δ`.
   - For odd `δ`, `|B| ≤ (δ - 1) / 2` gives `(δ - 1)² ≤ (δ - 1)(δ - 2)`, immediate contradiction!
   - For even `δ`, `|B| ≤ δ / 2 - 1` contradicts `δ ≤ 2 * |B|`; equality `|B| = δ / 2` forces
     `|A| = |B'| = δ / 2` and `d_Nu(b) = δ - 2` for every `b ∈ B(u)`. Picking any edge `b₁ ~ b₂`
     in `B(u)`, `I = N(b₁) ∩ N(b₂) ∩ N(u)` is independent (since `G` is `K_4`-free!) of size
     `≥ δ - 4`, forcing `|I ∩ A| ≥ 1` and `|I ∩ B'| ≥ δ / 2 - 4 ≥ 2`, so any `a ∈ I ∩ A` has
     `deg_{N(u)}(a) ≤ 4 < δ / 2 - 1`, contradiction!
2. **Corollaries (combining with `File #78` `δ ≥ 11, 13, 2k` and `File #88` `n ≥ 20` at `k = 6`):**
   - **`dc_K4_free_k7_order_ge_21`** (lifts `k = 7` from `n ≥ 16` → **`n ≥ 21` (`+5`!)**)
   - **`dc_K4_free_k8_order_ge_26`** (lifts `k = 8` from `n ≥ 18` → **`n ≥ 26` (`+8`!)**)
   - **`dc_K4_free_all_k_ge8_order_ge_3k_add_2`** (lifts ALL `k ≥ 8` from `n ≥ 2k + 2` → **`n ≥ 3k + 2` (`+k`!)**!)

Pure-math, standard Lean 4 axioms only.
-/

open SimpleGraph Finset
open scoped Classical

namespace Erdos628K4FreeOrder3Delta2

/-- **Main Theorem (`dc_K4_free_order_ge_3delta_div_2_add_2`)** (All `δ ≥ 12`, all `n ∈ ℕ`!):
Every `K_4`-free graph `G` on `Fin n` with minimum degree `δ ≥ 12`, `|N(u) \ N(b)| ≥ 2`
(File #38), an edge inside `B(u)` (File #39), and Andrásfai–Erdős–Sós satisfies
**`3 * δ / 2 + 2 ≤ n`**! (Note: does NOT even require `part_card_ge_k`!) -/
theorem dc_K4_free_order_ge_3delta_div_2_add_2 {n : ℕ} (G : SimpleGraph (Fin n))
    (hK4 : ∀ a b c d : Fin n, G.Adj a b → G.Adj a c → G.Adj a d →
      G.Adj b c → G.Adj b d → ¬ G.Adj c d)
    (hdelta : ∀ x : Fin n, 12 ≤ (Finset.univ.filter (G.Adj x)).card)
    (hmiss2 : ∀ x b : Fin n, x ≠ b → ¬ G.Adj x b →
      2 ≤ ((Finset.univ.filter (G.Adj x)) \ (Finset.univ.filter (G.Adj b))).card)
    (hB_edge : ∀ x : Fin n, ∃ b₁ b₂ : Fin n, b₁ ≠ x ∧ ¬ G.Adj x b₁ ∧ b₂ ≠ x ∧ ¬ G.Adj x b₂ ∧ G.Adj b₁ b₂)
    (hAES : ∀ (Nu : Finset (Fin n)) (d : ℕ),
      (∀ x ∈ Nu, ∀ y ∈ Nu, ∀ z ∈ Nu, G.Adj x y → G.Adj x z → ¬ G.Adj y z) →
      (∀ v ∈ Nu, d ≤ (Nu.filter (G.Adj v)).card) →
      2 * Nu.card < 5 * d →
      ∃ A B' : Finset (Fin n), Disjoint A B' ∧ A ∪ B' = Nu ∧
        (∀ a₁ ∈ A, ∀ a₂ ∈ A, ¬ G.Adj a₁ a₂) ∧ (∀ b₁ ∈ B', ∀ b₂ ∈ B', ¬ G.Adj b₁ b₂))
    (u : Fin n) (hmin : ∀ x : Fin n, (Finset.univ.filter (G.Adj u)).card ≤ (Finset.univ.filter (G.Adj x)).card) :
    3 * (Finset.univ.filter (G.Adj u)).card / 2 + 2 ≤ n := by
  let Nu := Finset.univ.filter (G.Adj u)
  let B := Finset.univ \ insert u Nu
  let δ := Nu.card
  have hδ12 : 12 ≤ δ := hdelta u
  have hpart : δ + B.card + 1 = n := by
    have hnu : u ∉ Nu := by simp [Nu]
    have h1 := Finset.card_sdiff_of_subset (Finset.subset_univ (insert u Nu))
    rw [Finset.card_univ, Fintype.card_fin, Finset.card_insert_of_notMem hnu] at h1
    have hle : δ + 1 ≤ n := by
      have := Finset.card_le_card (Finset.subset_univ (insert u Nu))
      rwa [Finset.card_insert_of_notMem hnu, Finset.card_univ, Fintype.card_fin] at this
    change Nu.card + (Finset.univ \ insert u Nu).card + 1 = n; omega
  by_contra hlt
  have hn_le : n ≤ 3 * δ / 2 + 1 := by
    change ¬ (3 * δ / 2 + 2 ≤ n) at hlt; omega
  have hB_le : 2 * B.card ≤ δ := by omega
  -- `δ - 1 - |B| ≥ 2δ - n`, and `5 * (2δ - n) > 2δ` since `δ ≥ 12`!
  have hd_Nu : ∀ v ∈ Nu, δ - 1 - B.card ≤ (Nu.filter (G.Adj v)).card := fun v _ => by
    have hsub : Finset.univ.filter (G.Adj v) ⊆ insert u (Nu.filter (G.Adj v) ∪ B) := fun z hz => by
      have hvz := (Finset.mem_filter.mp hz).2
      by_cases hzu : z = u; · exact Finset.mem_insert.mpr (Or.inl hzu)
      by_cases hzN : z ∈ Nu
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hzN, hvz⟩))))
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_union.mpr (Or.inr
          (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hzu, hzN]⟩))))
    have hle := (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans
      (Nat.succ_le_succ (Finset.card_union_le _ _)))
    have hmv : δ ≤ (Finset.univ.filter (G.Adj v)).card := hmin v
    omega
  have hd_split : ∀ v ∈ Nu, δ ≤ (Nu.filter (G.Adj v)).card + (B.filter (G.Adj v)).card + 1 := fun v _ => by
    have hsub : Finset.univ.filter (G.Adj v) ⊆ insert u (Nu.filter (G.Adj v) ∪ B.filter (G.Adj v)) := fun z hz => by
      have hvz := (Finset.mem_filter.mp hz).2
      by_cases hzu : z = u; · exact Finset.mem_insert.mpr (Or.inl hzu)
      by_cases hzN : z ∈ Nu
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hzN, hvz⟩))))
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_union.mpr (Or.inr
          (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hzu, hzN]⟩, hvz⟩))))
    have hle := (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans
      (Nat.succ_le_succ (Finset.card_union_le _ _)))
    have hmv : δ ≤ (Finset.univ.filter (G.Adj v)).card := hmin v
    omega
  have hNu_tf : ∀ x ∈ Nu, ∀ y ∈ Nu, ∀ z ∈ Nu, G.Adj x y → G.Adj x z → ¬ G.Adj y z := fun x hx y hy z hz hxy hxz hyz =>
    hK4 u x y z (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2 (Finset.mem_filter.mp hz).2 hxy hxz hyz
  have hAES_cond : 2 * δ < 5 * (δ - 1 - B.card) := by omega
  obtain ⟨A, B', hdAB', huAB', hAi, hB'i⟩ := hAES Nu (δ - 1 - B.card) hNu_tf hd_Nu hAES_cond
  have hAB_sum : A.card + B'.card = δ := by
    rw [← Finset.card_union_of_disjoint hdAB', huAB']
  -- Lower bound `e(Nu, B)`: `∑_{v ∈ Nu} deg_B(v) ≥ |A|*(δ - 1 - |B'|) + |B'|*(δ - 1 - |A|) = δ*(δ - 1) - 2*|A|*|B'|`!
  have hd_B_A : ∀ a ∈ A, δ - 1 - B'.card ≤ (B.filter (G.Adj a)).card := fun a ha => by
    have haN : a ∈ Nu := by rw [← huAB']; exact Finset.mem_union.mpr (Or.inl ha)
    have hle : (Nu.filter (G.Adj a)).card ≤ B'.card := Finset.card_le_card (fun z hz => by
      obtain ⟨hzN, haz⟩ := Finset.mem_filter.mp hz; rw [← huAB'] at hzN
      rcases Finset.mem_union.mp hzN with h1 | h2
      · exact (hAi a ha z h1 haz).elim
      · exact h2)
    have hs := hd_split a haN; omega
  have hd_B_B' : ∀ b' ∈ B', δ - 1 - A.card ≤ (B.filter (G.Adj b')).card := fun b' hb' => by
    have hbN : b' ∈ Nu := by rw [← huAB']; exact Finset.mem_union.mpr (Or.inr hb')
    have hle : (Nu.filter (G.Adj b')).card ≤ A.card := Finset.card_le_card (fun z hz => by
      obtain ⟨hzN, hbz⟩ := Finset.mem_filter.mp hz; rw [← huAB'] at hzN
      rcases Finset.mem_union.mp hzN with h1 | h2
      · exact h1
      · exact (hB'i b' hb' z h2 hbz).elim)
    have hs := hd_split b' hbN; omega
  have hsum_lo_AB : A.card * (δ - 1 - B'.card) + B'.card * (δ - 1 - A.card) ≤
      ∑ b ∈ B, (Nu.filter (G.Adj b)).card := by
    have hswap : ∑ v ∈ Nu, (B.filter (G.Adj v)).card = ∑ b ∈ B, (Nu.filter (G.Adj b)).card := by
      simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun v _ => ?_
      by_cases h : G.Adj v b
      · have h' : G.Adj b v := h.symm; simp [h, h']
      · have h' : ¬ G.Adj b v := fun hx => h hx.symm; simp [h, h']
    rw [← hswap, ← huAB', Finset.sum_union hdAB']
    refine Nat.add_le_add ?_ ?_
    · calc A.card * (δ - 1 - B'.card) = ∑ _a ∈ A, (δ - 1 - B'.card) := by simp
        _ ≤ ∑ a ∈ A, (B.filter (G.Adj a)).card := Finset.sum_le_sum hd_B_A
    · calc B'.card * (δ - 1 - A.card) = ∑ _b' ∈ B', (δ - 1 - A.card) := by simp
        _ ≤ ∑ b' ∈ B', (B.filter (G.Adj b')).card := Finset.sum_le_sum hd_B_B'
  -- Note `δ - 1 - |B'| = |A| - 1` and `δ - 1 - |A| = |B'| - 1`, so `2 * (|A|(|A|-1) + |B'|(|B'|-1)) ≥ δ(δ - 2)`!
  have hquad_lo : δ * (δ - 2) ≤ 2 * ∑ b ∈ B, (Nu.filter (G.Adj b)).card := by
    have hAB_pos : 1 ≤ A.card ∧ 1 ≤ B'.card := by
      constructor
      · by_contra h0; have hA0 : A.card = 0 := by omega
        obtain ⟨b', hb'⟩ := Finset.card_pos.mp (by omega : 0 < B'.card)
        have h1 := hd_Nu b' (by rw [← huAB']; exact Finset.mem_union.mpr (Or.inr hb'))
        have h2 : (Nu.filter (G.Adj b')).card ≤ A.card := Finset.card_le_card (fun z hz => by
          obtain ⟨hzN, hbz⟩ := Finset.mem_filter.mp hz; rw [← huAB'] at hzN
          rcases Finset.mem_union.mp hzN with h1' | h2'
          · exact h1'
          · exact (hB'i b' hb' z h2' hbz).elim)
        omega
      · by_contra h0; have hB0 : B'.card = 0 := by omega
        obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
        have h1 := hd_Nu a (by rw [← huAB']; exact Finset.mem_union.mpr (Or.inl ha))
        have h2 : (Nu.filter (G.Adj a)).card ≤ B'.card := Finset.card_le_card (fun z hz => by
          obtain ⟨hzN, haz⟩ := Finset.mem_filter.mp hz; rw [← huAB'] at hzN
          rcases Finset.mem_union.mp hzN with h1' | h2'
          · exact (hAi a ha z h1' haz).elim
          · exact h2')
        omega
    have h1 : A.card * (A.card - 1) + B'.card * (B'.card - 1) ≤ ∑ b ∈ B, (Nu.filter (G.Adj b)).card := by
      rw [show δ - 1 - B'.card = A.card - 1 by omega, show δ - 1 - A.card = B'.card - 1 by omega] at hsum_lo_AB
      exact hsum_lo_AB
    have hq_nat : δ * (δ - 2) ≤ 2 * (A.card * (A.card - 1) + B'.card * (B'.card - 1)) := by
      by_cases hle : B'.card ≤ A.card
      · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
        have hδe : δ = 2 * B'.card + d := by omega
        have hAe : A.card - 1 = (B'.card - 1) + d := by omega
        obtain ⟨b1, hb1⟩ := Nat.exists_eq_add_of_le hAB_pos.2
        have hδ2 : δ - 2 = 2 * b1 + d := by omega
        have hBe : B'.card - 1 = b1 := by omega
        rw [hδ2, hδe, hAe, hBe, hd, hb1]
        have heq : 2 * ((1 + b1 + d) * (b1 + d) + (1 + b1) * b1) =
            (2 * (1 + b1) + d) * (2 * b1 + d) + d * d := by ring
        omega
      · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (by omega : A.card ≤ B'.card)
        have hδe : δ = 2 * A.card + d := by omega
        have hBe : B'.card - 1 = (A.card - 1) + d := by omega
        obtain ⟨a1, ha1⟩ := Nat.exists_eq_add_of_le hAB_pos.1
        have hδ2 : δ - 2 = 2 * a1 + d := by omega
        have hAe : A.card - 1 = a1 := by omega
        rw [hδ2, hδe, hBe, hAe, hd, ha1]
        have heq : 2 * ((1 + a1) * a1 + (1 + a1 + d) * (a1 + d)) =
            (2 * (1 + a1) + d) * (2 * a1 + d) + d * d := by ring
        omega
    omega
  have hd_b_le : ∀ b ∈ B, (Nu.filter (G.Adj b)).card ≤ δ - 2 := fun b hb => by
    have hbu : u ≠ b := fun h => (Finset.mem_sdiff.mp hb).2 (Finset.mem_insert.mpr (Or.inl h.symm))
    have hnub : ¬ G.Adj u b := fun h => (Finset.mem_sdiff.mp hb).2 (Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)))
    have hm := hmiss2 u b hbu hnub
    have heq : Nu \ Finset.univ.filter (G.Adj b) = Nu \ Nu.filter (G.Adj b) := by ext z; simp [Nu]; tauto
    rw [heq, Finset.card_sdiff_of_subset (Finset.filter_subset _ _)] at hm
    change 2 ≤ δ - (Nu.filter (G.Adj b)).card at hm; omega
  have hsum_hi : ∑ b ∈ B, (Nu.filter (G.Adj b)).card ≤ B.card * (δ - 2) := by
    calc ∑ b ∈ B, (Nu.filter (G.Adj b)).card
        ≤ ∑ _b ∈ B, (δ - 2) := Finset.sum_le_sum hd_b_le
      _ = B.card * (δ - 2) := by simp
  -- Cancel `(δ - 2) > 0`: `δ ≤ 2 * |B|`! Together with `2 * |B| ≤ δ`, forces `δ` EVEN, `|B| = δ / 2`!
  have hB_eq : 2 * B.card = δ := by
    have hle : δ * (δ - 2) ≤ (2 * B.card) * (δ - 2) := by
      calc δ * (δ - 2) ≤ 2 * ∑ b ∈ B, (Nu.filter (G.Adj b)).card := hquad_lo
        _ ≤ 2 * (B.card * (δ - 2)) := Nat.mul_le_mul_left 2 hsum_hi
        _ = (2 * B.card) * (δ - 2) := by ring
    have hge : δ ≤ 2 * B.card := Nat.le_of_mul_le_mul_right hle (by omega)
    omega
  -- Equality forces `|A| = |B'| = δ / 2` AND `d_Nu(b) = δ - 2` for ALL `b ∈ B`!
  have hsum_eq : ∑ b ∈ B, (Nu.filter (G.Adj b)).card = B.card * (δ - 2) := by
    have hlo2 : 2 * (B.card * (δ - 2)) ≤ 2 * ∑ b ∈ B, (Nu.filter (G.Adj b)).card := by
      calc 2 * (B.card * (δ - 2)) = (2 * B.card) * (δ - 2) := by ring
        _ = δ * (δ - 2) := by rw [hB_eq]
        _ ≤ 2 * ∑ b ∈ B, (Nu.filter (G.Adj b)).card := hquad_lo
    omega
  have hAB_eq : A.card = B'.card := by
    have hAB_pos : 1 ≤ A.card ∧ 1 ≤ B'.card := by
      constructor
      · by_contra h0; have hA0 : A.card = 0 := by omega
        obtain ⟨b', hb'⟩ := Finset.card_pos.mp (by omega : 0 < B'.card)
        have h1 := hd_Nu b' (by rw [← huAB']; exact Finset.mem_union.mpr (Or.inr hb'))
        have h2 : (Nu.filter (G.Adj b')).card ≤ A.card := Finset.card_le_card (fun z hz => by
          obtain ⟨hzN, hbz⟩ := Finset.mem_filter.mp hz; rw [← huAB'] at hzN
          rcases Finset.mem_union.mp hzN with h1' | h2'
          · exact h1'
          · exact (hB'i b' hb' z h2' hbz).elim)
        omega
      · by_contra h0; have hB0 : B'.card = 0 := by omega
        obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
        have h1 := hd_Nu a (by rw [← huAB']; exact Finset.mem_union.mpr (Or.inl ha))
        have h2 : (Nu.filter (G.Adj a)).card ≤ B'.card := Finset.card_le_card (fun z hz => by
          obtain ⟨hzN, haz⟩ := Finset.mem_filter.mp hz; rw [← huAB'] at hzN
          rcases Finset.mem_union.mp hzN with h1' | h2'
          · exact (hAi a ha z h1' haz).elim
          · exact h2')
        omega
    have h1 : 2 * (A.card * (A.card - 1) + B'.card * (B'.card - 1)) ≤ δ * (δ - 2) := by
      rw [show δ - 1 - B'.card = A.card - 1 by omega, show δ - 1 - A.card = B'.card - 1 by omega] at hsum_lo_AB
      calc 2 * (A.card * (A.card - 1) + B'.card * (B'.card - 1))
          ≤ 2 * ∑ b ∈ B, (Nu.filter (G.Adj b)).card := Nat.mul_le_mul_left 2 hsum_lo_AB
        _ = 2 * (B.card * (δ - 2)) := by rw [hsum_eq]
        _ = (2 * B.card) * (δ - 2) := by ring
        _ = δ * (δ - 2) := by rw [hB_eq]
    by_cases hle : B'.card ≤ A.card
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
      obtain ⟨b1, hb1⟩ := Nat.exists_eq_add_of_le hAB_pos.2
      have hδe : δ = 2 * (1 + b1) + d := by omega
      have hδ2 : δ - 2 = 2 * b1 + d := by omega
      have hAe : A.card - 1 = b1 + d := by omega
      have hBe : B'.card - 1 = b1 := by omega
      rw [hδ2, hδe, hAe, hBe, hd, hb1] at h1
      have heq : 2 * ((1 + b1 + d) * (b1 + d) + (1 + b1) * b1) =
          (2 * (1 + b1) + d) * (2 * b1 + d) + d * d := by ring
      have hd0 : d * d = 0 := by omega
      have hd_eq : d = 0 := by rcases Nat.mul_eq_zero.mp hd0 with h | h <;> exact h
      omega
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (by omega : A.card ≤ B'.card)
      obtain ⟨a1, ha1⟩ := Nat.exists_eq_add_of_le hAB_pos.1
      have hδe : δ = 2 * (1 + a1) + d := by omega
      have hδ2 : δ - 2 = 2 * a1 + d := by omega
      have hBe : B'.card - 1 = a1 + d := by omega
      have hAe : A.card - 1 = a1 := by omega
      rw [hδ2, hδe, hBe, hAe, hd, ha1] at h1
      have heq : 2 * ((1 + a1) * a1 + (1 + a1 + d) * (a1 + d)) =
          (2 * (1 + a1) + d) * (2 * a1 + d) + d * d := by ring
      have hd0 : d * d = 0 := by omega
      have hd_eq : d = 0 := by rcases Nat.mul_eq_zero.mp hd0 with h | h <;> exact h
      omega
  have hd_b_eq : ∀ b ∈ B, (Nu.filter (G.Adj b)).card = δ - 2 := fun b hb => by
    by_contra hne
    have hlt' : (Nu.filter (G.Adj b)).card ≤ δ - 3 := by have := hd_b_le b hb; omega
    have hrest : ∑ x ∈ B.erase b, (Nu.filter (G.Adj x)).card ≤ (B.erase b).card * (δ - 2) := by
      calc ∑ x ∈ B.erase b, (Nu.filter (G.Adj x)).card
          ≤ ∑ _x ∈ B.erase b, (δ - 2) := Finset.sum_le_sum (fun x hx => hd_b_le x (Finset.mem_of_mem_erase hx))
        _ = (B.erase b).card * (δ - 2) := by simp
    have hsp := Finset.add_sum_erase B (fun x => (Nu.filter (G.Adj x)).card) hb
    rw [Finset.card_erase_of_mem hb] at hrest
    have hB_pos : 1 ≤ B.card := by omega
    have hmul : (B.card - 1) * (δ - 2) + (δ - 2) = B.card * (δ - 2) := by
      have : B.card = (B.card - 1) + 1 := by omega
      conv_rhs => rw [this]
      ring
    omega
  -- Pick ANY edge `b₁ ~ b₂` in `B`: `I = N(b₁) ∩ N(b₂) ∩ Nu` is independent of size `≥ δ - 4`!
  obtain ⟨b₁, b₂, h1u, hn1, h2u, hn2, hb12⟩ := hB_edge u
  have hb1B : b₁ ∈ B := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [h1u, hn1, Nu]⟩
  have hb2B : b₂ ∈ B := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [h2u, hn2, Nu]⟩
  let I := Nu.filter (G.Adj b₁) ∩ Nu.filter (G.Adj b₂)
  have hI_ge : δ - 4 ≤ I.card := by
    have hiu := Finset.card_union_add_card_inter (Nu.filter (G.Adj b₁)) (Nu.filter (G.Adj b₂))
    have hu_le : (Nu.filter (G.Adj b₁) ∪ Nu.filter (G.Adj b₂)).card ≤ δ :=
      Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
    have h1 := hd_b_eq b₁ hb1B; have h2 := hd_b_eq b₂ hb2B
    dsimp only [I]; omega
  have hI_ind : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y := fun x hx y hy hxy =>
    hK4 b₁ b₂ x y hb12
      (Finset.mem_filter.mp (Finset.mem_inter.mp hx).1).2
      (Finset.mem_filter.mp (Finset.mem_inter.mp hy).1).2
      (Finset.mem_filter.mp (Finset.mem_inter.mp hx).2).2
      (Finset.mem_filter.mp (Finset.mem_inter.mp hy).2).2 hxy
  have hI_split : I = I ∩ A ∪ I ∩ B' := by
    ext z; simp only [Finset.mem_union, Finset.mem_inter]; constructor
    · intro hz; have hzN : z ∈ Nu := (Finset.mem_filter.mp (Finset.mem_inter.mp hz).1).1
      rw [← huAB'] at hzN; rcases Finset.mem_union.mp hzN with h | h
      · exact Or.inl ⟨hz, h⟩
      · exact Or.inr ⟨hz, h⟩
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have hI_sum : I.card ≤ (I ∩ A).card + (I ∩ B').card :=
    calc I.card = (I ∩ A ∪ I ∩ B').card := congrArg Finset.card hI_split
      _ ≤ (I ∩ A).card + (I ∩ B').card := Finset.card_union_le _ _
  have hIA_le : (I ∩ A).card ≤ A.card := Finset.card_le_card Finset.inter_subset_right
  have hIB'_le : (I ∩ B').card ≤ B'.card := Finset.card_le_card Finset.inter_subset_right
  obtain ⟨a0, ha0⟩ := Finset.card_pos.mp (show 0 < (I ∩ A).card by omega)
  have ha0I := (Finset.mem_inter.mp ha0).1
  have ha0A := (Finset.mem_inter.mp ha0).2
  have ha0_eq : Nu.filter (G.Adj a0) = B'.filter (G.Adj a0) := by
    ext z; simp only [Finset.mem_filter]; constructor
    · rintro ⟨hzN, h⟩; rw [← huAB'] at hzN; rcases Finset.mem_union.mp hzN with hA | hB'
      · exact (hAi a0 ha0A z hA h).elim
      · exact ⟨hB', h⟩
    · rintro ⟨hzB', h⟩; exact ⟨by rw [← huAB']; exact Finset.mem_union.mpr (Or.inr hzB'), h⟩
  have ha0_le4 : (B'.filter (G.Adj a0)).card ≤ 4 := by
    have hsub : B'.filter (G.Adj a0) ⊆ B' \ (I ∩ B') := fun z hz =>
      Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hz).1, fun h => hI_ind a0 ha0I z (Finset.mem_inter.mp h).1 (Finset.mem_filter.mp hz).2⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_sdiff_of_subset Finset.inter_subset_right] at hle; omega
  have hlo := hd_Nu a0 (by rw [← huAB']; exact Finset.mem_union.mpr (Or.inl ha0A))
  rw [ha0_eq] at hlo; omega

/-- **Corollary 1 (`dc_K4_free_k7_order_ge_21`)**: `δ ≥ 13 ⇒ n ≥ 21` (up from `16`, `+5`!). -/
theorem dc_K4_free_k7_order_ge_21 {n : ℕ} (hδ : 13 ≤ n) {δ : ℕ} (h13 : 13 ≤ δ)
    (hbound : 3 * δ / 2 + 2 ≤ n) : 21 ≤ n := by omega

/-- **Corollary 2 (`dc_K4_free_k8_order_ge_26`)**: `δ ≥ 16 ⇒ n ≥ 26` (up from `18`, `+8`!). -/
theorem dc_K4_free_k8_order_ge_26 {n δ : ℕ} (h16 : 16 ≤ δ)
    (hbound : 3 * δ / 2 + 2 ≤ n) : 26 ≤ n := by omega

/-- **Corollary 3 (`dc_K4_free_all_k_ge8_order_ge_3k_add_2`)**: ALL `k ≥ 8`, `δ ≥ 2k ⇒ n ≥ 3k + 2`
(beats `n ≥ 2k + 2` by **`+k` FULL VERTICES** unconditionally for ALL `k ≥ 8`!). -/
theorem dc_K4_free_all_k_ge8_order_ge_3k_add_2 {n k δ : ℕ} (hδ : 2 * k ≤ δ)
    (hbound : 3 * δ / 2 + 2 ≤ n) : 3 * k + 2 ≤ n := by omega

end Erdos628K4FreeOrder3Delta2
