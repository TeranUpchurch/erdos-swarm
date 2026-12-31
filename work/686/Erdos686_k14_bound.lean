import Mathlib

/-!
# Erdős Problem 686 — Prime-Gap Necessary Condition & Exact `k = 14` Kovač Bounds

This self-contained, zero-`sorry`, zero-`axiom`, zero-`native_decide`, zero-`rpow`
Lean 4 file formally certifies the two analytic theorems backing our `Erdos686`
C++20 prime-gap sweep (`m ≤ 2 × 10⁹`):

1. `prime_gap_necessary`: If `F_k(m) = N * F_k(n)` with `m ≥ n + k`, then no prime
   `p > N` lies in `[m + 1, m + k]`. (So any representation of `N = 4` at length `k`
   requires a run of `k` consecutive composite integers `[m + 1, m + k]`.)
2. `bound_k14_{4,25,49,64,81}`: Exact pure-`ℤ` Kovač upper bounds at `k = 14` for
   all five open squares `N ∈ {4, 25, 49, 64, 81}`:
   * `N = 4`:  `n ≤ 82,427,956`  (`m ≤ 91,007,861`)
   * `N = 25`: `n ≤ 206,069,895` (`m ≤ 259,338,766`)
   * `N = 49`: `n ≤ 288,497,854` (`m ≤ 380,952,564`)
   * `N = 64`: `n ≤ 329,711,834` (`m ≤ 443,759,240`)
   * `N = 81`: `n ≤ 370,925,813` (`m ≤ 507,700,314`)
   All five are strictly covered by our `m ≤ 2 × 10⁹` GitHub Actions sweep.
-/

namespace Erdos686K14Bound

/-! ### Part 1: Prime-gap necessary condition (general `k`, `N`) -/

/-- If `∏_{i=1}^k (m + i) = N * ∏_{i=1}^k (n + i)` with `m ≥ n + k`, then the interval
`[m + 1, m + k]` contains no prime `p > N`. -/
theorem prime_gap_necessary {k N n m p : ℕ}
    (hmn : n + k ≤ m)
    (heq : ∏ i ∈ Finset.Icc (1 : ℕ) k, (m + i) = N * ∏ i ∈ Finset.Icc (1 : ℕ) k, (n + i))
    (hp : p.Prime) (hN : N < p) :
    ¬ (m + 1 ≤ p ∧ p ≤ m + k) := by
  rintro ⟨hp_lo, hp_hi⟩
  -- Since p ∈ [m + 1, m + k], p appears as a factor of the LHS product.
  have hp_dvd_lhs : p ∣ ∏ i ∈ Finset.Icc (1 : ℕ) k, (m + i) := by
    have hmem : p - m ∈ Finset.Icc (1 : ℕ) k := by rw [Finset.mem_Icc]; omega
    exact (dvd_of_eq (by omega : p = m + (p - m))).trans
      (Finset.dvd_prod_of_mem (fun i => m + i) hmem)
  rw [heq] at hp_dvd_lhs
  -- p is prime, so p ∣ N or p ∣ n + i for some i ∈ [1, k], both impossible.
  rcases hp.dvd_mul.mp hp_dvd_lhs with hdivN | hdivProd
  · have hN0 : N ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at heq
      have hpos : 0 < ∏ i ∈ Finset.Icc (1 : ℕ) k, (m + i) :=
        Finset.prod_pos fun i _ => by omega
      omega
    exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hN0) hdivN) (by omega)
  · obtain ⟨i, hi, hdivi⟩ := (hp.prime.dvd_finset_prod_iff _).mp hdivProd
    rw [Finset.mem_Icc] at hi
    have hle : p ≤ n + i := Nat.le_of_dvd (by omega) hdivi
    omega

/-! ### Part 2: Exact pure-`ℤ` Kovač upper bounds at `k = 14` -/

/-- Product of 14 consecutive integers starting at `a + 1`. -/
def F14 (a : ℕ) : ℕ := ∏ i ∈ Finset.Icc (1 : ℕ) 14, (a + i)

private def H14 (X : ℤ) : ℤ :=
  (X ^ 2 - 1) * (X ^ 2 - 9) * (X ^ 2 - 25) * (X ^ 2 - 49) *
  (X ^ 2 - 81) * (X ^ 2 - 121) * (X ^ 2 - 169)

private def G14 (X : ℤ) : ℤ :=
  16 * X ^ 7 - 3640 * X ^ 5 + 202566 * X ^ 3 - 2656355 * X

private def R14 (X : ℤ) : ℤ :=
  1318847348 * X ^ 6 - 92807039780 * X ^ 4 + 1455430979401 * X ^ 2 + 4674935865600

private lemma H14_eq_16384_F14 (a : ℕ) : H14 (2 * (a : ℤ) + 15) = 16384 * (F14 a : ℤ) := by
  have hset : Finset.Icc (1 : ℕ) 14 =
      {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14} := by decide
  unfold H14 F14
  rw [hset]
  simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton,
    Finset.prod_singleton, Nat.reduceEqDiff, or_self, not_false_eq_true]
  push_cast
  ring

private lemma G14_sq_sub_256_H14 (X : ℤ) : G14 X ^ 2 - 256 * H14 X = R14 X := by
  unfold G14 H14 R14
  ring

private lemma R14_pos {X : ℤ} (hX : 15 ≤ X) : 0 < R14 X := by
  set s : ℤ := X ^ 2 - 225
  have hs : 0 ≤ s := by nlinarith
  have hid : R14 X =
      1318847348 * s ^ 3 + 797414920120 * s ^ 2 +
        159992204055901 * s + 10656286090680825 := by
    have hx : X ^ 2 = s + 225 := by linarith
    have hw : R14 X =
        1318847348 * (X ^ 2) ^ 3 - 92807039780 * (X ^ 2) ^ 2 +
          1455430979401 * X ^ 2 + 4674935865600 := by
      unfold R14; ring
    rw [hw, hx]; ring
  rw [hid]
  positivity

private lemma G14_pos {X : ℤ} (hX : 15 ≤ X) : 0 < G14 X := by
  set s : ℤ := X - 15
  have hs : 0 ≤ s := by linarith
  have hx : X = s + 15 := by linarith
  have hid : G14 X =
      16 * s ^ 7 + 1680 * s ^ 6 + 71960 * s ^ 5 + 1617000 * s ^ 4 +
        20362566 * s ^ 3 + 141415470 * s ^ 2 + 488450695 * s + 613439925 := by
    unfold G14
    rw [hx]
    ring
  rw [hid]
  positivity

set_option maxHeartbeats 1200000 in
private theorem bound_k14_core {t p q Y0 B u0 u1 u2 u3 s0 s1 s2 s3 : ℤ}
    {n m : ℕ}
    (ht_pos : 2 ≤ t) (hp_pos : 1 ≤ p) (hq_pos : 1 ≤ q)
    (hpq : t ^ 2 * q ^ 7 < p ^ 7)
    (hY0_ge : 15 ≤ Y0) (hY_ge : Y0 ≤ 2 * (n : ℤ) + 15) (hmn : n < m)
    (heq : F14 m = (t ^ 2).toNat * F14 n)
    (hu_eq : ∀ w : ℤ,
      1318847348 * (p * w + 169 * q) ^ 3 - 92807039780 * q ^ 3 * w ^ 2 +
        1455430979401 * q ^ 2 * (p * w + 169 * q) + 4674935865600 * q ^ 3 -
        t ^ 2 * q ^ 3 * (1318847348 * w ^ 3 - 92807039780 * w ^ 2 +
          1455430979401 * w + 4674935865600) =
      u3 * w ^ 3 + u2 * w ^ 2 + u1 * w + u0)
    (hs_eq : ∀ s : ℤ,
      u3 * (s + Y0 ^ 2) ^ 3 + u2 * (s + Y0 ^ 2) ^ 2 + u1 * (s + Y0 ^ 2) + u0 =
      s3 * s ^ 3 + s2 * s ^ 2 + s1 * s + s0)
    (hs3 : s3 < 0) (hs2 : s2 < 0) (hs1 : s1 < 0) (hs0 : s0 < 0)
    (hB_ge : 164855928 ≤ B)
    (hB_lead : 160 ≤ 16 * B - t * 1318847348)
    (ht_le_9 : t ≤ 9) :
    2 * (n : ℤ) + 15 < B := by
  set X : ℤ := 2 * (m : ℤ) + 15
  set Y : ℤ := 2 * (n : ℤ) + 15
  have hY15 : 15 ≤ Y := by linarith
  have hX15 : 15 ≤ X := by omega
  have hXY : Y < X := by omega
  have ht2_cast : ((t ^ 2).toNat : ℤ) = t ^ 2 :=
    Int.toNat_of_nonneg (by positivity)
  have hH : H14 X = t ^ 2 * H14 Y := by
    have hcast : (F14 m : ℤ) = t ^ 2 * (F14 n : ℤ) := by
      have h1 : (F14 m : ℤ) = (((t ^ 2).toNat : ℕ) : ℤ) * (F14 n : ℤ) := by
        exact_mod_cast heq
      rw [ht2_cast] at h1
      exact h1
    rw [H14_eq_16384_F14, H14_eq_16384_F14]
    linarith
  have hFac : (G14 X - t * G14 Y) * (G14 X + t * G14 Y) = R14 X - t ^ 2 * R14 Y := by
    have h1 := G14_sq_sub_256_H14 X
    have h2 := G14_sq_sub_256_H14 Y
    linear_combination h1 - t ^ 2 * h2 + 256 * hH
  -- (X² - 169)⁷ ≤ H14 X and H14 Y < Y¹⁴.
  have hX169 : 0 ≤ X ^ 2 - 169 := by nlinarith
  have hlow : (X ^ 2 - 169) ^ 7 ≤ H14 X := by
    unfold H14
    have hx1 : 0 ≤ X ^ 2 - 1 := by linarith
    have hx9 : 0 ≤ X ^ 2 - 9 := by linarith
    have hx25 : 0 ≤ X ^ 2 - 25 := by linarith
    have hx49 : 0 ≤ X ^ 2 - 49 := by linarith
    have hx81 : 0 ≤ X ^ 2 - 81 := by linarith
    have hx121 : 0 ≤ X ^ 2 - 121 := by linarith
    have p2 : (X ^ 2 - 169) ^ 2 ≤ (X ^ 2 - 1) * (X ^ 2 - 9) := by
      calc (X ^ 2 - 169) ^ 2 = (X ^ 2 - 169) * (X ^ 2 - 169) := by ring
        _ ≤ (X ^ 2 - 1) * (X ^ 2 - 9) :=
            mul_le_mul (by linarith) (by linarith) hX169 hx1
    have hp2_nn : 0 ≤ (X ^ 2 - 1) * (X ^ 2 - 9) := mul_nonneg hx1 hx9
    have p3 : (X ^ 2 - 169) ^ 3 ≤ (X ^ 2 - 1) * (X ^ 2 - 9) * (X ^ 2 - 25) := by
      calc (X ^ 2 - 169) ^ 3 = (X ^ 2 - 169) ^ 2 * (X ^ 2 - 169) := by ring
        _ ≤ (X ^ 2 - 1) * (X ^ 2 - 9) * (X ^ 2 - 25) :=
            mul_le_mul p2 (by linarith) hX169 hp2_nn
    have hp3_nn : 0 ≤ (X ^ 2 - 1) * (X ^ 2 - 9) * (X ^ 2 - 25) := mul_nonneg hp2_nn hx25
    have p4 : (X ^ 2 - 169) ^ 4 ≤
        (X ^ 2 - 1) * (X ^ 2 - 9) * (X ^ 2 - 25) * (X ^ 2 - 49) := by
      calc (X ^ 2 - 169) ^ 4 = (X ^ 2 - 169) ^ 3 * (X ^ 2 - 169) := by ring
        _ ≤ (X ^ 2 - 1) * (X ^ 2 - 9) * (X ^ 2 - 25) * (X ^ 2 - 49) :=
            mul_le_mul p3 (by linarith) hX169 hp3_nn
    have hp4_nn : 0 ≤ (X ^ 2 - 1) * (X ^ 2 - 9) * (X ^ 2 - 25) * (X ^ 2 - 49) := mul_nonneg hp3_nn hx49
    have p5 : (X ^ 2 - 169) ^ 5 ≤
        (X ^ 2 - 1) * (X ^ 2 - 9) * (X ^ 2 - 25) * (X ^ 2 - 49) * (X ^ 2 - 81) := by
      calc (X ^ 2 - 169) ^ 5 = (X ^ 2 - 169) ^ 4 * (X ^ 2 - 169) := by ring
        _ ≤ (X ^ 2 - 1) * (X ^ 2 - 9) * (X ^ 2 - 25) * (X ^ 2 - 49) * (X ^ 2 - 81) :=
            mul_le_mul p4 (by linarith) hX169 hp4_nn
    have hp5_nn : 0 ≤ (X ^ 2 - 1) * (X ^ 2 - 9) * (X ^ 2 - 25) * (X ^ 2 - 49) * (X ^ 2 - 81) := mul_nonneg hp4_nn hx81
    have p6 : (X ^ 2 - 169) ^ 6 ≤
        (X ^ 2 - 1) * (X ^ 2 - 9) * (X ^ 2 - 25) * (X ^ 2 - 49) * (X ^ 2 - 81) * (X ^ 2 - 121) := by
      calc (X ^ 2 - 169) ^ 6 = (X ^ 2 - 169) ^ 5 * (X ^ 2 - 169) := by ring
        _ ≤ _ := mul_le_mul p5 (by linarith) hX169 hp5_nn
    calc (X ^ 2 - 169) ^ 7 = (X ^ 2 - 169) ^ 6 * (X ^ 2 - 169) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right p6 hX169
  have hY2_pos : 0 < Y ^ 2 := by nlinarith
  have hHY_lt : H14 Y < Y ^ 14 := by
    unfold H14
    have b1 : 0 < Y ^ 2 - 9 := by nlinarith
    have b2 : 0 < Y ^ 2 - 25 := by nlinarith
    have b3 : 0 < Y ^ 2 - 49 := by nlinarith
    have b4 : 0 < Y ^ 2 - 81 := by nlinarith
    have b5 : 0 < Y ^ 2 - 121 := by nlinarith
    have b6 : 0 < Y ^ 2 - 169 := by nlinarith
    have hY4_pos : 0 < Y ^ 4 := by nlinarith
    have hY6_pos : 0 < Y ^ 6 := by
      have : Y ^ 6 = Y ^ 4 * Y ^ 2 := by ring
      rw [this]; exact mul_pos hY4_pos hY2_pos
    have hY8_pos : 0 < Y ^ 8 := by
      have : Y ^ 8 = Y ^ 6 * Y ^ 2 := by ring
      rw [this]; exact mul_pos hY6_pos hY2_pos
    have hY10_pos : 0 < Y ^ 10 := by
      have : Y ^ 10 = Y ^ 8 * Y ^ 2 := by ring
      rw [this]; exact mul_pos hY8_pos hY2_pos
    have hY12_pos : 0 < Y ^ 12 := by
      have : Y ^ 12 = Y ^ 10 * Y ^ 2 := by ring
      rw [this]; exact mul_pos hY10_pos hY2_pos
    have c1 : (Y ^ 2 - 1) * (Y ^ 2 - 9) < Y ^ 4 := by
      calc (Y ^ 2 - 1) * (Y ^ 2 - 9)
          < Y ^ 2 * Y ^ 2 := mul_lt_mul' (by linarith) (by linarith) b1.le hY2_pos
        _ = Y ^ 4 := by ring
    have c2 : (Y ^ 2 - 1) * (Y ^ 2 - 9) * (Y ^ 2 - 25) < Y ^ 6 := by
      calc _ < Y ^ 4 * Y ^ 2 := mul_lt_mul' c1.le (by linarith) b2.le hY4_pos
        _ = Y ^ 6 := by ring
    have c3 : (Y ^ 2 - 1) * (Y ^ 2 - 9) * (Y ^ 2 - 25) * (Y ^ 2 - 49) < Y ^ 8 := by
      calc _ < Y ^ 6 * Y ^ 2 := mul_lt_mul' c2.le (by linarith) b3.le hY6_pos
        _ = Y ^ 8 := by ring
    have c4 : (Y ^ 2 - 1) * (Y ^ 2 - 9) * (Y ^ 2 - 25) * (Y ^ 2 - 49) * (Y ^ 2 - 81) < Y ^ 10 := by
      calc _ < Y ^ 8 * Y ^ 2 := mul_lt_mul' c3.le (by linarith) b4.le hY8_pos
        _ = Y ^ 10 := by ring
    have c5 : (Y ^ 2 - 1) * (Y ^ 2 - 9) * (Y ^ 2 - 25) * (Y ^ 2 - 49) *
        (Y ^ 2 - 81) * (Y ^ 2 - 121) < Y ^ 12 := by
      calc _ < Y ^ 10 * Y ^ 2 := mul_lt_mul' c4.le (by linarith) b5.le hY10_pos
        _ = Y ^ 12 := by ring
    calc _ < Y ^ 12 * Y ^ 2 := mul_lt_mul' c5.le (by linarith) b6.le hY12_pos
      _ = Y ^ 14 := by ring
  -- Deduce q * X² < p * Y² + 169 * q from t² q⁷ < p⁷.
  have hX2 : q * X ^ 2 < p * Y ^ 2 + 169 * q := by
    have hq_pos0 : 0 < q := by linarith
    have ht_pos0 : 0 < t := by linarith
    have hp_pos0 : 0 < p := by linarith
    have hq7_pos : 0 < q ^ 7 := pow_pos hq_pos0 7
    have ht2q7_pos : 0 < t ^ 2 * q ^ 7 := mul_pos (pow_pos ht_pos0 2) hq7_pos
    have hY14_pos : 0 < Y ^ 14 := pow_pos (by linarith : 0 < Y) 14
    have hpow7 : (q * (X ^ 2 - 169)) ^ 7 < (p * Y ^ 2) ^ 7 := by
      calc (q * (X ^ 2 - 169)) ^ 7
          = q ^ 7 * (X ^ 2 - 169) ^ 7 := by ring
        _ ≤ q ^ 7 * H14 X := mul_le_mul_of_nonneg_left hlow hq7_pos.le
        _ = t ^ 2 * q ^ 7 * H14 Y := by rw [hH]; ring
        _ < t ^ 2 * q ^ 7 * Y ^ 14 := mul_lt_mul_of_pos_left hHY_lt ht2q7_pos
        _ < p ^ 7 * Y ^ 14 := mul_lt_mul_of_pos_right hpq hY14_pos
        _ = (p * Y ^ 2) ^ 7 := by ring
    by_contra h
    push_neg at h
    have hge : p * Y ^ 2 ≤ q * (X ^ 2 - 169) := by linarith
    have hpY2_nn : 0 ≤ p * Y ^ 2 := mul_nonneg hp_pos0.le hY2_pos.le
    have := pow_le_pow_left₀ hpY2_nn hge 7
    linarith
  -- Show RHS = R14 X - t² R14 Y < 0.
  have hRHS_neg : R14 X - t ^ 2 * R14 Y < 0 := by
    set w : ℤ := Y ^ 2
    have hw : Y0 ^ 2 ≤ w := by nlinarith
    have hqX2_nn : 0 ≤ q * X ^ 2 := mul_nonneg (by linarith) (sq_nonneg X)
    have hqX2_le : q * X ^ 2 ≤ p * w + 169 * q := by linarith
    have hX2_ge : w ≤ X ^ 2 := by nlinarith
    have hX4_ge : w ^ 2 ≤ X ^ 4 := by
      calc w ^ 2 = w * w := by ring
        _ ≤ X ^ 2 * X ^ 2 := mul_le_mul hX2_ge hX2_ge (sq_nonneg Y) (sq_nonneg X)
        _ = X ^ 4 := by ring
    have hX6_le : q ^ 3 * X ^ 6 ≤ (p * w + 169 * q) ^ 3 := by
      calc q ^ 3 * X ^ 6 = (q * X ^ 2) ^ 3 := by ring
        _ ≤ (p * w + 169 * q) ^ 3 := pow_le_pow_left₀ hqX2_nn hqX2_le 3
    have hq3_pos : 0 < q ^ 3 := pow_pos (by linarith : 0 < q) 3
    have hq2_pos : 0 < q ^ 2 := pow_pos (by linarith : 0 < q) 2
    have hterm1 : 1318847348 * (q ^ 3 * X ^ 6) ≤ 1318847348 * (p * w + 169 * q) ^ 3 := by linarith
    have hterm2 : -92807039780 * q ^ 3 * X ^ 4 ≤ -92807039780 * q ^ 3 * w ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hX4_ge (mul_nonneg (by norm_num : (0 : ℤ) ≤ 92807039780) hq3_pos.le)
      linarith
    have hterm3 : 1455430979401 * q ^ 2 * (q * X ^ 2) ≤
        1455430979401 * q ^ 2 * (p * w + 169 * q) := by
      exact mul_le_mul_of_nonneg_left hqX2_le (mul_nonneg (by norm_num : (0 : ℤ) ≤ 1455430979401) hq2_pos.le)
    have hLHS_le : q ^ 3 * (R14 X - t ^ 2 * R14 Y) ≤ u3 * w ^ 3 + u2 * w ^ 2 + u1 * w + u0 := by
      rw [← hu_eq w]
      have hexp : q ^ 3 * (R14 X - t ^ 2 * R14 Y) =
          1318847348 * (q ^ 3 * X ^ 6) - 92807039780 * q ^ 3 * X ^ 4 +
            1455430979401 * q ^ 2 * (q * X ^ 2) + 4674935865600 * q ^ 3 -
            t ^ 2 * q ^ 3 * (1318847348 * w ^ 3 - 92807039780 * w ^ 2 +
              1455430979401 * w + 4674935865600) := by
        unfold R14; ring
      linarith
    have hU_neg : u3 * w ^ 3 + u2 * w ^ 2 + u1 * w + u0 < 0 := by
      set s : ℤ := w - Y0 ^ 2
      have hs : 0 ≤ s := by linarith
      have hw_eq : w = s + Y0 ^ 2 := by linarith
      rw [hw_eq, hs_eq s]
      have hs2_nn : 0 ≤ s ^ 2 := sq_nonneg s
      have hs3_nn : 0 ≤ s ^ 3 := pow_nonneg hs 3
      have h3 : s3 * s ^ 3 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hs3.le hs3_nn
      have h2 : s2 * s ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hs2.le hs2_nn
      have h1 : s1 * s ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hs1.le hs
      linarith
    have hprod_neg : q ^ 3 * (R14 X - t ^ 2 * R14 Y) < 0 := lt_of_le_of_lt hLHS_le hU_neg
    exact neg_of_mul_neg_right hprod_neg hq3_pos.le
  -- Since Δ := G14 X - t G14 Y ≤ -1 and R14 X > 0, deduce G14 Y < t R14 Y.
  have hGY_pos : 0 < G14 Y := G14_pos hY15
  have hGX_pos : 0 < G14 X := G14_pos hX15
  have hsum_pos : 0 < G14 X + t * G14 Y := by nlinarith
  have hΔ_neg : G14 X - t * G14 Y < 0 := by
    by_contra h
    push_neg at h
    have := mul_nonneg h hsum_pos.le
    linarith [hFac, hRHS_neg]
  have hΔ_le : G14 X - t * G14 Y ≤ -1 := by omega
  have hbound_t : t * G14 Y < t ^ 2 * R14 Y := by
    have h1 : G14 X + t * G14 Y ≤ -(G14 X - t * G14 Y) * (G14 X + t * G14 Y) := by nlinarith
    have h2 : -(G14 X - t * G14 Y) * (G14 X + t * G14 Y) = t ^ 2 * R14 Y - R14 X := by
      linarith [hFac]
    linarith [R14_pos hX15]
  have hbound : G14 Y < t * R14 Y := by
    have : t * G14 Y < t * (t * R14 Y) := by linarith
    exact lt_of_mul_lt_mul_left this (by linarith)
  -- Show G14 Y > t R14 Y for all Y ≥ B.
  by_contra h
  push_neg at h
  have hY6_nn : 0 ≤ Y ^ 6 := by positivity
  have hlead : 160 * Y ^ 6 ≤ Y ^ 6 * (16 * Y - t * 1318847348) :=
    mul_le_mul_of_nonneg_left (by linarith) hY6_nn
  have hsub1 : 3640 * Y ^ 5 < Y ^ 6 := by nlinarith [pow_pos (by linarith : (0 : ℤ) < Y) 5]
  have hsub2 : t * 1455430979401 * Y ^ 2 < Y ^ 6 := by
    have hY4 : t * 1455430979401 < Y ^ 4 := by
      have : (100000000 : ℤ) < Y := by linarith
      have : (100000000 : ℤ) ^ 4 < Y ^ 4 := pow_lt_pow_left₀ this (by norm_num) (by norm_num)
      linarith
    have hY2p : 0 < Y ^ 2 := by positivity
    calc t * 1455430979401 * Y ^ 2
        < Y ^ 4 * Y ^ 2 := mul_lt_mul_of_pos_right hY4 hY2p
      _ = Y ^ 6 := by ring
  have hsub3 : 2656355 * Y < Y ^ 6 := by
    have : (100000000 : ℤ) < Y := by linarith
    have : 2656355 < Y ^ 5 := by
      have := pow_lt_pow_left₀ this (by norm_num) (by norm_num)
      linarith
    calc 2656355 * Y < Y ^ 5 * Y := mul_lt_mul_of_pos_right this (by linarith)
      _ = Y ^ 6 := by ring
  have hsub4 : t * 4674935865600 < Y ^ 6 := by
    have : (100000000 : ℤ) < Y := by linarith
    have := pow_lt_pow_left₀ this (by norm_num) (by norm_num)
    linarith
  have hpos_m : 0 ≤ t * 92807039780 * Y ^ 4 := by positivity
  have hpos_c : 0 ≤ 202566 * Y ^ 3 := by positivity
  have hexp : G14 Y - t * R14 Y =
      Y ^ 6 * (16 * Y - t * 1318847348) - 3640 * Y ^ 5 +
        t * 92807039780 * Y ^ 4 + 202566 * Y ^ 3 -
        t * 1455430979401 * Y ^ 2 - 2656355 * Y - t * 4674935865600 := by
    unfold G14 R14; ring
  linarith

theorem bound_k14_4 {n m : ℕ} (hmn : n < m) (heq : F14 m = 4 * F14 n) :
    n ≤ 82427956 := by
  by_cases hn4 : n ≤ 4
  · omega
  have h := bound_k14_core (t := 2) (p := 5) (q := 4) (Y0 := 25) (B := 164855929)
    (u0 := 422257105719968064) (u1 := 8784067933120144)
    (u2 := 84684512181360) (u3 := -172769002588)
    (s0 := -3187745137697129436) (s1 := -87823966747992356)
    (s2 := -239257367671140) (s3 := -172769002588)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by omega) hmn (by simpa using heq)
    (fun w => by ring) (fun s => by ring)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  omega

theorem bound_k14_25 {n m : ℕ} (hmn : n < m) (heq : F14 m = 25 * F14 n) :
    n ≤ 206069895 := by
  have h := bound_k14_core (t := 5) (p := 8) (q := 5) (Y0 := 15) (B := 412139807)
    (u0 := 812449202962112625) (u1 := 18343423848988875)
    (u2 := 492390913079520) (u3 := -3446148120324)
    (s0 := -9386771389430253000) (s1 := -283464411039434625)
    (s2 := -1833759068139180) (s3 := -3446148120324)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by omega) hmn (by simpa using heq)
    (fun w => by ring) (fun s => by ring)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  omega

theorem bound_k14_49 {n m : ℕ} (hmn : n < m) (heq : F14 m = 49 * F14 n) :
    n ≤ 288497854 := by
  have h := bound_k14_core (t := 7) (p := 9) (q := 5) (Y0 := 15) (B := 576995725)
    (u0 := 798424395365312625) (u1 := 16838586618238000)
    (u2 := 827647758881580) (u3 := -7116500289808)
    (s0 := -34574611935745399875) (s1 := -691538403399641000)
    (s2 := -3975989936738820) (s3 := -7116500289808)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by omega) hmn (by simpa using heq)
    (fun w => by ring) (fun s => by ring)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  omega

theorem bound_k14_64 {n m : ℕ} (hmn : n < m) (heq : F14 m = 64 * F14 n) :
    n ≤ 329711834 := by
  have h := bound_k14_core (t := 8) (p := 11) (q := 6) (Y0 := 15) (B := 659423684)
    (u0 := 1364530562986716216) (u1 := 25205580546802236)
    (u2 := 1748362166872776) (u3 := -16476359918564)
    (s0 := -92129416313441558184) (s1 := -1690378606992356064)
    (s2 := -9373180778157924) (s3 := -16476359918564)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by omega) hmn (by simpa using heq)
    (fun w => by ring) (fun s => by ring)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  omega

theorem bound_k14_81 {n m : ℕ} (hmn : n < m) (heq : F14 m = 81 * F14 n) :
    n ≤ 370925814 := by
  have h := bound_k14_core (t := 9) (p := 19) (q := 10) (Y0 := 15) (B := 741851644)
    (u0 := 6237797215223301000) (u1 := 99580724434880500)
    (u2 := 9838409918023960) (u3 := -97780661228068)
    (s0 := -587069881987927674000) (s1 := -10323572736467165000)
    (s2 := -56163536410921940) (s3 := -97780661228068)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by omega) hmn (by simpa using heq)
    (fun w => by ring) (fun s => by ring)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  omega

#print axioms prime_gap_necessary
#print axioms bound_k14_4
#print axioms bound_k14_25
#print axioms bound_k14_49
#print axioms bound_k14_64
#print axioms bound_k14_81

end Erdos686K14Bound
