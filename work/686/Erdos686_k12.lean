import Mathlib

/-!
# Erdős Problem 686 — Impossibility at `k = 12` for `N ∈ {4, 25, 49, 64, 81}`

Self-contained, zero-`sorry`, zero-`axiom`, zero-`native_decide`, zero-`rpow` Lean 4 proof
that none of the five squares `N = t²` with `t ∈ {2, 5, 7, 8, 9}`
(i.e. `N ∈ {4, 25, 49, 64, 81}`) can be written as
$$
  N = \frac{\prod_{i=1}^{12} (m + i)}{\prod_{i=1}^{12} (n + i)}
$$
for integers `n : ℕ` and `m ≥ n + 12`. (The cases `N = 49, 64, 81` at `k = 12` extend
IRAMBONA's Oct 2026 proof for `N = 4, 25`.)

1. `bound_k12_core`: pure-`ℤ` Kovač identity `G₁₂(X)² - H₁₂(X) = 5184 · (429 X⁴ - 14274 X² + 94501)`
   with `G₁₂(X) = X⁶ - 143 X⁴ + 4147 X² - 24453` yields `(2n + 13)² < 2223936 t + 144`:
   * `t = 2 (N = 4)`:  `n ≤ 1,048`  (2 chunks)
   * `t = 5 (N = 25)`: `n ≤ 1,660`  (3 chunks)
   * `t = 7 (N = 49)`: `n ≤ 1,966`  (3 chunks)
   * `t = 8 (N = 64)`: `n ≤ 2,102`  (3 chunks)
   * `t = 9 (N = 81)`: `n ≤ 2,230`  (3 chunks)
2. `sweep12` + `sweep12_sound`: cached-product monotonic two-pointer bracket sweep verified
   across 14 total chunks (`max_fuel = 1966`).
-/

namespace Erdos686K12

/-- Product of 12 consecutive integers starting at `a + 1`. -/
def F12 (a : ℕ) : ℕ :=
  (a + 1) * (a + 2) * (a + 3) * (a + 4) * (a + 5) * (a + 6) *
  (a + 7) * (a + 8) * (a + 9) * (a + 10) * (a + 11) * (a + 12)

lemma prod_Icc_twelve (a : ℕ) : ∏ i ∈ Finset.Icc (1 : ℕ) 12, (a + i) = F12 a := by
  have hset : Finset.Icc (1 : ℕ) 12 = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12} := by decide
  rw [hset]
  simp [F12]
  ring

lemma F12_succ_eq_div (a : ℕ) : F12 (a + 1) = F12 a * (a + 13) / (a + 1) := by
  have hmul : F12 (a + 1) * (a + 1) = F12 a * (a + 13) := by unfold F12; ring
  rw [← hmul, Nat.mul_div_cancel _ (by omega)]

lemma F12_lt_succ (a : ℕ) : F12 a < F12 (a + 1) := by
  unfold F12
  have h1 : a + 1 < a + 1 + 1 := by omega
  have h2 : a + 2 < a + 1 + 2 := by omega
  have h3 : a + 3 < a + 1 + 3 := by omega
  have h4 : a + 4 < a + 1 + 4 := by omega
  have h5 : a + 5 < a + 1 + 5 := by omega
  have h6 : a + 6 < a + 1 + 6 := by omega
  have h7 : a + 7 < a + 1 + 7 := by omega
  have h8 : a + 8 < a + 1 + 8 := by omega
  have h9 : a + 9 < a + 1 + 9 := by omega
  have h10 : a + 10 < a + 1 + 10 := by omega
  have h11 : a + 11 < a + 1 + 11 := by omega
  have h12 : a + 12 < a + 1 + 12 := by omega
  have p2 := Nat.mul_lt_mul_of_lt_of_lt h1 h2
  have p3 := Nat.mul_lt_mul_of_lt_of_lt p2 h3
  have p4 := Nat.mul_lt_mul_of_lt_of_lt p3 h4
  have p5 := Nat.mul_lt_mul_of_lt_of_lt p4 h5
  have p6 := Nat.mul_lt_mul_of_lt_of_lt p5 h6
  have p7 := Nat.mul_lt_mul_of_lt_of_lt p6 h7
  have p8 := Nat.mul_lt_mul_of_lt_of_lt p7 h8
  have p9 := Nat.mul_lt_mul_of_lt_of_lt p8 h9
  have p10 := Nat.mul_lt_mul_of_lt_of_lt p9 h10
  have p11 := Nat.mul_lt_mul_of_lt_of_lt p10 h11
  exact Nat.mul_lt_mul_of_lt_of_lt p11 h12

lemma F12_strictMono : StrictMono F12 :=
  strictMono_nat_of_lt_succ F12_lt_succ

/-! ### Part 1: Pure-integer Kovač bounds `(2n + 13)² < 2223936 t + 144` -/

private def H12 (X : ℤ) : ℤ :=
  (X ^ 2 - 1) * (X ^ 2 - 9) * (X ^ 2 - 25) * (X ^ 2 - 49) * (X ^ 2 - 81) * (X ^ 2 - 121)
private def G12 (X : ℤ) : ℤ := X ^ 6 - 143 * X ^ 4 + 4147 * X ^ 2 - 24453
private def r12 (w : ℤ) : ℤ := 429 * w ^ 2 - 14274 * w + 94501
private def R12 (X : ℤ) : ℤ := 5184 * r12 (X ^ 2)

private lemma H12_eq_4096_F12 (a : ℕ) : H12 (2 * (a : ℤ) + 13) = 4096 * (F12 a : ℤ) := by
  unfold H12 F12
  push_cast
  ring

private lemma G12_sq_sub_H12 (X : ℤ) : G12 X ^ 2 - H12 X = R12 X := by
  unfold G12 H12 R12 r12
  ring

private lemma r12_pos {w : ℤ} (hw : 169 ≤ w) : 0 < r12 w := by
  set s : ℤ := w - 169
  have hs : 0 ≤ s := by linarith
  have hw_eq : w = s + 169 := by linarith
  have hid : r12 w = 429 * s ^ 2 + 130728 * s + 9934864 := by
    unfold r12; rw [hw_eq]; ring
  rw [hid]
  positivity

private lemma R12_pos {X : ℤ} (hX : 13 ≤ X) : 0 < R12 X := by
  unfold R12
  exact mul_pos (by norm_num) (r12_pos (by nlinarith))

private lemma G12_pos {X : ℤ} (hX : 13 ≤ X) : 0 < G12 X := by
  set s : ℤ := X ^ 2 - 169
  have hs : 0 ≤ s := by nlinarith
  have hx : X ^ 2 = s + 169 := by linarith
  have hid : G12 X = s ^ 3 + 364 * s ^ 2 + 41496 * s + 1418976 := by
    have hw : G12 X = (X ^ 2) ^ 3 - 143 * (X ^ 2) ^ 2 + 4147 * X ^ 2 - 24453 := by
      unfold G12; ring
    rw [hw, hx]; ring
  rw [hid]
  positivity

set_option maxHeartbeats 1200000 in
private theorem bound_k12_core {t p q Y0 u0 u1 u2 s0 s1 s2 : ℤ} {n m : ℕ}
    (ht_lo : 2 ≤ t) (ht_hi : t ≤ 9) (hp_pos : 1 ≤ p) (hq_pos : 1 ≤ q)
    (hpq : t * q ^ 3 ≤ p ^ 3)
    (hY_ge : Y0 ≤ 2 * (n : ℤ) + 13) (hmn : n < m)
    (heq : F12 m = (t ^ 2).toNat * F12 n)
    (hu_eq : ∀ w : ℤ,
      429 * (p * w + 121 * q) ^ 2 - 14274 * q ^ 2 * w + 94501 * q ^ 2 -
        t ^ 2 * q ^ 2 * (429 * w ^ 2 - 14274 * w + 94501) =
      u2 * w ^ 2 + u1 * w + u0)
    (hs_eq : ∀ s : ℤ,
      u2 * (s + Y0 ^ 2) ^ 2 + u1 * (s + Y0 ^ 2) + u0 =
      s2 * s ^ 2 + s1 * s + s0)
    (hs2 : s2 < 0) (hs1 : s1 < 0) (hs0 : s0 < 0)
    (hY0_ge : 13 ≤ Y0) :
    (2 * (n : ℤ) + 13) ^ 2 < 2223936 * t + 144 := by
  set X : ℤ := 2 * (m : ℤ) + 13
  set Y : ℤ := 2 * (n : ℤ) + 13
  have hY13 : 13 ≤ Y := by linarith
  have hX13 : 13 ≤ X := by omega
  have hXY : Y < X := by omega
  have ht2_cast : ((t ^ 2).toNat : ℤ) = t ^ 2 := Int.toNat_of_nonneg (by positivity)
  have hH : H12 X = t ^ 2 * H12 Y := by
    have hcast : (F12 m : ℤ) = t ^ 2 * (F12 n : ℤ) := by
      have h1 : (F12 m : ℤ) = (((t ^ 2).toNat : ℕ) : ℤ) * (F12 n : ℤ) := by
        exact_mod_cast heq
      rw [ht2_cast] at h1
      exact h1
    rw [H12_eq_4096_F12, H12_eq_4096_F12]
    linarith
  have hFac : (G12 X - t * G12 Y) * (G12 X + t * G12 Y) = R12 X - t ^ 2 * R12 Y := by
    have h1 := G12_sq_sub_H12 X
    have h2 := G12_sq_sub_H12 Y
    linear_combination h1 - t ^ 2 * h2 + hH
  -- (X² - 121)⁶ ≤ H12 X and H12 Y < Y¹².
  have hX121 : 0 ≤ X ^ 2 - 121 := by nlinarith
  have hlow : (X ^ 2 - 121) ^ 6 ≤ H12 X := by
    unfold H12
    have hx1 : 0 ≤ X ^ 2 - 1 := by linarith
    have hx9 : 0 ≤ X ^ 2 - 9 := by linarith
    have hx25 : 0 ≤ X ^ 2 - 25 := by linarith
    have hx49 : 0 ≤ X ^ 2 - 49 := by linarith
    have hx81 : 0 ≤ X ^ 2 - 81 := by linarith
    have p2 : (X ^ 2 - 121) ^ 2 ≤ (X ^ 2 - 1) * (X ^ 2 - 9) := by
      calc (X ^ 2 - 121) ^ 2 = (X ^ 2 - 121) * (X ^ 2 - 121) := by ring
        _ ≤ (X ^ 2 - 1) * (X ^ 2 - 9) :=
            mul_le_mul (by linarith) (by linarith) hX121 hx1
    have hp2_nn : 0 ≤ (X ^ 2 - 1) * (X ^ 2 - 9) := mul_nonneg hx1 hx9
    have p3 : (X ^ 2 - 121) ^ 3 ≤ (X ^ 2 - 1) * (X ^ 2 - 9) * (X ^ 2 - 25) := by
      calc (X ^ 2 - 121) ^ 3 = (X ^ 2 - 121) ^ 2 * (X ^ 2 - 121) := by ring
        _ ≤ _ := mul_le_mul p2 (by linarith) hX121 hp2_nn
    have hp3_nn : 0 ≤ (X ^ 2 - 1) * (X ^ 2 - 9) * (X ^ 2 - 25) := mul_nonneg hp2_nn hx25
    have p4 : (X ^ 2 - 121) ^ 4 ≤
        (X ^ 2 - 1) * (X ^ 2 - 9) * (X ^ 2 - 25) * (X ^ 2 - 49) := by
      calc (X ^ 2 - 121) ^ 4 = (X ^ 2 - 121) ^ 3 * (X ^ 2 - 121) := by ring
        _ ≤ _ := mul_le_mul p3 (by linarith) hX121 hp3_nn
    have hp4_nn : 0 ≤ (X ^ 2 - 1) * (X ^ 2 - 9) * (X ^ 2 - 25) * (X ^ 2 - 49) := mul_nonneg hp3_nn hx49
    have p5 : (X ^ 2 - 121) ^ 5 ≤
        (X ^ 2 - 1) * (X ^ 2 - 9) * (X ^ 2 - 25) * (X ^ 2 - 49) * (X ^ 2 - 81) := by
      calc (X ^ 2 - 121) ^ 5 = (X ^ 2 - 121) ^ 4 * (X ^ 2 - 121) := by ring
        _ ≤ _ := mul_le_mul p4 (by linarith) hX121 hp4_nn
    calc (X ^ 2 - 121) ^ 6 = (X ^ 2 - 121) ^ 5 * (X ^ 2 - 121) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right p5 hX121
  have hY2_pos : 0 < Y ^ 2 := by nlinarith
  have hHY_lt : H12 Y < Y ^ 12 := by
    unfold H12
    have b1 : 0 < Y ^ 2 - 9 := by nlinarith
    have b2 : 0 < Y ^ 2 - 25 := by nlinarith
    have b3 : 0 < Y ^ 2 - 49 := by nlinarith
    have b4 : 0 < Y ^ 2 - 81 := by nlinarith
    have b5 : 0 < Y ^ 2 - 121 := by nlinarith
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
    have c1 : (Y ^ 2 - 1) * (Y ^ 2 - 9) < Y ^ 4 := by
      calc _ < Y ^ 2 * Y ^ 2 := mul_lt_mul' (by linarith) (by linarith) b1.le hY2_pos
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
    calc _ < Y ^ 10 * Y ^ 2 := mul_lt_mul' c4.le (by linarith) b5.le hY10_pos
      _ = Y ^ 12 := by ring
  -- Deduce q * X² < p * Y² + 121 * q from t q³ ≤ p³.
  have hpq6 : t ^ 2 * q ^ 6 ≤ p ^ 6 := by
    calc t ^ 2 * q ^ 6 = (t * q ^ 3) ^ 2 := by ring
      _ ≤ (p ^ 3) ^ 2 := pow_le_pow_left₀ (by positivity) hpq 2
      _ = p ^ 6 := by ring
  have hX2 : q * X ^ 2 < p * Y ^ 2 + 121 * q := by
    have hq_pos0 : 0 < q := by linarith
    have ht_pos0 : 0 < t := by linarith
    have hp_pos0 : 0 < p := by linarith
    have hq6_pos : 0 < q ^ 6 := pow_pos hq_pos0 6
    have ht2q6_pos : 0 < t ^ 2 * q ^ 6 := mul_pos (pow_pos ht_pos0 2) hq6_pos
    have hY12_nn : 0 ≤ Y ^ 12 := le_of_lt (pow_pos (by linarith : 0 < Y) 12)
    have hpow6 : (q * (X ^ 2 - 121)) ^ 6 < (p * Y ^ 2) ^ 6 := by
      calc (q * (X ^ 2 - 121)) ^ 6
          = q ^ 6 * (X ^ 2 - 121) ^ 6 := by ring
        _ ≤ q ^ 6 * H12 X := mul_le_mul_of_nonneg_left hlow hq6_pos.le
        _ = t ^ 2 * q ^ 6 * H12 Y := by rw [hH]; ring
        _ < t ^ 2 * q ^ 6 * Y ^ 12 := mul_lt_mul_of_pos_left hHY_lt ht2q6_pos
        _ ≤ p ^ 6 * Y ^ 12 := mul_le_mul_of_nonneg_right hpq6 hY12_nn
        _ = (p * Y ^ 2) ^ 6 := by ring
    by_contra h
    push_neg at h
    have hge : p * Y ^ 2 ≤ q * (X ^ 2 - 121) := by linarith
    have hpY2_nn : 0 ≤ p * Y ^ 2 := mul_nonneg hp_pos0.le hY2_pos.le
    have := pow_le_pow_left₀ hpY2_nn hge 6
    linarith
  -- RHS = R12 X - t² R12 Y < 0.
  have hRHS_neg : R12 X - t ^ 2 * R12 Y < 0 := by
    set w : ℤ := Y ^ 2
    have hw : Y0 ^ 2 ≤ w := by nlinarith
    have hqX2_nn : 0 ≤ q * X ^ 2 := mul_nonneg (by linarith) (sq_nonneg X)
    have hqX2_le : q * X ^ 2 ≤ p * w + 121 * q := by linarith
    have hX2_ge : w ≤ X ^ 2 := by nlinarith
    have hX4_le : q ^ 2 * X ^ 4 ≤ (p * w + 121 * q) ^ 2 := by
      calc q ^ 2 * X ^ 4 = (q * X ^ 2) ^ 2 := by ring
        _ ≤ (p * w + 121 * q) ^ 2 := pow_le_pow_left₀ hqX2_nn hqX2_le 2
    have hq2_pos : 0 < q ^ 2 := by positivity
    have hLHS_le : q ^ 2 * (r12 (X ^ 2) - t ^ 2 * r12 w) ≤ u2 * w ^ 2 + u1 * w + u0 := by
      rw [← hu_eq w]
      have hexp : q ^ 2 * (r12 (X ^ 2) - t ^ 2 * r12 w) =
          429 * (q ^ 2 * X ^ 4) - 14274 * q ^ 2 * X ^ 2 + 94501 * q ^ 2 -
            t ^ 2 * q ^ 2 * (429 * w ^ 2 - 14274 * w + 94501) := by
        unfold r12; ring
      nlinarith
    have hU_neg : u2 * w ^ 2 + u1 * w + u0 < 0 := by
      set s : ℤ := w - Y0 ^ 2
      have hs : 0 ≤ s := by linarith
      have hw_eq : w = s + Y0 ^ 2 := by linarith
      rw [hw_eq, hs_eq s]
      nlinarith [sq_nonneg s]
    have hr_neg : r12 (X ^ 2) - t ^ 2 * r12 w < 0 :=
      neg_of_mul_neg_right (lt_of_le_of_lt hLHS_le hU_neg) hq2_pos.le
    unfold R12
    nlinarith
  have hGY_pos : 0 < G12 Y := G12_pos hY13
  have hGX_pos : 0 < G12 X := G12_pos hX13
  have hsum_pos : 0 < G12 X + t * G12 Y := by nlinarith
  have hΔ_neg : G12 X - t * G12 Y < 0 := by
    by_contra h
    push_neg at h
    have := mul_nonneg h hsum_pos.le
    linarith [hFac, hRHS_neg]
  have hΔ_le : G12 X - t * G12 Y ≤ -1 := by omega
  have hbound_t : t * G12 Y < t ^ 2 * R12 Y := by
    have h1 : G12 X + t * G12 Y ≤ -(G12 X - t * G12 Y) * (G12 X + t * G12 Y) := by nlinarith
    have h2 : -(G12 X - t * G12 Y) * (G12 X + t * G12 Y) = t ^ 2 * R12 Y - R12 X := by
      linarith [hFac]
    linarith [R12_pos hX13]
  have hbound : G12 Y < t * R12 Y := by
    have : t * G12 Y < t * (t * R12 Y) := by linarith
    exact lt_of_mul_lt_mul_left this (by linarith)
  -- Deduce Y² < 2223936 t + 144.
  by_contra h
  push_neg at h
  have hY4_big : 24453 + 489893184 * t < Y ^ 4 := by
    have hY2_lo : 4447872 < Y ^ 2 := by linarith
    have : (4447872 : ℤ) ^ 2 < Y ^ 4 := by
      calc (4447872 : ℤ) ^ 2 < (Y ^ 2) ^ 2 :=
            pow_lt_pow_left₀ hY2_lo (by norm_num) (by norm_num)
        _ = Y ^ 4 := by ring
    linarith
  have hlead : Y ^ 4 ≤ Y ^ 4 * (Y ^ 2 - (2223936 * t + 143)) := by
    have hY4_nn : 0 ≤ Y ^ 4 := by nlinarith
    calc Y ^ 4 = Y ^ 4 * 1 := by ring
      _ ≤ Y ^ 4 * (Y ^ 2 - (2223936 * t + 143)) := mul_le_mul_of_nonneg_left (by linarith) hY4_nn
  have hpos_m : 0 ≤ 4147 * Y ^ 2 := by nlinarith
  have hpos_m2 : 0 ≤ 5184 * 14274 * t * Y ^ 2 := mul_nonneg (by linarith) (sq_nonneg Y)
  have hexp : G12 Y - t * R12 Y =
      Y ^ 4 * (Y ^ 2 - (2223936 * t + 143)) + 4147 * Y ^ 2 + 5184 * 14274 * t * Y ^ 2 -
        (24453 + 489893184 * t) := by
    unfold G12 R12 r12; ring
  linarith

theorem bound_k12_4 {n m : ℕ} (hmn : n < m) (heq : F12 m = 4 * F12 n) :
    n ≤ 1048 := by
  by_cases hn0 : n = 0
  · omega
  have h := bound_k12_core (t := 2) (p := 4) (q := 3) (Y0 := 15)
    (u0 := 53977374) (u1 := 1631214) (u2 := -8580)
    (s0 := -13361976) (s1 := -2229786) (s2 := -8580)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by omega) hmn (by simpa using heq)
    (fun w => by ring) (fun s => by ring)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  nlinarith

theorem bound_k12_25 {n m : ℕ} (hmn : n < m) (heq : F12 m = 25 * F12 n) :
    n ≤ 1660 := by
  have h := bound_k12_core (t := 5) (p := 7) (q := 4) (Y0 := 13)
    (u0 := 64207440) (u1 := 8388120) (u2 := -150579)
    (s0 := -2818887099) (s1 := -42507582) (s2 := -150579)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by omega) hmn (by simpa using heq)
    (fun w => by ring) (fun s => by ring)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  nlinarith

theorem bound_k12_49 {n m : ℕ} (hmn : n < m) (heq : F12 m = 49 * F12 n) :
    n ≤ 1966 := by
  have h := bound_k12_core (t := 7) (p := 2) (q := 1) (Y0 := 13)
    (u0 := 1744941) (u1 := 892788) (u2 := -19305)
    (s0 := -398743992) (s1 := -5632302) (s2 := -19305)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by omega) hmn (by simpa using heq)
    (fun w => by ring) (fun s => by ring)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  nlinarith

theorem bound_k12_64 {n m : ℕ} (hmn : n < m) (heq : F12 m = 64 * F12 n) :
    n ≤ 2102 := by
  have h := bound_k12_core (t := 8) (p := 2) (q := 1) (Y0 := 13)
    (u0 := 327426) (u1 := 1106898) (u2 := -25740)
    (s0 := -547766952) (s1 := -7593222) (s2 := -25740)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by omega) hmn (by simpa using heq)
    (fun w => by ring) (fun s => by ring)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  nlinarith

theorem bound_k12_81 {n m : ℕ} (hmn : n < m) (heq : F12 m = 81 * F12 n) :
    n ≤ 2230 := by
  have h := bound_k12_core (t := 9) (p := 11) (q := 5) (Y0 := 13)
    (u0 := -31977275) (u1 := 34257990) (u2 := -816816)
    (s0 := -17571458741) (s1 := -241825818) (s2 := -816816)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by omega) hmn (by simpa using heq)
    (fun w => by ring) (fun s => by ring)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  nlinarith

/-! ### Part 2: Cached-product monotonic two-pointer sweep -/

def sweep12 (t hi n m fn fm : ℕ) : ℕ → Bool
  | 0 => false
  | fuel + 1 =>
    if hi < n then true
    else
      let target := t * t * fn
      let fm1 := fm * (m + 13) / (m + 1)
      if fm1 ≤ target then
        sweep12 t hi n (m + 1) fn fm1 fuel
      else if fm < target then
        sweep12 t hi (n + 1) m (fn * (n + 13) / (n + 1)) fm fuel
      else if target < F12 (n + 12) then
        sweep12 t hi (n + 1) m (fn * (n + 13) / (n + 1)) fm fuel
      else
        false

theorem sweep12_sound (t hi : ℕ) :
    ∀ (fuel n m fn fm : ℕ),
      fn = F12 n → fm = F12 m →
      sweep12 t hi n m fn fm fuel = true →
      ∀ n' m', n ≤ n' → n' ≤ hi → n' + 12 ≤ m' → F12 m' ≠ t ^ 2 * F12 n'
  | 0, _, _, _, _, _, _, h, _, _, _, _, _ => by simp [sweep12] at h
  | fuel + 1, n, m, fn, fm, hfn, hfm, h, n', m', hnn', hn'h, hm' => by
    unfold sweep12 at h
    dsimp only at h
    have hfm1 : fm * (m + 13) / (m + 1) = F12 (m + 1) := by
      rw [hfm, ← F12_succ_eq_div]
    have hfn1 : fn * (n + 13) / (n + 1) = F12 (n + 1) := by
      rw [hfn, ← F12_succ_eq_div]
    split_ifs at h with hstop hstep hlt1 hlt2
    · omega
    · exact sweep12_sound t hi fuel n (m + 1) fn _ hfn hfm1 h n' m' hnn' hn'h hm'
    · by_cases heq : n' = n
      · subst n'
        have hupper : t ^ 2 * F12 n < F12 (m + 1) := by
          rw [pow_two, ← hfn, ← hfm1]; omega
        have hlower : F12 m < t ^ 2 * F12 n := by
          rw [pow_two, ← hfn, ← hfm]; exact hlt1
        rcases le_or_gt m' m with hle | hgt
        · exact (lt_of_le_of_lt (F12_strictMono.monotone hle) hlower).ne
        · exact (lt_of_lt_of_le hupper (F12_strictMono.monotone hgt)).ne'
      · exact sweep12_sound t hi fuel (n + 1) m _ fm hfn1 hfm h n' m' (by omega) hn'h hm'
    · by_cases heq : n' = n
      · subst n'
        have hsmall : t ^ 2 * F12 n < F12 (n + 12) := by
          rw [pow_two, ← hfn]; exact hlt2
        exact (lt_of_lt_of_le hsmall (F12_strictMono.monotone hm')).ne'
      · exact sweep12_sound t hi fuel (n + 1) m _ fm hfn1 hfm h n' m' (by omega) hn'h hm'

def checkRange12 (t lo hi m0 fuel : ℕ) : Bool :=
  sweep12 t hi lo m0 (F12 lo) (F12 m0) fuel

private theorem checkRange12_sound {t lo hi m0 fuel : ℕ}
    (h : checkRange12 t lo hi m0 fuel = true) :
    ∀ n m : ℕ, lo ≤ n → n ≤ hi → n + 12 ≤ m → F12 m ≠ t ^ 2 * F12 n :=
  sweep12_sound t hi fuel lo m0 (F12 lo) (F12 m0) rfl rfl h

private lemma range_union {P : ℕ → Prop} {a b c : ℕ}
    (h1 : ∀ n, a ≤ n → n ≤ b → P n)
    (h2 : ∀ n, b + 1 ≤ n → n ≤ c → P n) :
    ∀ n, a ≤ n → n ≤ c → P n := by
  intro n han hnc
  by_cases h : n ≤ b
  · exact h1 n han h
  · exact h2 n (by omega) hnc

/-! ### Part 3: Kernel-verified chunk certificates (14 chunks for all 5 squares) -/

section Chunks
set_option maxRecDepth 20000
set_option maxHeartbeats 800000

private lemma c_4_0 : ∀ n, 0 ≤ n → n ≤ 799 → ∀ m, n + 12 ≤ m → F12 m ≠ 4 * F12 n :=
  fun n hlo hhi m hmn => checkRange12_sound (t := 2) (lo := 0) (hi := 799) (m0 := 0) (fuel := 1708) (by decide) n m hlo hhi hmn

private lemma c_4_1 : ∀ n, 800 ≤ n → n ≤ 1048 → ∀ m, n + 12 ≤ m → F12 m ≠ 4 * F12 n :=
  fun n hlo hhi m hmn => checkRange12_sound (t := 2) (lo := 800) (hi := 1048) (m0 := 897) (fuel := 540) (by decide) n m hlo hhi hmn

private lemma c_25_0 : ∀ n, 0 ≤ n → n ≤ 799 → ∀ m, n + 12 ≤ m → F12 m ≠ 25 * F12 n :=
  fun n hlo hhi m hmn => checkRange12_sound (t := 5) (lo := 0) (hi := 799) (m0 := 0) (fuel := 1857) (by decide) n m hlo hhi hmn

private lemma c_25_1 : ∀ n, 800 ≤ n → n ≤ 1599 → ∀ m, n + 12 ≤ m → F12 m ≠ 25 * F12 n :=
  fun n hlo hhi m hmn => checkRange12_sound (t := 5) (lo := 800) (hi := 1599) (m0 := 1046) (fuel := 1857) (by decide) n m hlo hhi hmn

private lemma c_25_2 : ∀ n, 1600 ≤ n → n ≤ 1660 → ∀ m, n + 12 ≤ m → F12 m ≠ 25 * F12 n :=
  fun n hlo hhi m hmn => checkRange12_sound (t := 5) (lo := 1600) (hi := 1660) (m0 := 2092) (fuel := 152) (by decide) n m hlo hhi hmn

private lemma c_49_0 : ∀ n, 0 ≤ n → n ≤ 799 → ∀ m, n + 12 ≤ m → F12 m ≠ 49 * F12 n :=
  fun n hlo hhi m hmn => checkRange12_sound (t := 7) (lo := 0) (hi := 799) (m0 := 0) (fuel := 1918) (by decide) n m hlo hhi hmn

private lemma c_49_1 : ∀ n, 800 ≤ n → n ≤ 1599 → ∀ m, n + 12 ≤ m → F12 m ≠ 49 * F12 n :=
  fun n hlo hhi m hmn => checkRange12_sound (t := 7) (lo := 800) (hi := 1599) (m0 := 1107) (fuel := 1918) (by decide) n m hlo hhi hmn

private lemma c_49_2 : ∀ n, 1600 ≤ n → n ≤ 1966 → ∀ m, n + 12 ≤ m → F12 m ≠ 49 * F12 n :=
  fun n hlo hhi m hmn => checkRange12_sound (t := 7) (lo := 1600) (hi := 1966) (m0 := 2214) (fuel := 885) (by decide) n m hlo hhi hmn

private lemma c_64_0 : ∀ n, 0 ≤ n → n ≤ 799 → ∀ m, n + 12 ≤ m → F12 m ≠ 64 * F12 n :=
  fun n hlo hhi m hmn => checkRange12_sound (t := 8) (lo := 0) (hi := 799) (m0 := 0) (fuel := 1943) (by decide) n m hlo hhi hmn

private lemma c_64_1 : ∀ n, 800 ≤ n → n ≤ 1599 → ∀ m, n + 12 ≤ m → F12 m ≠ 64 * F12 n :=
  fun n hlo hhi m hmn => checkRange12_sound (t := 8) (lo := 800) (hi := 1599) (m0 := 1132) (fuel := 1943) (by decide) n m hlo hhi hmn

private lemma c_64_2 : ∀ n, 1600 ≤ n → n ≤ 2102 → ∀ m, n + 12 ≤ m → F12 m ≠ 64 * F12 n :=
  fun n hlo hhi m hmn => checkRange12_sound (t := 8) (lo := 1600) (hi := 2102) (m0 := 2264) (fuel := 1225) (by decide) n m hlo hhi hmn

private lemma c_81_0 : ∀ n, 0 ≤ n → n ≤ 799 → ∀ m, n + 12 ≤ m → F12 m ≠ 81 * F12 n :=
  fun n hlo hhi m hmn => checkRange12_sound (t := 9) (lo := 0) (hi := 799) (m0 := 0) (fuel := 1966) (by decide) n m hlo hhi hmn

private lemma c_81_1 : ∀ n, 800 ≤ n → n ≤ 1599 → ∀ m, n + 12 ≤ m → F12 m ≠ 81 * F12 n :=
  fun n hlo hhi m hmn => checkRange12_sound (t := 9) (lo := 800) (hi := 1599) (m0 := 1155) (fuel := 1965) (by decide) n m hlo hhi hmn

private lemma c_81_2 : ∀ n, 1600 ≤ n → n ≤ 2230 → ∀ m, n + 12 ≤ m → F12 m ≠ 81 * F12 n :=
  fun n hlo hhi m hmn => checkRange12_sound (t := 9) (lo := 1600) (hi := 2230) (m0 := 2309) (fuel := 1552) (by decide) n m hlo hhi hmn

end Chunks

theorem not_rep_4_k12_nat : ∀ n m : ℕ, n + 12 ≤ m → F12 m ≠ 4 * F12 n := by
  have hAll := range_union c_4_0 c_4_1
  intro n m hmn heq
  exact hAll n (Nat.zero_le n) (bound_k12_4 (by omega) heq) m hmn heq

theorem not_rep_25_k12_nat : ∀ n m : ℕ, n + 12 ≤ m → F12 m ≠ 25 * F12 n := by
  have h01 := range_union c_25_0 c_25_1
  have hAll := range_union h01 c_25_2
  intro n m hmn heq
  exact hAll n (Nat.zero_le n) (bound_k12_25 (by omega) heq) m hmn heq

theorem not_rep_49_k12_nat : ∀ n m : ℕ, n + 12 ≤ m → F12 m ≠ 49 * F12 n := by
  have h01 := range_union c_49_0 c_49_1
  have hAll := range_union h01 c_49_2
  intro n m hmn heq
  exact hAll n (Nat.zero_le n) (bound_k12_49 (by omega) heq) m hmn heq

theorem not_rep_64_k12_nat : ∀ n m : ℕ, n + 12 ≤ m → F12 m ≠ 64 * F12 n := by
  have h01 := range_union c_64_0 c_64_1
  have hAll := range_union h01 c_64_2
  intro n m hmn heq
  exact hAll n (Nat.zero_le n) (bound_k12_64 (by omega) heq) m hmn heq

theorem not_rep_81_k12_nat : ∀ n m : ℕ, n + 12 ≤ m → F12 m ≠ 81 * F12 n := by
  have h01 := range_union c_81_0 c_81_1
  have hAll := range_union h01 c_81_2
  intro n m hmn heq
  exact hAll n (Nat.zero_le n) (bound_k12_81 (by omega) heq) m hmn heq

/-- Helper converting the `ℕ` non-existence statement to the `FormalConjectures` `ℚ` form. -/
private theorem not_rep_rat_of_nat {N : ℕ} (h : ∀ n m : ℕ, n + 12 ≤ m → F12 m ≠ N * F12 n) :
    ¬ ∃ᵉ (n : ℕ) (m ≥ n + 12),
      (N : ℚ) = (∏ i ∈ Finset.Icc (1 : ℕ) 12, ((m : ℚ) + i)) /
        (∏ i ∈ Finset.Icc (1 : ℕ) 12, ((n : ℚ) + i)) := by
  rintro ⟨n, m, hmn, hq⟩
  have hden_pos : (0 : ℚ) < ∏ i ∈ Finset.Icc (1 : ℕ) 12, ((n : ℚ) + i) :=
    Finset.prod_pos fun i hi => by
      have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
      positivity
  rw [eq_div_iff hden_pos.ne'] at hq
  have hcast : ((N * ∏ i ∈ Finset.Icc (1 : ℕ) 12, (n + i) : ℕ) : ℚ) =
      ((∏ i ∈ Finset.Icc (1 : ℕ) 12, (m + i) : ℕ) : ℚ) := by
    push_cast
    exact hq
  have hnat : N * ∏ i ∈ Finset.Icc (1 : ℕ) 12, (n + i) = ∏ i ∈ Finset.Icc (1 : ℕ) 12, (m + i) :=
    Nat.cast_injective hcast
  rw [prod_Icc_twelve, prod_Icc_twelve] at hnat
  exact h n m hmn hnat.symm

theorem not_rep_4_k12 :
    ¬ ∃ᵉ (n : ℕ) (m ≥ n + 12),
      (4 : ℚ) = (∏ i ∈ Finset.Icc (1 : ℕ) 12, ((m : ℚ) + i)) /
        (∏ i ∈ Finset.Icc (1 : ℕ) 12, ((n : ℚ) + i)) :=
  not_rep_rat_of_nat not_rep_4_k12_nat

theorem not_rep_25_k12 :
    ¬ ∃ᵉ (n : ℕ) (m ≥ n + 12),
      (25 : ℚ) = (∏ i ∈ Finset.Icc (1 : ℕ) 12, ((m : ℚ) + i)) /
        (∏ i ∈ Finset.Icc (1 : ℕ) 12, ((n : ℚ) + i)) :=
  not_rep_rat_of_nat not_rep_25_k12_nat

theorem not_rep_49_k12 :
    ¬ ∃ᵉ (n : ℕ) (m ≥ n + 12),
      (49 : ℚ) = (∏ i ∈ Finset.Icc (1 : ℕ) 12, ((m : ℚ) + i)) /
        (∏ i ∈ Finset.Icc (1 : ℕ) 12, ((n : ℚ) + i)) :=
  not_rep_rat_of_nat not_rep_49_k12_nat

theorem not_rep_64_k12 :
    ¬ ∃ᵉ (n : ℕ) (m ≥ n + 12),
      (64 : ℚ) = (∏ i ∈ Finset.Icc (1 : ℕ) 12, ((m : ℚ) + i)) /
        (∏ i ∈ Finset.Icc (1 : ℕ) 12, ((n : ℚ) + i)) :=
  not_rep_rat_of_nat not_rep_64_k12_nat

theorem not_rep_81_k12 :
    ¬ ∃ᵉ (n : ℕ) (m ≥ n + 12),
      (81 : ℚ) = (∏ i ∈ Finset.Icc (1 : ℕ) 12, ((m : ℚ) + i)) /
        (∏ i ∈ Finset.Icc (1 : ℕ) 12, ((n : ℚ) + i)) :=
  not_rep_rat_of_nat not_rep_81_k12_nat

#print axioms not_rep_4_k12
#print axioms not_rep_25_k12
#print axioms not_rep_49_k12
#print axioms not_rep_64_k12
#print axioms not_rep_81_k12

end Erdos686K12
