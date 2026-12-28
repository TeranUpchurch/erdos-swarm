import Mathlib

/-!
# Erdős Problem 686 — Impossibility at `k = 10` for `N = 4` (`t = 2`)

Self-contained pure-kernel Lean 4 proof (zero `sorry`, zero `axiom`, zero `native_decide`,
zero `rpow`) that `4` cannot be written as
$$
  4 = \frac{\prod_{i=1}^{10} (m + i)}{\prod_{i=1}^{10} (n + i)}
$$
for integers `n : ℕ` and `m ≥ n + 10`.

1. `bound_k10_4`: pure-`ℤ` Kovač expansion (`G₁₀(X)² - 65536 F₁₀(m) = R₁₀(X)`) using
   `3 X² < 4 Y² + 243` gives `n ≤ 81119`.
2. `sweep10` + `sweep10_sound`: cached-product monotonic two-pointer sweep verified across
   82 independent chunks of size `1000` (max fuel `2160`).
-/

namespace Erdos686K10N4

/-- Product of 10 consecutive integers starting at `a + 1`. -/
def F10 (a : ℕ) : ℕ :=
  (a + 1) * (a + 2) * (a + 3) * (a + 4) * (a + 5) *
  (a + 6) * (a + 7) * (a + 8) * (a + 9) * (a + 10)

lemma prod_Icc_ten (a : ℕ) : ∏ i ∈ Finset.Icc 1 10, (a + i) = F10 a := by
  have hset : Finset.Icc 1 10 = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10} := by decide
  rw [hset]
  simp [F10]
  ring

lemma F10_succ_eq_div (a : ℕ) : F10 (a + 1) = F10 a * (a + 11) / (a + 1) := by
  have hmul : F10 (a + 1) * (a + 1) = F10 a * (a + 11) := by unfold F10; ring
  rw [← hmul, Nat.mul_div_cancel _ (by omega)]

lemma F10_lt_succ (a : ℕ) : F10 a < F10 (a + 1) := by
  unfold F10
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
  have p2 := Nat.mul_lt_mul_of_lt_of_lt h1 h2
  have p3 := Nat.mul_lt_mul_of_lt_of_lt p2 h3
  have p4 := Nat.mul_lt_mul_of_lt_of_lt p3 h4
  have p5 := Nat.mul_lt_mul_of_lt_of_lt p4 h5
  have p6 := Nat.mul_lt_mul_of_lt_of_lt p5 h6
  have p7 := Nat.mul_lt_mul_of_lt_of_lt p6 h7
  have p8 := Nat.mul_lt_mul_of_lt_of_lt p7 h8
  have p9 := Nat.mul_lt_mul_of_lt_of_lt p8 h9
  exact Nat.mul_lt_mul_of_lt_of_lt p9 h10

lemma F10_strictMono : StrictMono F10 :=
  strictMono_nat_of_lt_succ F10_lt_succ

/-! ### Part 1: Pure-integer Kovač bound `n ≤ 81119` -/

private def H10 (X : ℤ) : ℤ :=
  (X ^ 2 - 1) * (X ^ 2 - 9) * (X ^ 2 - 25) * (X ^ 2 - 49) * (X ^ 2 - 81)
private def G10 (X : ℤ) : ℤ := 8 * X ^ 5 - 660 * X ^ 3 + 7887 * X
private def R10 (X : ℤ) : ℤ := 649000 * X ^ 4 - 5457375 * X ^ 2 + 57153600

private lemma H10_eq_1024_F10 (a : ℕ) : H10 (2 * (a : ℤ) + 11) = 1024 * (F10 a : ℤ) := by
  unfold H10 F10
  push_cast
  ring

private lemma G10_sq_sub_64_H10 (X : ℤ) : G10 X ^ 2 - 64 * H10 X = R10 X := by
  unfold G10 H10 R10
  ring

private lemma R10_pos (X : ℤ) : 0 < R10 X := by
  have h : 4 * 649000 * R10 X =
      (1298000 * X ^ 2 - 5457375) ^ 2 + 118587803709375 := by
    unfold R10; ring
  nlinarith [sq_nonneg (1298000 * X ^ 2 - 5457375)]

private lemma G10_pos {X : ℤ} (hX : 11 ≤ X) : 0 < G10 X := by
  unfold G10
  have h1 : 0 < 8 * X ^ 2 - 660 := by nlinarith
  have h2 : 0 < X ^ 2 * (8 * X ^ 2 - 660) + 7887 := by nlinarith
  nlinarith

set_option maxHeartbeats 1200000 in
theorem bound_k10_4 {n m : ℕ} (hmn : n < m) (heq : F10 m = 4 * F10 n) :
    n ≤ 81119 := by
  by_cases hn0 : n = 0
  · omega
  set X : ℤ := 2 * (m : ℤ) + 11
  set Y : ℤ := 2 * (n : ℤ) + 11
  have hY : 13 ≤ Y := by omega
  have hY11 : 11 ≤ Y := by omega
  have hX : 15 ≤ X := by omega
  have hX11 : 11 ≤ X := by omega
  have hXY : Y < X := by omega
  have hH : H10 X = 4 * H10 Y := by
    have h1024 := congrArg (fun k : ℕ => (1024 * k : ℤ)) heq
    push_cast at h1024
    linarith [H10_eq_1024_F10 m, H10_eq_1024_F10 n]
  have hFac : (G10 X - 2 * G10 Y) * (G10 X + 2 * G10 Y) =
      R10 X - 4 * R10 Y := by
    have h1 := G10_sq_sub_64_H10 X
    have h2 := G10_sq_sub_64_H10 Y
    linear_combination h1 - 4 * h2 + 64 * hH
  -- Lower bound (X² - 81)⁵ ≤ H10 X and upper bound H10 Y < Y¹⁰.
  have hX81 : 0 ≤ X ^ 2 - 81 := by nlinarith
  have hlow : (X ^ 2 - 81) ^ 5 ≤ H10 X := by
    unfold H10
    have hx1 : 0 ≤ X ^ 2 - 1 := by linarith
    have hx9 : 0 ≤ X ^ 2 - 9 := by linarith
    have hx25 : 0 ≤ X ^ 2 - 25 := by linarith
    have p12 : (X ^ 2 - 81) * (X ^ 2 - 81) ≤ (X ^ 2 - 1) * (X ^ 2 - 9) :=
      mul_le_mul (by linarith) (by linarith) hX81 hx1
    have hp12_nn : 0 ≤ (X ^ 2 - 1) * (X ^ 2 - 9) := mul_nonneg hx1 hx9
    have p123 : (X ^ 2 - 81) ^ 3 ≤ (X ^ 2 - 1) * (X ^ 2 - 9) * (X ^ 2 - 25) := by
      calc (X ^ 2 - 81) ^ 3
          = (X ^ 2 - 81) * (X ^ 2 - 81) * (X ^ 2 - 81) := by ring
        _ ≤ (X ^ 2 - 1) * (X ^ 2 - 9) * (X ^ 2 - 25) :=
            mul_le_mul p12 (by linarith) hX81 hp12_nn
    have hp123_nn : 0 ≤ (X ^ 2 - 1) * (X ^ 2 - 9) * (X ^ 2 - 25) := mul_nonneg hp12_nn hx25
    have p1234 : (X ^ 2 - 81) ^ 4 ≤
        (X ^ 2 - 1) * (X ^ 2 - 9) * (X ^ 2 - 25) * (X ^ 2 - 49) := by
      calc (X ^ 2 - 81) ^ 4
          = (X ^ 2 - 81) ^ 3 * (X ^ 2 - 81) := by ring
        _ ≤ (X ^ 2 - 1) * (X ^ 2 - 9) * (X ^ 2 - 25) * (X ^ 2 - 49) :=
            mul_le_mul p123 (by linarith) hX81 hp123_nn
    calc (X ^ 2 - 81) ^ 5
        = (X ^ 2 - 81) ^ 4 * (X ^ 2 - 81) := by ring
      _ ≤ (X ^ 2 - 1) * (X ^ 2 - 9) * (X ^ 2 - 25) * (X ^ 2 - 49) * (X ^ 2 - 81) :=
          mul_le_mul_of_nonneg_right p1234 hX81
  have hY2_pos : 0 < Y ^ 2 := by positivity
  have hHY_lt : H10 Y < Y ^ 10 := by
    unfold H10
    have b1 : 0 < Y ^ 2 - 9 := by nlinarith
    have b2 : 0 < Y ^ 2 - 25 := by nlinarith
    have b3 : 0 < Y ^ 2 - 49 := by nlinarith
    have b4 : 0 < Y ^ 2 - 81 := by nlinarith
    have c1 : (Y ^ 2 - 1) * (Y ^ 2 - 9) < Y ^ 4 := by
      calc (Y ^ 2 - 1) * (Y ^ 2 - 9)
          < Y ^ 2 * Y ^ 2 := mul_lt_mul' (by linarith) (by linarith) b1.le hY2_pos
        _ = Y ^ 4 := by ring
    have c2 : (Y ^ 2 - 1) * (Y ^ 2 - 9) * (Y ^ 2 - 25) < Y ^ 6 := by
      calc (Y ^ 2 - 1) * (Y ^ 2 - 9) * (Y ^ 2 - 25)
          < Y ^ 4 * Y ^ 2 := mul_lt_mul' c1.le (by linarith) b2.le (by positivity)
        _ = Y ^ 6 := by ring
    have c3 : (Y ^ 2 - 1) * (Y ^ 2 - 9) * (Y ^ 2 - 25) * (Y ^ 2 - 49) < Y ^ 8 := by
      calc (Y ^ 2 - 1) * (Y ^ 2 - 9) * (Y ^ 2 - 25) * (Y ^ 2 - 49)
          < Y ^ 6 * Y ^ 2 := mul_lt_mul' c2.le (by linarith) b3.le (by positivity)
        _ = Y ^ 8 := by ring
    calc (Y ^ 2 - 1) * (Y ^ 2 - 9) * (Y ^ 2 - 25) * (Y ^ 2 - 49) * (Y ^ 2 - 81)
        < Y ^ 8 * Y ^ 2 := mul_lt_mul' c3.le (by linarith) b4.le (by positivity)
      _ = Y ^ 10 := by ring
  have hX2 : 3 * X ^ 2 < 4 * Y ^ 2 + 243 := by
    have hpow5 : (3 * (X ^ 2 - 81)) ^ 5 < (4 * Y ^ 2) ^ 5 := by
      calc (3 * (X ^ 2 - 81)) ^ 5
          = 243 * (X ^ 2 - 81) ^ 5 := by ring
        _ ≤ 243 * H10 X := mul_le_mul_of_nonneg_left hlow (by norm_num)
        _ = 972 * H10 Y := by linarith
        _ < 972 * Y ^ 10 := mul_lt_mul_of_pos_left hHY_lt (by norm_num)
        _ < 1024 * Y ^ 10 := by nlinarith [pow_pos hY2_pos 5]
        _ = (4 * Y ^ 2) ^ 5 := by ring
    by_contra h
    push_neg at h
    have hge : 4 * Y ^ 2 ≤ 3 * (X ^ 2 - 81) := by linarith
    have := pow_le_pow_left₀ (by positivity) hge 5
    linarith
  -- Show R10 X - 4 * R10 Y < 0 using 3 X² < 4 Y² + 243 and X² ≥ Y².
  have hRHS_neg : R10 X - 4 * R10 Y < 0 := by
    set w : ℤ := Y ^ 2
    have hw : 169 ≤ w := by nlinarith
    have hX2_ge : w ≤ X ^ 2 := by nlinarith
    have hX4 : (3 : ℤ) ^ 2 * X ^ 4 ≤ (4 * w + 243) ^ 2 := by
      have hnonneg : 0 ≤ (3 : ℤ) * X ^ 2 := by nlinarith
      have hle : (3 : ℤ) * X ^ 2 ≤ 4 * w + 243 := by linarith
      calc (3 : ℤ) ^ 2 * X ^ 4
          = ((3 : ℤ) * X ^ 2) ^ 2 := by ring
        _ ≤ (4 * w + 243) ^ 2 := pow_le_pow_left₀ hnonneg hle 2
    have hquad : (3 : ℤ) ^ 2 * (R10 X - 4 * R10 Y) ≤
        -12980000 * w ^ 2 + 1409005125 * w + 36779653800 := by
      have hdef : (3 : ℤ) ^ 2 * (R10 X - 4 * R10 Y) =
          649000 * ((3 : ℤ) ^ 2 * X ^ 4) - 5457375 * (3 : ℤ) ^ 2 * X ^ 2 +
            57153600 * (3 : ℤ) ^ 2 - 4 * (3 : ℤ) ^ 2 * R10 Y := by
        unfold R10; ring
      have hR10Y : R10 Y = 649000 * w ^ 2 - 5457375 * w + 57153600 := by
        unfold R10; ring
      nlinarith
    have hq_neg : -12980000 * w ^ 2 + 1409005125 * w + 36779653800 < 0 := by
      set s : ℤ := w - 169
      have hs : 0 ≤ s := by linarith
      have hid : -12980000 * w ^ 2 + 1409005125 * w + 36779653800 =
          -12980000 * s ^ 2 + -2978234875 * s + -95820260075 := by
        have hw_eq : w = s + 169 := by linarith
        rw [hw_eq]; ring
      rw [hid]
      nlinarith [sq_nonneg s]
    nlinarith
  have hGY_pos : 0 < G10 Y := G10_pos hY11
  have hGX_pos : 0 < G10 X := G10_pos hX11
  have hsum_pos : 0 < G10 X + 2 * G10 Y := by linarith
  have hΔ_neg : G10 X - 2 * G10 Y < 0 := by
    by_contra h
    push_neg at h
    have := mul_nonneg h hsum_pos.le
    linarith [hFac, hRHS_neg]
  have hΔ_le : G10 X - 2 * G10 Y ≤ -1 := by omega
  have hbound_T : 2 * G10 Y < 4 * R10 Y := by
    have h1 : G10 X + 2 * G10 Y ≤ -(G10 X - 2 * G10 Y) * (G10 X + 2 * G10 Y) := by nlinarith
    have h2 : -(G10 X - 2 * G10 Y) * (G10 X + 2 * G10 Y) = 4 * R10 Y - R10 X := by
      linarith [hFac]
    linarith [R10_pos X]
  have hbound : G10 Y < 2 * R10 Y := by linarith
  suffices hY_le : Y ≤ 162250 by omega
  by_contra h
  push_neg at h
  have hstep : 1 ≤ Y - 162250 := by omega
  have hlead : 8 * Y ^ 4 ≤ Y ^ 4 * (8 * Y - 1298000) := by
    have hY4_nn : 0 ≤ Y ^ 4 := by nlinarith
    calc 8 * Y ^ 4 = Y ^ 4 * 8 := by ring
      _ ≤ Y ^ 4 * (8 * Y - 1298000) := mul_le_mul_of_nonneg_left (by linarith) hY4_nn
  have hY2_pos2 : 0 < Y ^ 2 := by nlinarith
  have hY3_pos : 0 < Y ^ 3 := by
    have : Y ^ 3 = Y ^ 2 * Y := by ring
    rw [this]; exact mul_pos hY2_pos2 (by linarith)
  have hsub1 : 660 * Y ^ 3 < Y ^ 4 := by
    have : Y ^ 4 = Y * Y ^ 3 := by ring
    rw [this]
    exact mul_lt_mul_of_pos_right (by linarith) hY3_pos
  have hsub2 : 114307200 < Y ^ 4 := by
    have h2 : (162249 : ℤ) ^ 2 < Y ^ 2 := by nlinarith
    have h4 : ((162249 : ℤ) ^ 2) ^ 2 < (Y ^ 2) ^ 2 := by nlinarith
    have : (Y ^ 2) ^ 2 = Y ^ 4 := by ring
    linarith
  have hgt : 2 * R10 Y < G10 Y := by
    have hY4_nn : 0 ≤ Y ^ 4 := by positivity
    have hpos_m : 0 ≤ 5457375 * 2 * Y ^ 2 := by positivity
    have hpos_c : 0 ≤ 7887 * Y := by positivity
    have hexp : G10 Y - 2 * R10 Y =
        Y ^ 4 * (8 * Y - 1298000) - 660 * Y ^ 3 + 5457375 * 2 * Y ^ 2 + 7887 * Y - 114307200 := by
      unfold G10 R10; ring
    linarith
  linarith

/-! ### Part 2: Cached-product monotonic two-pointer sweep -/

def sweep10 (t hi n m fn fm : ℕ) : ℕ → Bool
  | 0 => false
  | fuel + 1 =>
    if hi < n then true
    else
      let target := t * t * fn
      let fm1 := fm * (m + 11) / (m + 1)
      if fm1 ≤ target then
        sweep10 t hi n (m + 1) fn fm1 fuel
      else if fm < target then
        sweep10 t hi (n + 1) m (fn * (n + 11) / (n + 1)) fm fuel
      else if target < F10 (n + 10) then
        sweep10 t hi (n + 1) m (fn * (n + 11) / (n + 1)) fm fuel
      else
        false

theorem sweep10_sound (t hi : ℕ) :
    ∀ (fuel n m fn fm : ℕ),
      fn = F10 n → fm = F10 m →
      sweep10 t hi n m fn fm fuel = true →
      ∀ n' m', n ≤ n' → n' ≤ hi → n' + 10 ≤ m' → F10 m' ≠ t ^ 2 * F10 n'
  | 0, _, _, _, _, _, _, h, _, _, _, _, _ => by simp [sweep10] at h
  | fuel + 1, n, m, fn, fm, hfn, hfm, h, n', m', hnn', hn'h, hm' => by
    unfold sweep10 at h
    dsimp only at h
    have hfm1 : fm * (m + 11) / (m + 1) = F10 (m + 1) := by
      rw [hfm, ← F10_succ_eq_div]
    have hfn1 : fn * (n + 11) / (n + 1) = F10 (n + 1) := by
      rw [hfn, ← F10_succ_eq_div]
    split_ifs at h with hstop hstep hlt1 hlt2
    · omega
    · exact sweep10_sound t hi fuel n (m + 1) fn _ hfn hfm1 h n' m' hnn' hn'h hm'
    · by_cases heq : n' = n
      · subst n'
        have hupper : t ^ 2 * F10 n < F10 (m + 1) := by
          rw [pow_two, ← hfn, ← hfm1]; omega
        have hlower : F10 m < t ^ 2 * F10 n := by
          rw [pow_two, ← hfn, ← hfm]; exact hlt1
        rcases le_or_gt m' m with hle | hgt
        · exact (lt_of_le_of_lt (F10_strictMono.monotone hle) hlower).ne
        · exact (lt_of_lt_of_le hupper (F10_strictMono.monotone hgt)).ne'
      · exact sweep10_sound t hi fuel (n + 1) m _ fm hfn1 hfm h n' m' (by omega) hn'h hm'
    · by_cases heq : n' = n
      · subst n'
        have hsmall : t ^ 2 * F10 n < F10 (n + 10) := by
          rw [pow_two, ← hfn]; exact hlt2
        exact (lt_of_lt_of_le hsmall (F10_strictMono.monotone hm')).ne'
      · exact sweep10_sound t hi fuel (n + 1) m _ fm hfn1 hfm h n' m' (by omega) hn'h hm'

def checkRange10 (t lo hi m0 fuel : ℕ) : Bool :=
  sweep10 t hi lo m0 (F10 lo) (F10 m0) fuel

private theorem checkRange10_sound {t lo hi m0 fuel : ℕ}
    (h : checkRange10 t lo hi m0 fuel = true) :
    ∀ n m : ℕ, lo ≤ n → n ≤ hi → n + 10 ≤ m → F10 m ≠ t ^ 2 * F10 n :=
  sweep10_sound t hi fuel lo m0 (F10 lo) (F10 m0) rfl rfl h

private lemma range_union {P : ℕ → Prop} {a b c : ℕ}
    (h1 : ∀ n, a ≤ n → n ≤ b → P n)
    (h2 : ∀ n, b + 1 ≤ n → n ≤ c → P n) :
    ∀ n, a ≤ n → n ≤ c → P n := by
  intro n han hnc
  by_cases h : n ≤ b
  · exact h1 n han h
  · exact h2 n (by omega) hnc

/-! ### Part 3: Kernel-verified chunk certificates (82 chunks covering `0 ≤ n ≤ 81119`) -/

section Chunks
set_option maxRecDepth 20000
set_option maxHeartbeats 800000
private lemma c000 : ∀ n, 0 ≤ n → n ≤ 999 → ∀ m, n + 10 ≤ m → F10 m ≠ 4 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 2) (lo := 0) (hi := 999) (m0 := 0) (fuel := 2159) (by decide) n m hlo hhi hmn

private lemma c001 : ∀ n, 1000 ≤ n → n ≤ 1999 → ∀ m, n + 10 ≤ m → F10 m ≠ 4 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 2) (lo := 1000) (hi := 1999) (m0 := 1148) (fuel := 2160) (by decide) n m hlo hhi hmn

private lemma c002 : ∀ n, 2000 ≤ n → n ≤ 2999 → ∀ m, n + 10 ≤ m → F10 m ≠ 4 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 2) (lo := 2000) (hi := 2999) (m0 := 2297) (fuel := 2159) (by decide) n m hlo hhi hmn

private lemma c003 : ∀ n, 3000 ≤ n → n ≤ 3999 → ∀ m, n + 10 ≤ m → F10 m ≠ 4 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 2) (lo := 3000) (hi := 3999) (m0 := 3445) (fuel := 2160) (by decide) n m hlo hhi hmn

private lemma c004 : ∀ n, 4000 ≤ n → n ≤ 4999 → ∀ m, n + 10 ≤ m → F10 m ≠ 4 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 2) (lo := 4000) (hi := 4999) (m0 := 4594) (fuel := 2160) (by decide) n m hlo hhi hmn

private lemma c005 : ∀ n, 5000 ≤ n → n ≤ 5999 → ∀ m, n + 10 ≤ m → F10 m ≠ 4 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 2) (lo := 5000) (hi := 5999) (m0 := 5743) (fuel := 2159) (by decide) n m hlo hhi hmn

private lemma c006 : ∀ n, 6000 ≤ n → n ≤ 6999 → ∀ m, n + 10 ≤ m → F10 m ≠ 4 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 2) (lo := 6000) (hi := 6999) (m0 := 6891) (fuel := 2160) (by decide) n m hlo hhi hmn

private lemma c007 : ∀ n, 7000 ≤ n → n ≤ 7999 → ∀ m, n + 10 ≤ m → F10 m ≠ 4 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 2) (lo := 7000) (hi := 7999) (m0 := 8040) (fuel := 2160) (by decide) n m hlo hhi hmn

private lemma c008 : ∀ n, 8000 ≤ n → n ≤ 8999 → ∀ m, n + 10 ≤ m → F10 m ≠ 4 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 2) (lo := 8000) (hi := 8999) (m0 := 9189) (fuel := 2159) (by decide) n m hlo hhi hmn

private lemma c009 : ∀ n, 9000 ≤ n → n ≤ 9999 → ∀ m, n + 10 ≤ m → F10 m ≠ 4 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 2) (lo := 9000) (hi := 9999) (m0 := 10337) (fuel := 2160) (by decide) n m hlo hhi hmn

private lemma c010 : ∀ n, 10000 ≤ n → n ≤ 10999 → ∀ m, n + 10 ≤ m → F10 m ≠ 4 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 2) (lo := 10000) (hi := 10999) (m0 := 11486) (fuel := 2160) (by decide) n m hlo hhi hmn

private lemma c011 : ∀ n, 11000 ≤ n → n ≤ 11999 → ∀ m, n + 10 ≤ m → F10 m ≠ 4 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 2) (lo := 11000) (hi := 11999) (m0 := 12635) (fuel := 2160) (by decide) n m hlo hhi hmn

private lemma c012 : ∀ n, 12000 ≤ n → n ≤ 12999 → ∀ m, n + 10 ≤ m → F10 m ≠ 4 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 2) (lo := 12000) (hi := 12999) (m0 := 13784) (fuel := 2159) (by decide) n m hlo hhi hmn

private lemma c013 : ∀ n, 13000 ≤ n → n ≤ 13999 → ∀ m, n + 10 ≤ m → F10 m ≠ 4 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 2) (lo := 13000) (hi := 13999) (m0 := 14932) (fuel := 2160) (by decide) n m hlo hhi hmn

private lemma c014 : ∀ n, 14000 ≤ n → n ≤ 14999 → ∀ m, n + 10 ≤ m → F10 m ≠ 4 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 2) (lo := 14000) (hi := 14999) (m0 := 16081) (fuel := 2160) (by decide) n m hlo hhi hmn

private lemma c015 : ∀ n, 15000 ≤ n → n ≤ 15999 → ∀ m, n + 10 ≤ m → F10 m ≠ 4 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 2) (lo := 15000) (hi := 15999) (m0 := 17230) (fuel := 2159) (by decide) n m hlo hhi hmn

private lemma c016 : ∀ n, 16000 ≤ n → n ≤ 16999 → ∀ m, n + 10 ≤ m → F10 m ≠ 4 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 2) (lo := 16000) (hi := 16999) (m0 := 18378) (fuel := 2160) (by decide) n m hlo hhi hmn

private lemma c017 : ∀ n, 17000 ≤ n → n ≤ 17999 → ∀ m, n + 10 ≤ m → F10 m ≠ 4 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 2) (lo := 17000) (hi := 17999) (m0 := 19527) (fuel := 2160) (by decide) n m hlo hhi hmn

private lemma c018 : ∀ n, 18000 ≤ n → n ≤ 18999 → ∀ m, n + 10 ≤ m → F10 m ≠ 4 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 2) (lo := 18000) (hi := 18999) (m0 := 20676) (fuel := 2159) (by decide) n m hlo hhi hmn

private lemma c019 : ∀ n, 19000 ≤ n → n ≤ 19999 → ∀ m, n + 10 ≤ m → F10 m ≠ 4 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 2) (lo := 19000) (hi := 19999) (m0 := 21824) (fuel := 2160) (by decide) n m hlo hhi hmn

private lemma c020 : ∀ n, 20000 ≤ n → n ≤ 20999 → ∀ m, n + 10 ≤ m → F10 m ≠ 4 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 2) (lo := 20000) (hi := 20999) (m0 := 22973) (fuel := 2160) (by decide) n m hlo hhi hmn

private lemma c021 : ∀ n, 21000 ≤ n → n ≤ 21999 → ∀ m, n + 10 ≤ m → F10 m ≠ 4 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 2) (lo := 21000) (hi := 21999) (m0 := 24122) (fuel := 2160) (by decide) n m hlo hhi hmn

private lemma c022 : ∀ n, 22000 ≤ n → n ≤ 22999 → ∀ m, n + 10 ≤ m → F10 m ≠ 4 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 2) (lo := 22000) (hi := 22999) (m0 := 25271) (fuel := 2159) (by decide) n m hlo hhi hmn

private lemma c023 : ∀ n, 23000 ≤ n → n ≤ 23999 → ∀ m, n + 10 ≤ m → F10 m ≠ 4 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 2) (lo := 23000) (hi := 23999) (m0 := 26419) (fuel := 2160) (by decide) n m hlo hhi hmn

private lemma c024 : ∀ n, 24000 ≤ n → n ≤ 24999 → ∀ m, n + 10 ≤ m → F10 m ≠ 4 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 2) (lo := 24000) (hi := 24999) (m0 := 27568) (fuel := 2160) (by decide) n m hlo hhi hmn

private lemma c025 : ∀ n, 25000 ≤ n → n ≤ 25999 → ∀ m, n + 10 ≤ m → F10 m ≠ 4 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 2) (lo := 25000) (hi := 25999) (m0 := 28717) (fuel := 2159) (by decide) n m hlo hhi hmn

private lemma c026 : ∀ n, 26000 ≤ n → n ≤ 26999 → ∀ m, n + 10 ≤ m → F10 m ≠ 4 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 2) (lo := 26000) (hi := 26999) (m0 := 29865) (fuel := 2160) (by decide) n m hlo hhi hmn

private lemma c027 : ∀ n, 27000 ≤ n → n ≤ 27999 → ∀ m, n + 10 ≤ m → F10 m ≠ 4 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 2) (lo := 27000) (hi := 27999) (m0 := 31014) (fuel := 2160) (by decide) n m hlo hhi hmn

private lemma c028 : ∀ n, 28000 ≤ n → n ≤ 28999 → ∀ m, n + 10 ≤ m → F10 m ≠ 4 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 2) (lo := 28000) (hi := 28999) (m0 := 32163) (fuel := 2159) (by decide) n m hlo hhi hmn

private lemma c029 : ∀ n, 29000 ≤ n → n ≤ 29999 → ∀ m, n + 10 ≤ m → F10 m ≠ 4 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 2) (lo := 29000) (hi := 29999) (m0 := 33311) (fuel := 2160) (by decide) n m hlo hhi hmn

private lemma c030 : ∀ n, 30000 ≤ n → n ≤ 30999 → ∀ m, n + 10 ≤ m → F10 m ≠ 4 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 2) (lo := 30000) (hi := 30999) (m0 := 34460) (fuel := 2160) (by decide) n m hlo hhi hmn

private lemma c031 : ∀ n, 31000 ≤ n → n ≤ 31999 → ∀ m, n + 10 ≤ m → F10 m ≠ 4 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 2) (lo := 31000) (hi := 31999) (m0 := 35609) (fuel := 2160) (by decide) n m hlo hhi hmn

private lemma c032 : ∀ n, 32000 ≤ n → n ≤ 32999 → ∀ m, n + 10 ≤ m → F10 m ≠ 4 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 2) (lo := 32000) (hi := 32999) (m0 := 36758) (fuel := 2159) (by decide) n m hlo hhi hmn

private lemma c033 : ∀ n, 33000 ≤ n → n ≤ 33999 → ∀ m, n + 10 ≤ m → F10 m ≠ 4 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 2) (lo := 33000) (hi := 33999) (m0 := 37906) (fuel := 2160) (by decide) n m hlo hhi hmn

private lemma c034 : ∀ n, 34000 ≤ n → n ≤ 34999 → ∀ m, n + 10 ≤ m → F10 m ≠ 4 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 2) (lo := 34000) (hi := 34999) (m0 := 39055) (fuel := 2160) (by decide) n m hlo hhi hmn

private lemma c035 : ∀ n, 35000 ≤ n → n ≤ 35999 → ∀ m, n + 10 ≤ m → F10 m ≠ 4 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 2) (lo := 35000) (hi := 35999) (m0 := 40204) (fuel := 2159) (by decide) n m hlo hhi hmn

private lemma c036 : ∀ n, 36000 ≤ n → n ≤ 36999 → ∀ m, n + 10 ≤ m → F10 m ≠ 4 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 2) (lo := 36000) (hi := 36999) (m0 := 41352) (fuel := 2160) (by decide) n m hlo hhi hmn

private lemma c037 : ∀ n, 37000 ≤ n → n ≤ 37999 → ∀ m, n + 10 ≤ m → F10 m ≠ 4 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 2) (lo := 37000) (hi := 37999) (m0 := 42501) (fuel := 2160) (by decide) n m hlo hhi hmn

private lemma c038 : ∀ n, 38000 ≤ n → n ≤ 38999 → ∀ m, n + 10 ≤ m → F10 m ≠ 4 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 2) (lo := 38000) (hi := 38999) (m0 := 43650) (fuel := 2159) (by decide) n m hlo hhi hmn

private lemma c039 : ∀ n, 39000 ≤ n → n ≤ 39999 → ∀ m, n + 10 ≤ m → F10 m ≠ 4 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 2) (lo := 39000) (hi := 39999) (m0 := 44798) (fuel := 2160) (by decide) n m hlo hhi hmn

private lemma c040 : ∀ n, 40000 ≤ n → n ≤ 40999 → ∀ m, n + 10 ≤ m → F10 m ≠ 4 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 2) (lo := 40000) (hi := 40999) (m0 := 45947) (fuel := 2160) (by decide) n m hlo hhi hmn

private lemma c041 : ∀ n, 41000 ≤ n → n ≤ 41999 → ∀ m, n + 10 ≤ m → F10 m ≠ 4 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 2) (lo := 41000) (hi := 41999) (m0 := 47096) (fuel := 2160) (by decide) n m hlo hhi hmn

private lemma c042 : ∀ n, 42000 ≤ n → n ≤ 42999 → ∀ m, n + 10 ≤ m → F10 m ≠ 4 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 2) (lo := 42000) (hi := 42999) (m0 := 48245) (fuel := 2159) (by decide) n m hlo hhi hmn

private lemma c043 : ∀ n, 43000 ≤ n → n ≤ 43999 → ∀ m, n + 10 ≤ m → F10 m ≠ 4 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 2) (lo := 43000) (hi := 43999) (m0 := 49393) (fuel := 2160) (by decide) n m hlo hhi hmn

private lemma c044 : ∀ n, 44000 ≤ n → n ≤ 44999 → ∀ m, n + 10 ≤ m → F10 m ≠ 4 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 2) (lo := 44000) (hi := 44999) (m0 := 50542) (fuel := 2160) (by decide) n m hlo hhi hmn

private lemma c045 : ∀ n, 45000 ≤ n → n ≤ 45999 → ∀ m, n + 10 ≤ m → F10 m ≠ 4 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 2) (lo := 45000) (hi := 45999) (m0 := 51691) (fuel := 2159) (by decide) n m hlo hhi hmn

private lemma c046 : ∀ n, 46000 ≤ n → n ≤ 46999 → ∀ m, n + 10 ≤ m → F10 m ≠ 4 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 2) (lo := 46000) (hi := 46999) (m0 := 52839) (fuel := 2160) (by decide) n m hlo hhi hmn

private lemma c047 : ∀ n, 47000 ≤ n → n ≤ 47999 → ∀ m, n + 10 ≤ m → F10 m ≠ 4 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 2) (lo := 47000) (hi := 47999) (m0 := 53988) (fuel := 2160) (by decide) n m hlo hhi hmn

private lemma c048 : ∀ n, 48000 ≤ n → n ≤ 48999 → ∀ m, n + 10 ≤ m → F10 m ≠ 4 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 2) (lo := 48000) (hi := 48999) (m0 := 55137) (fuel := 2159) (by decide) n m hlo hhi hmn

private lemma c049 : ∀ n, 49000 ≤ n → n ≤ 49999 → ∀ m, n + 10 ≤ m → F10 m ≠ 4 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 2) (lo := 49000) (hi := 49999) (m0 := 56285) (fuel := 2160) (by decide) n m hlo hhi hmn

private lemma c050 : ∀ n, 50000 ≤ n → n ≤ 50999 → ∀ m, n + 10 ≤ m → F10 m ≠ 4 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 2) (lo := 50000) (hi := 50999) (m0 := 57434) (fuel := 2160) (by decide) n m hlo hhi hmn

private lemma c051 : ∀ n, 51000 ≤ n → n ≤ 51999 → ∀ m, n + 10 ≤ m → F10 m ≠ 4 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 2) (lo := 51000) (hi := 51999) (m0 := 58583) (fuel := 2159) (by decide) n m hlo hhi hmn

private lemma c052 : ∀ n, 52000 ≤ n → n ≤ 52999 → ∀ m, n + 10 ≤ m → F10 m ≠ 4 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 2) (lo := 52000) (hi := 52999) (m0 := 59731) (fuel := 2160) (by decide) n m hlo hhi hmn

private lemma c053 : ∀ n, 53000 ≤ n → n ≤ 53999 → ∀ m, n + 10 ≤ m → F10 m ≠ 4 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 2) (lo := 53000) (hi := 53999) (m0 := 60880) (fuel := 2160) (by decide) n m hlo hhi hmn

private lemma c054 : ∀ n, 54000 ≤ n → n ≤ 54999 → ∀ m, n + 10 ≤ m → F10 m ≠ 4 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 2) (lo := 54000) (hi := 54999) (m0 := 62029) (fuel := 2160) (by decide) n m hlo hhi hmn

private lemma c055 : ∀ n, 55000 ≤ n → n ≤ 55999 → ∀ m, n + 10 ≤ m → F10 m ≠ 4 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 2) (lo := 55000) (hi := 55999) (m0 := 63178) (fuel := 2159) (by decide) n m hlo hhi hmn

private lemma c056 : ∀ n, 56000 ≤ n → n ≤ 56999 → ∀ m, n + 10 ≤ m → F10 m ≠ 4 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 2) (lo := 56000) (hi := 56999) (m0 := 64326) (fuel := 2160) (by decide) n m hlo hhi hmn

private lemma c057 : ∀ n, 57000 ≤ n → n ≤ 57999 → ∀ m, n + 10 ≤ m → F10 m ≠ 4 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 2) (lo := 57000) (hi := 57999) (m0 := 65475) (fuel := 2160) (by decide) n m hlo hhi hmn

private lemma c058 : ∀ n, 58000 ≤ n → n ≤ 58999 → ∀ m, n + 10 ≤ m → F10 m ≠ 4 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 2) (lo := 58000) (hi := 58999) (m0 := 66624) (fuel := 2159) (by decide) n m hlo hhi hmn

private lemma c059 : ∀ n, 59000 ≤ n → n ≤ 59999 → ∀ m, n + 10 ≤ m → F10 m ≠ 4 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 2) (lo := 59000) (hi := 59999) (m0 := 67772) (fuel := 2160) (by decide) n m hlo hhi hmn

private lemma c060 : ∀ n, 60000 ≤ n → n ≤ 60999 → ∀ m, n + 10 ≤ m → F10 m ≠ 4 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 2) (lo := 60000) (hi := 60999) (m0 := 68921) (fuel := 2160) (by decide) n m hlo hhi hmn

private lemma c061 : ∀ n, 61000 ≤ n → n ≤ 61999 → ∀ m, n + 10 ≤ m → F10 m ≠ 4 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 2) (lo := 61000) (hi := 61999) (m0 := 70070) (fuel := 2159) (by decide) n m hlo hhi hmn

private lemma c062 : ∀ n, 62000 ≤ n → n ≤ 62999 → ∀ m, n + 10 ≤ m → F10 m ≠ 4 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 2) (lo := 62000) (hi := 62999) (m0 := 71218) (fuel := 2160) (by decide) n m hlo hhi hmn

private lemma c063 : ∀ n, 63000 ≤ n → n ≤ 63999 → ∀ m, n + 10 ≤ m → F10 m ≠ 4 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 2) (lo := 63000) (hi := 63999) (m0 := 72367) (fuel := 2160) (by decide) n m hlo hhi hmn

private lemma c064 : ∀ n, 64000 ≤ n → n ≤ 64999 → ∀ m, n + 10 ≤ m → F10 m ≠ 4 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 2) (lo := 64000) (hi := 64999) (m0 := 73516) (fuel := 2160) (by decide) n m hlo hhi hmn

private lemma c065 : ∀ n, 65000 ≤ n → n ≤ 65999 → ∀ m, n + 10 ≤ m → F10 m ≠ 4 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 2) (lo := 65000) (hi := 65999) (m0 := 74665) (fuel := 2159) (by decide) n m hlo hhi hmn

private lemma c066 : ∀ n, 66000 ≤ n → n ≤ 66999 → ∀ m, n + 10 ≤ m → F10 m ≠ 4 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 2) (lo := 66000) (hi := 66999) (m0 := 75813) (fuel := 2160) (by decide) n m hlo hhi hmn

private lemma c067 : ∀ n, 67000 ≤ n → n ≤ 67999 → ∀ m, n + 10 ≤ m → F10 m ≠ 4 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 2) (lo := 67000) (hi := 67999) (m0 := 76962) (fuel := 2160) (by decide) n m hlo hhi hmn

private lemma c068 : ∀ n, 68000 ≤ n → n ≤ 68999 → ∀ m, n + 10 ≤ m → F10 m ≠ 4 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 2) (lo := 68000) (hi := 68999) (m0 := 78111) (fuel := 2159) (by decide) n m hlo hhi hmn

private lemma c069 : ∀ n, 69000 ≤ n → n ≤ 69999 → ∀ m, n + 10 ≤ m → F10 m ≠ 4 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 2) (lo := 69000) (hi := 69999) (m0 := 79259) (fuel := 2160) (by decide) n m hlo hhi hmn

private lemma c070 : ∀ n, 70000 ≤ n → n ≤ 70999 → ∀ m, n + 10 ≤ m → F10 m ≠ 4 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 2) (lo := 70000) (hi := 70999) (m0 := 80408) (fuel := 2160) (by decide) n m hlo hhi hmn

private lemma c071 : ∀ n, 71000 ≤ n → n ≤ 71999 → ∀ m, n + 10 ≤ m → F10 m ≠ 4 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 2) (lo := 71000) (hi := 71999) (m0 := 81557) (fuel := 2159) (by decide) n m hlo hhi hmn

private lemma c072 : ∀ n, 72000 ≤ n → n ≤ 72999 → ∀ m, n + 10 ≤ m → F10 m ≠ 4 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 2) (lo := 72000) (hi := 72999) (m0 := 82705) (fuel := 2160) (by decide) n m hlo hhi hmn

private lemma c073 : ∀ n, 73000 ≤ n → n ≤ 73999 → ∀ m, n + 10 ≤ m → F10 m ≠ 4 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 2) (lo := 73000) (hi := 73999) (m0 := 83854) (fuel := 2160) (by decide) n m hlo hhi hmn

private lemma c074 : ∀ n, 74000 ≤ n → n ≤ 74999 → ∀ m, n + 10 ≤ m → F10 m ≠ 4 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 2) (lo := 74000) (hi := 74999) (m0 := 85003) (fuel := 2160) (by decide) n m hlo hhi hmn

private lemma c075 : ∀ n, 75000 ≤ n → n ≤ 75999 → ∀ m, n + 10 ≤ m → F10 m ≠ 4 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 2) (lo := 75000) (hi := 75999) (m0 := 86152) (fuel := 2159) (by decide) n m hlo hhi hmn

private lemma c076 : ∀ n, 76000 ≤ n → n ≤ 76999 → ∀ m, n + 10 ≤ m → F10 m ≠ 4 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 2) (lo := 76000) (hi := 76999) (m0 := 87300) (fuel := 2160) (by decide) n m hlo hhi hmn

private lemma c077 : ∀ n, 77000 ≤ n → n ≤ 77999 → ∀ m, n + 10 ≤ m → F10 m ≠ 4 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 2) (lo := 77000) (hi := 77999) (m0 := 88449) (fuel := 2160) (by decide) n m hlo hhi hmn

private lemma c078 : ∀ n, 78000 ≤ n → n ≤ 78999 → ∀ m, n + 10 ≤ m → F10 m ≠ 4 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 2) (lo := 78000) (hi := 78999) (m0 := 89598) (fuel := 2159) (by decide) n m hlo hhi hmn

private lemma c079 : ∀ n, 79000 ≤ n → n ≤ 79999 → ∀ m, n + 10 ≤ m → F10 m ≠ 4 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 2) (lo := 79000) (hi := 79999) (m0 := 90746) (fuel := 2160) (by decide) n m hlo hhi hmn

private lemma c080 : ∀ n, 80000 ≤ n → n ≤ 80999 → ∀ m, n + 10 ≤ m → F10 m ≠ 4 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 2) (lo := 80000) (hi := 80999) (m0 := 91895) (fuel := 2160) (by decide) n m hlo hhi hmn

private lemma c081 : ∀ n, 81000 ≤ n → n ≤ 81119 → ∀ m, n + 10 ≤ m → F10 m ≠ 4 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 2) (lo := 81000) (hi := 81119) (m0 := 93044) (fuel := 269) (by decide) n m hlo hhi hmn

end Chunks

theorem not_rep_4_k10_nat : ∀ n m : ℕ, n + 10 ≤ m → F10 m ≠ 4 * F10 n := by
  have hAllLLLLLL := range_union c000 c001
  have hAllLLLLL := range_union hAllLLLLLL c002
  have hAllLLLLRL := range_union c003 c004
  have hAllLLLLR := range_union hAllLLLLRL c005
  have hAllLLLL := range_union hAllLLLLL hAllLLLLR
  have hAllLLLRLL := range_union c006 c007
  have hAllLLLRL := range_union hAllLLLRLL c008
  have hAllLLLRR := range_union c009 c010
  have hAllLLLR := range_union hAllLLLRL hAllLLLRR
  have hAllLLL := range_union hAllLLLL hAllLLLR
  have hAllLLRLLL := range_union c011 c012
  have hAllLLRLL := range_union hAllLLRLLL c013
  have hAllLLRLR := range_union c014 c015
  have hAllLLRL := range_union hAllLLRLL hAllLLRLR
  have hAllLLRRLL := range_union c016 c017
  have hAllLLRRL := range_union hAllLLRRLL c018
  have hAllLLRRR := range_union c019 c020
  have hAllLLRR := range_union hAllLLRRL hAllLLRRR
  have hAllLLR := range_union hAllLLRL hAllLLRR
  have hAllLL := range_union hAllLLL hAllLLR
  have hAllLRLLLL := range_union c021 c022
  have hAllLRLLL := range_union hAllLRLLLL c023
  have hAllLRLLR := range_union c024 c025
  have hAllLRLL := range_union hAllLRLLL hAllLRLLR
  have hAllLRLRLL := range_union c026 c027
  have hAllLRLRL := range_union hAllLRLRLL c028
  have hAllLRLRR := range_union c029 c030
  have hAllLRLR := range_union hAllLRLRL hAllLRLRR
  have hAllLRL := range_union hAllLRLL hAllLRLR
  have hAllLRRLLL := range_union c031 c032
  have hAllLRRLL := range_union hAllLRRLLL c033
  have hAllLRRLR := range_union c034 c035
  have hAllLRRL := range_union hAllLRRLL hAllLRRLR
  have hAllLRRRLL := range_union c036 c037
  have hAllLRRRL := range_union hAllLRRRLL c038
  have hAllLRRRR := range_union c039 c040
  have hAllLRRR := range_union hAllLRRRL hAllLRRRR
  have hAllLRR := range_union hAllLRRL hAllLRRR
  have hAllLR := range_union hAllLRL hAllLRR
  have hAllL := range_union hAllLL hAllLR
  have hAllRLLLLL := range_union c041 c042
  have hAllRLLLL := range_union hAllRLLLLL c043
  have hAllRLLLRL := range_union c044 c045
  have hAllRLLLR := range_union hAllRLLLRL c046
  have hAllRLLL := range_union hAllRLLLL hAllRLLLR
  have hAllRLLRLL := range_union c047 c048
  have hAllRLLRL := range_union hAllRLLRLL c049
  have hAllRLLRR := range_union c050 c051
  have hAllRLLR := range_union hAllRLLRL hAllRLLRR
  have hAllRLL := range_union hAllRLLL hAllRLLR
  have hAllRLRLLL := range_union c052 c053
  have hAllRLRLL := range_union hAllRLRLLL c054
  have hAllRLRLR := range_union c055 c056
  have hAllRLRL := range_union hAllRLRLL hAllRLRLR
  have hAllRLRRLL := range_union c057 c058
  have hAllRLRRL := range_union hAllRLRRLL c059
  have hAllRLRRR := range_union c060 c061
  have hAllRLRR := range_union hAllRLRRL hAllRLRRR
  have hAllRLR := range_union hAllRLRL hAllRLRR
  have hAllRL := range_union hAllRLL hAllRLR
  have hAllRRLLLL := range_union c062 c063
  have hAllRRLLL := range_union hAllRRLLLL c064
  have hAllRRLLR := range_union c065 c066
  have hAllRRLL := range_union hAllRRLLL hAllRRLLR
  have hAllRRLRLL := range_union c067 c068
  have hAllRRLRL := range_union hAllRRLRLL c069
  have hAllRRLRR := range_union c070 c071
  have hAllRRLR := range_union hAllRRLRL hAllRRLRR
  have hAllRRL := range_union hAllRRLL hAllRRLR
  have hAllRRRLLL := range_union c072 c073
  have hAllRRRLL := range_union hAllRRRLLL c074
  have hAllRRRLR := range_union c075 c076
  have hAllRRRL := range_union hAllRRRLL hAllRRRLR
  have hAllRRRRLL := range_union c077 c078
  have hAllRRRRL := range_union hAllRRRRLL c079
  have hAllRRRRR := range_union c080 c081
  have hAllRRRR := range_union hAllRRRRL hAllRRRRR
  have hAllRRR := range_union hAllRRRL hAllRRRR
  have hAllRR := range_union hAllRRL hAllRRR
  have hAllR := range_union hAllRL hAllRR
  have hAll := range_union hAllL hAllR
  intro n m hmn heq
  exact hAll n (Nat.zero_le n) (bound_k10_4 (by omega) heq) m hmn heq

theorem not_rep_4_k10 :
    ¬ ∃ᵉ (n : ℕ) (m ≥ n + 10),
      (4 : ℚ) = (∏ i ∈ Finset.Icc (1 : ℕ) 10, ((m : ℚ) + i)) /
        (∏ i ∈ Finset.Icc (1 : ℕ) 10, ((n : ℚ) + i)) := by
  rintro ⟨n, m, hmn, hq⟩
  have hden_pos : (0 : ℚ) < ∏ i ∈ Finset.Icc (1 : ℕ) 10, ((n : ℚ) + i) :=
    Finset.prod_pos fun i hi => by
      have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
      positivity
  rw [eq_div_iff hden_pos.ne'] at hq
  have hnat : 4 * (∏ i ∈ Finset.Icc (1 : ℕ) 10, (n + i)) = ∏ i ∈ Finset.Icc (1 : ℕ) 10, (m + i) := by
    have hcast : ((4 * ∏ i ∈ Finset.Icc (1 : ℕ) 10, (n + i) : ℕ) : ℚ) =
        ((∏ i ∈ Finset.Icc (1 : ℕ) 10, (m + i) : ℕ) : ℚ) := by
      push_cast
      exact hq
    exact Nat.cast_injective hcast
  rw [prod_Icc_ten, prod_Icc_ten] at hnat
  exact not_rep_4_k10_nat n m hmn hnat.symm

#print axioms not_rep_4_k10

end Erdos686K10N4
