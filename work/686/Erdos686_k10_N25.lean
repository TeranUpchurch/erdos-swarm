import Mathlib

/-!
# Erdős Problem 686 — Impossibility at `k = 10` for `N = 25` (`t = 5`)

Self-contained pure-kernel Lean 4 proof (zero `sorry`, zero `axiom`, zero `native_decide`,
zero `rpow`) that `25` cannot be written as
$$
  25 = \frac{\prod_{i=1}^{10} (m + i)}{\prod_{i=1}^{10} (n + i)}
$$
for integers `n : ℕ` and `m ≥ n + 10`.

1. `bound_k10_25`: pure-`ℤ` Kovač expansion (`G₁₀(X)² - 65536 F₁₀(m) = R₁₀(X)`) using
   `X² < 2 Y² + 81` gives `n ≤ 202807`.
2. `sweep10` + `sweep10_sound`: cached-product monotonic two-pointer sweep verified across
   203 independent chunks of size `1000` (max fuel `2391`).
-/

namespace Erdos686K10N25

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

/-! ### Part 1: Pure-integer Kovač bound `n ≤ 202807` -/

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
theorem bound_k10_25 {n m : ℕ} (hmn : n < m) (heq : F10 m = 25 * F10 n) :
    n ≤ 202807 := by
  by_cases hn0 : n = 0
  · omega
  set X : ℤ := 2 * (m : ℤ) + 11
  set Y : ℤ := 2 * (n : ℤ) + 11
  have hY : 11 ≤ Y := by omega
  have hY11 : 11 ≤ Y := by omega
  have hX : 13 ≤ X := by omega
  have hX11 : 11 ≤ X := by omega
  have hXY : Y < X := by omega
  have hH : H10 X = 25 * H10 Y := by
    have h1024 := congrArg (fun k : ℕ => (1024 * k : ℤ)) heq
    push_cast at h1024
    linarith [H10_eq_1024_F10 m, H10_eq_1024_F10 n]
  have hFac : (G10 X - 5 * G10 Y) * (G10 X + 5 * G10 Y) =
      R10 X - 25 * R10 Y := by
    have h1 := G10_sq_sub_64_H10 X
    have h2 := G10_sq_sub_64_H10 Y
    linear_combination h1 - 25 * h2 + 64 * hH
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
  have hX2 : 1 * X ^ 2 < 2 * Y ^ 2 + 81 := by
    have hpow5 : (X ^ 2 - 81) ^ 5 < (2 * Y ^ 2) ^ 5 := by
      calc (X ^ 2 - 81) ^ 5
          ≤ H10 X := hlow
        _ = 25 * H10 Y := hH
        _ < 25 * Y ^ 10 := mul_lt_mul_of_pos_left hHY_lt (by norm_num)
        _ < 32 * Y ^ 10 := by nlinarith [pow_pos hY2_pos 5]
        _ = (2 * Y ^ 2) ^ 5 := by ring
    by_contra h
    push_neg at h
    have hge : 2 * Y ^ 2 ≤ X ^ 2 - 81 := by linarith
    have := pow_le_pow_left₀ (by positivity) hge 5
    linarith
  -- Show R10 X - 25 * R10 Y < 0 using X² < 2 Y² + 81 and X² ≥ Y².
  have hRHS_neg : R10 X - 25 * R10 Y < 0 := by
    set w : ℤ := Y ^ 2
    have hw : 121 ≤ w := by nlinarith
    have hX2_ge : w ≤ X ^ 2 := by nlinarith
    have hX4 : (1 : ℤ) ^ 2 * X ^ 4 ≤ (2 * w + 81) ^ 2 := by
      have hnonneg : 0 ≤ (1 : ℤ) * X ^ 2 := by nlinarith
      have hle : (1 : ℤ) * X ^ 2 ≤ 2 * w + 81 := by linarith
      calc (1 : ℤ) ^ 2 * X ^ 4
          = ((1 : ℤ) * X ^ 2) ^ 2 := by ring
        _ ≤ (2 * w + 81) ^ 2 := pow_le_pow_left₀ hnonneg hle 2
    have hquad : (1 : ℤ) ^ 2 * (R10 X - 25 * R10 Y) ≤
        -13629000 * w ^ 2 + 341253000 * w + 2886402600 := by
      have hdef : (1 : ℤ) ^ 2 * (R10 X - 25 * R10 Y) =
          649000 * ((1 : ℤ) ^ 2 * X ^ 4) - 5457375 * (1 : ℤ) ^ 2 * X ^ 2 +
            57153600 * (1 : ℤ) ^ 2 - 25 * (1 : ℤ) ^ 2 * R10 Y := by
        unfold R10; ring
      have hR10Y : R10 Y = 649000 * w ^ 2 - 5457375 * w + 57153600 := by
        unfold R10; ring
      nlinarith
    have hq_neg : -13629000 * w ^ 2 + 341253000 * w + 2886402600 < 0 := by
      set s : ℤ := w - 121
      have hs : 0 ≤ s := by linarith
      have hid : -13629000 * w ^ 2 + 341253000 * w + 2886402600 =
          -13629000 * s ^ 2 + -2956965000 * s + -155364173400 := by
        have hw_eq : w = s + 121 := by linarith
        rw [hw_eq]; ring
      rw [hid]
      nlinarith [sq_nonneg s]
    nlinarith
  have hGY_pos : 0 < G10 Y := G10_pos hY11
  have hGX_pos : 0 < G10 X := G10_pos hX11
  have hsum_pos : 0 < G10 X + 5 * G10 Y := by linarith
  have hΔ_neg : G10 X - 5 * G10 Y < 0 := by
    by_contra h
    push_neg at h
    have := mul_nonneg h hsum_pos.le
    linarith [hFac, hRHS_neg]
  have hΔ_le : G10 X - 5 * G10 Y ≤ -1 := by omega
  have hbound_T : 5 * G10 Y < 25 * R10 Y := by
    have h1 : G10 X + 5 * G10 Y ≤ -(G10 X - 5 * G10 Y) * (G10 X + 5 * G10 Y) := by nlinarith
    have h2 : -(G10 X - 5 * G10 Y) * (G10 X + 5 * G10 Y) = 25 * R10 Y - R10 X := by
      linarith [hFac]
    linarith [R10_pos X]
  have hbound : G10 Y < 5 * R10 Y := by linarith
  suffices hY_le : Y ≤ 405625 by omega
  by_contra h
  push_neg at h
  have hstep : 1 ≤ Y - 405625 := by omega
  have hlead : 8 * Y ^ 4 ≤ Y ^ 4 * (8 * Y - 3245000) := by
    have hY4_nn : 0 ≤ Y ^ 4 := by nlinarith
    calc 8 * Y ^ 4 = Y ^ 4 * 8 := by ring
      _ ≤ Y ^ 4 * (8 * Y - 3245000) := mul_le_mul_of_nonneg_left (by linarith) hY4_nn
  have hY2_pos2 : 0 < Y ^ 2 := by nlinarith
  have hY3_pos : 0 < Y ^ 3 := by
    have : Y ^ 3 = Y ^ 2 * Y := by ring
    rw [this]; exact mul_pos hY2_pos2 (by linarith)
  have hsub1 : 660 * Y ^ 3 < Y ^ 4 := by
    have : Y ^ 4 = Y * Y ^ 3 := by ring
    rw [this]
    exact mul_lt_mul_of_pos_right (by linarith) hY3_pos
  have hsub2 : 285768000 < Y ^ 4 := by
    have h2 : (405625 : ℤ) ^ 2 < Y ^ 2 := by nlinarith
    have h4 : ((405625 : ℤ) ^ 2) ^ 2 < (Y ^ 2) ^ 2 := by nlinarith
    have : (Y ^ 2) ^ 2 = Y ^ 4 := by ring
    linarith
  have hgt : 5 * R10 Y < G10 Y := by
    have hY4_nn : 0 ≤ Y ^ 4 := by positivity
    have hpos_m : 0 ≤ 5457375 * 5 * Y ^ 2 := by positivity
    have hpos_c : 0 ≤ 7887 * Y := by positivity
    have hexp : G10 Y - 5 * R10 Y =
        Y ^ 4 * (8 * Y - 3245000) - 660 * Y ^ 3 + 5457375 * 5 * Y ^ 2 + 7887 * Y - 285768000 := by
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

/-! ### Part 3: Kernel-verified chunk certificates (203 chunks covering `0 ≤ n ≤ 202807`) -/

section Chunks
set_option maxRecDepth 20000
set_option maxHeartbeats 800000
private lemma c000 : ∀ n, 0 ≤ n → n ≤ 999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 0) (hi := 999) (m0 := 0) (fuel := 2391) (by decide) n m hlo hhi hmn

private lemma c001 : ∀ n, 1000 ≤ n → n ≤ 1999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 1000) (hi := 1999) (m0 := 1380) (fuel := 2391) (by decide) n m hlo hhi hmn

private lemma c002 : ∀ n, 2000 ≤ n → n ≤ 2999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 2000) (hi := 2999) (m0 := 2760) (fuel := 2390) (by decide) n m hlo hhi hmn

private lemma c003 : ∀ n, 3000 ≤ n → n ≤ 3999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 3000) (hi := 3999) (m0 := 4139) (fuel := 2391) (by decide) n m hlo hhi hmn

private lemma c004 : ∀ n, 4000 ≤ n → n ≤ 4999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 4000) (hi := 4999) (m0 := 5519) (fuel := 2391) (by decide) n m hlo hhi hmn

private lemma c005 : ∀ n, 5000 ≤ n → n ≤ 5999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 5000) (hi := 5999) (m0 := 6899) (fuel := 2391) (by decide) n m hlo hhi hmn

private lemma c006 : ∀ n, 6000 ≤ n → n ≤ 6999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 6000) (hi := 6999) (m0 := 8279) (fuel := 2390) (by decide) n m hlo hhi hmn

private lemma c007 : ∀ n, 7000 ≤ n → n ≤ 7999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 7000) (hi := 7999) (m0 := 9658) (fuel := 2391) (by decide) n m hlo hhi hmn

private lemma c008 : ∀ n, 8000 ≤ n → n ≤ 8999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 8000) (hi := 8999) (m0 := 11038) (fuel := 2391) (by decide) n m hlo hhi hmn

private lemma c009 : ∀ n, 9000 ≤ n → n ≤ 9999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 9000) (hi := 9999) (m0 := 12418) (fuel := 2391) (by decide) n m hlo hhi hmn

private lemma c010 : ∀ n, 10000 ≤ n → n ≤ 10999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 10000) (hi := 10999) (m0 := 13798) (fuel := 2390) (by decide) n m hlo hhi hmn

private lemma c011 : ∀ n, 11000 ≤ n → n ≤ 11999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 11000) (hi := 11999) (m0 := 15177) (fuel := 2391) (by decide) n m hlo hhi hmn

private lemma c012 : ∀ n, 12000 ≤ n → n ≤ 12999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 12000) (hi := 12999) (m0 := 16557) (fuel := 2391) (by decide) n m hlo hhi hmn

private lemma c013 : ∀ n, 13000 ≤ n → n ≤ 13999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 13000) (hi := 13999) (m0 := 17937) (fuel := 2390) (by decide) n m hlo hhi hmn

private lemma c014 : ∀ n, 14000 ≤ n → n ≤ 14999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 14000) (hi := 14999) (m0 := 19316) (fuel := 2391) (by decide) n m hlo hhi hmn

private lemma c015 : ∀ n, 15000 ≤ n → n ≤ 15999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 15000) (hi := 15999) (m0 := 20696) (fuel := 2391) (by decide) n m hlo hhi hmn

private lemma c016 : ∀ n, 16000 ≤ n → n ≤ 16999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 16000) (hi := 16999) (m0 := 22076) (fuel := 2391) (by decide) n m hlo hhi hmn

private lemma c017 : ∀ n, 17000 ≤ n → n ≤ 17999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 17000) (hi := 17999) (m0 := 23456) (fuel := 2390) (by decide) n m hlo hhi hmn

private lemma c018 : ∀ n, 18000 ≤ n → n ≤ 18999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 18000) (hi := 18999) (m0 := 24835) (fuel := 2391) (by decide) n m hlo hhi hmn

private lemma c019 : ∀ n, 19000 ≤ n → n ≤ 19999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 19000) (hi := 19999) (m0 := 26215) (fuel := 2391) (by decide) n m hlo hhi hmn

private lemma c020 : ∀ n, 20000 ≤ n → n ≤ 20999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 20000) (hi := 20999) (m0 := 27595) (fuel := 2391) (by decide) n m hlo hhi hmn

private lemma c021 : ∀ n, 21000 ≤ n → n ≤ 21999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 21000) (hi := 21999) (m0 := 28975) (fuel := 2390) (by decide) n m hlo hhi hmn

private lemma c022 : ∀ n, 22000 ≤ n → n ≤ 22999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 22000) (hi := 22999) (m0 := 30354) (fuel := 2391) (by decide) n m hlo hhi hmn

private lemma c023 : ∀ n, 23000 ≤ n → n ≤ 23999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 23000) (hi := 23999) (m0 := 31734) (fuel := 2391) (by decide) n m hlo hhi hmn

private lemma c024 : ∀ n, 24000 ≤ n → n ≤ 24999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 24000) (hi := 24999) (m0 := 33114) (fuel := 2390) (by decide) n m hlo hhi hmn

private lemma c025 : ∀ n, 25000 ≤ n → n ≤ 25999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 25000) (hi := 25999) (m0 := 34493) (fuel := 2391) (by decide) n m hlo hhi hmn

private lemma c026 : ∀ n, 26000 ≤ n → n ≤ 26999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 26000) (hi := 26999) (m0 := 35873) (fuel := 2391) (by decide) n m hlo hhi hmn

private lemma c027 : ∀ n, 27000 ≤ n → n ≤ 27999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 27000) (hi := 27999) (m0 := 37253) (fuel := 2391) (by decide) n m hlo hhi hmn

private lemma c028 : ∀ n, 28000 ≤ n → n ≤ 28999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 28000) (hi := 28999) (m0 := 38633) (fuel := 2390) (by decide) n m hlo hhi hmn

private lemma c029 : ∀ n, 29000 ≤ n → n ≤ 29999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 29000) (hi := 29999) (m0 := 40012) (fuel := 2391) (by decide) n m hlo hhi hmn

private lemma c030 : ∀ n, 30000 ≤ n → n ≤ 30999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 30000) (hi := 30999) (m0 := 41392) (fuel := 2391) (by decide) n m hlo hhi hmn

private lemma c031 : ∀ n, 31000 ≤ n → n ≤ 31999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 31000) (hi := 31999) (m0 := 42772) (fuel := 2391) (by decide) n m hlo hhi hmn

private lemma c032 : ∀ n, 32000 ≤ n → n ≤ 32999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 32000) (hi := 32999) (m0 := 44152) (fuel := 2390) (by decide) n m hlo hhi hmn

private lemma c033 : ∀ n, 33000 ≤ n → n ≤ 33999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 33000) (hi := 33999) (m0 := 45531) (fuel := 2391) (by decide) n m hlo hhi hmn

private lemma c034 : ∀ n, 34000 ≤ n → n ≤ 34999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 34000) (hi := 34999) (m0 := 46911) (fuel := 2391) (by decide) n m hlo hhi hmn

private lemma c035 : ∀ n, 35000 ≤ n → n ≤ 35999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 35000) (hi := 35999) (m0 := 48291) (fuel := 2390) (by decide) n m hlo hhi hmn

private lemma c036 : ∀ n, 36000 ≤ n → n ≤ 36999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 36000) (hi := 36999) (m0 := 49670) (fuel := 2391) (by decide) n m hlo hhi hmn

private lemma c037 : ∀ n, 37000 ≤ n → n ≤ 37999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 37000) (hi := 37999) (m0 := 51050) (fuel := 2391) (by decide) n m hlo hhi hmn

private lemma c038 : ∀ n, 38000 ≤ n → n ≤ 38999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 38000) (hi := 38999) (m0 := 52430) (fuel := 2391) (by decide) n m hlo hhi hmn

private lemma c039 : ∀ n, 39000 ≤ n → n ≤ 39999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 39000) (hi := 39999) (m0 := 53810) (fuel := 2390) (by decide) n m hlo hhi hmn

private lemma c040 : ∀ n, 40000 ≤ n → n ≤ 40999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 40000) (hi := 40999) (m0 := 55189) (fuel := 2391) (by decide) n m hlo hhi hmn

private lemma c041 : ∀ n, 41000 ≤ n → n ≤ 41999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 41000) (hi := 41999) (m0 := 56569) (fuel := 2391) (by decide) n m hlo hhi hmn

private lemma c042 : ∀ n, 42000 ≤ n → n ≤ 42999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 42000) (hi := 42999) (m0 := 57949) (fuel := 2391) (by decide) n m hlo hhi hmn

private lemma c043 : ∀ n, 43000 ≤ n → n ≤ 43999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 43000) (hi := 43999) (m0 := 59329) (fuel := 2390) (by decide) n m hlo hhi hmn

private lemma c044 : ∀ n, 44000 ≤ n → n ≤ 44999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 44000) (hi := 44999) (m0 := 60708) (fuel := 2391) (by decide) n m hlo hhi hmn

private lemma c045 : ∀ n, 45000 ≤ n → n ≤ 45999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 45000) (hi := 45999) (m0 := 62088) (fuel := 2391) (by decide) n m hlo hhi hmn

private lemma c046 : ∀ n, 46000 ≤ n → n ≤ 46999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 46000) (hi := 46999) (m0 := 63468) (fuel := 2391) (by decide) n m hlo hhi hmn

private lemma c047 : ∀ n, 47000 ≤ n → n ≤ 47999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 47000) (hi := 47999) (m0 := 64848) (fuel := 2390) (by decide) n m hlo hhi hmn

private lemma c048 : ∀ n, 48000 ≤ n → n ≤ 48999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 48000) (hi := 48999) (m0 := 66227) (fuel := 2391) (by decide) n m hlo hhi hmn

private lemma c049 : ∀ n, 49000 ≤ n → n ≤ 49999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 49000) (hi := 49999) (m0 := 67607) (fuel := 2391) (by decide) n m hlo hhi hmn

private lemma c050 : ∀ n, 50000 ≤ n → n ≤ 50999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 50000) (hi := 50999) (m0 := 68987) (fuel := 2390) (by decide) n m hlo hhi hmn

private lemma c051 : ∀ n, 51000 ≤ n → n ≤ 51999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 51000) (hi := 51999) (m0 := 70366) (fuel := 2391) (by decide) n m hlo hhi hmn

private lemma c052 : ∀ n, 52000 ≤ n → n ≤ 52999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 52000) (hi := 52999) (m0 := 71746) (fuel := 2391) (by decide) n m hlo hhi hmn

private lemma c053 : ∀ n, 53000 ≤ n → n ≤ 53999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 53000) (hi := 53999) (m0 := 73126) (fuel := 2391) (by decide) n m hlo hhi hmn

private lemma c054 : ∀ n, 54000 ≤ n → n ≤ 54999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 54000) (hi := 54999) (m0 := 74506) (fuel := 2390) (by decide) n m hlo hhi hmn

private lemma c055 : ∀ n, 55000 ≤ n → n ≤ 55999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 55000) (hi := 55999) (m0 := 75885) (fuel := 2391) (by decide) n m hlo hhi hmn

private lemma c056 : ∀ n, 56000 ≤ n → n ≤ 56999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 56000) (hi := 56999) (m0 := 77265) (fuel := 2391) (by decide) n m hlo hhi hmn

private lemma c057 : ∀ n, 57000 ≤ n → n ≤ 57999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 57000) (hi := 57999) (m0 := 78645) (fuel := 2391) (by decide) n m hlo hhi hmn

private lemma c058 : ∀ n, 58000 ≤ n → n ≤ 58999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 58000) (hi := 58999) (m0 := 80025) (fuel := 2390) (by decide) n m hlo hhi hmn

private lemma c059 : ∀ n, 59000 ≤ n → n ≤ 59999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 59000) (hi := 59999) (m0 := 81404) (fuel := 2391) (by decide) n m hlo hhi hmn

private lemma c060 : ∀ n, 60000 ≤ n → n ≤ 60999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 60000) (hi := 60999) (m0 := 82784) (fuel := 2391) (by decide) n m hlo hhi hmn

private lemma c061 : ∀ n, 61000 ≤ n → n ≤ 61999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 61000) (hi := 61999) (m0 := 84164) (fuel := 2390) (by decide) n m hlo hhi hmn

private lemma c062 : ∀ n, 62000 ≤ n → n ≤ 62999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 62000) (hi := 62999) (m0 := 85543) (fuel := 2391) (by decide) n m hlo hhi hmn

private lemma c063 : ∀ n, 63000 ≤ n → n ≤ 63999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 63000) (hi := 63999) (m0 := 86923) (fuel := 2391) (by decide) n m hlo hhi hmn

private lemma c064 : ∀ n, 64000 ≤ n → n ≤ 64999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 64000) (hi := 64999) (m0 := 88303) (fuel := 2391) (by decide) n m hlo hhi hmn

private lemma c065 : ∀ n, 65000 ≤ n → n ≤ 65999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 65000) (hi := 65999) (m0 := 89683) (fuel := 2390) (by decide) n m hlo hhi hmn

private lemma c066 : ∀ n, 66000 ≤ n → n ≤ 66999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 66000) (hi := 66999) (m0 := 91062) (fuel := 2391) (by decide) n m hlo hhi hmn

private lemma c067 : ∀ n, 67000 ≤ n → n ≤ 67999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 67000) (hi := 67999) (m0 := 92442) (fuel := 2391) (by decide) n m hlo hhi hmn

private lemma c068 : ∀ n, 68000 ≤ n → n ≤ 68999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 68000) (hi := 68999) (m0 := 93822) (fuel := 2391) (by decide) n m hlo hhi hmn

private lemma c069 : ∀ n, 69000 ≤ n → n ≤ 69999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 69000) (hi := 69999) (m0 := 95202) (fuel := 2390) (by decide) n m hlo hhi hmn

private lemma c070 : ∀ n, 70000 ≤ n → n ≤ 70999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 70000) (hi := 70999) (m0 := 96581) (fuel := 2391) (by decide) n m hlo hhi hmn

private lemma c071 : ∀ n, 71000 ≤ n → n ≤ 71999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 71000) (hi := 71999) (m0 := 97961) (fuel := 2391) (by decide) n m hlo hhi hmn

private lemma c072 : ∀ n, 72000 ≤ n → n ≤ 72999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 72000) (hi := 72999) (m0 := 99341) (fuel := 2390) (by decide) n m hlo hhi hmn

private lemma c073 : ∀ n, 73000 ≤ n → n ≤ 73999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 73000) (hi := 73999) (m0 := 100720) (fuel := 2391) (by decide) n m hlo hhi hmn

private lemma c074 : ∀ n, 74000 ≤ n → n ≤ 74999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 74000) (hi := 74999) (m0 := 102100) (fuel := 2391) (by decide) n m hlo hhi hmn

private lemma c075 : ∀ n, 75000 ≤ n → n ≤ 75999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 75000) (hi := 75999) (m0 := 103480) (fuel := 2391) (by decide) n m hlo hhi hmn

private lemma c076 : ∀ n, 76000 ≤ n → n ≤ 76999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 76000) (hi := 76999) (m0 := 104860) (fuel := 2390) (by decide) n m hlo hhi hmn

private lemma c077 : ∀ n, 77000 ≤ n → n ≤ 77999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 77000) (hi := 77999) (m0 := 106239) (fuel := 2391) (by decide) n m hlo hhi hmn

private lemma c078 : ∀ n, 78000 ≤ n → n ≤ 78999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 78000) (hi := 78999) (m0 := 107619) (fuel := 2391) (by decide) n m hlo hhi hmn

private lemma c079 : ∀ n, 79000 ≤ n → n ≤ 79999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 79000) (hi := 79999) (m0 := 108999) (fuel := 2391) (by decide) n m hlo hhi hmn

private lemma c080 : ∀ n, 80000 ≤ n → n ≤ 80999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 80000) (hi := 80999) (m0 := 110379) (fuel := 2390) (by decide) n m hlo hhi hmn

private lemma c081 : ∀ n, 81000 ≤ n → n ≤ 81999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 81000) (hi := 81999) (m0 := 111758) (fuel := 2391) (by decide) n m hlo hhi hmn

private lemma c082 : ∀ n, 82000 ≤ n → n ≤ 82999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 82000) (hi := 82999) (m0 := 113138) (fuel := 2391) (by decide) n m hlo hhi hmn

private lemma c083 : ∀ n, 83000 ≤ n → n ≤ 83999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 83000) (hi := 83999) (m0 := 114518) (fuel := 2391) (by decide) n m hlo hhi hmn

private lemma c084 : ∀ n, 84000 ≤ n → n ≤ 84999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 84000) (hi := 84999) (m0 := 115898) (fuel := 2390) (by decide) n m hlo hhi hmn

private lemma c085 : ∀ n, 85000 ≤ n → n ≤ 85999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 85000) (hi := 85999) (m0 := 117277) (fuel := 2391) (by decide) n m hlo hhi hmn

private lemma c086 : ∀ n, 86000 ≤ n → n ≤ 86999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 86000) (hi := 86999) (m0 := 118657) (fuel := 2391) (by decide) n m hlo hhi hmn

private lemma c087 : ∀ n, 87000 ≤ n → n ≤ 87999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 87000) (hi := 87999) (m0 := 120037) (fuel := 2390) (by decide) n m hlo hhi hmn

private lemma c088 : ∀ n, 88000 ≤ n → n ≤ 88999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 88000) (hi := 88999) (m0 := 121416) (fuel := 2391) (by decide) n m hlo hhi hmn

private lemma c089 : ∀ n, 89000 ≤ n → n ≤ 89999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 89000) (hi := 89999) (m0 := 122796) (fuel := 2391) (by decide) n m hlo hhi hmn

private lemma c090 : ∀ n, 90000 ≤ n → n ≤ 90999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 90000) (hi := 90999) (m0 := 124176) (fuel := 2391) (by decide) n m hlo hhi hmn

private lemma c091 : ∀ n, 91000 ≤ n → n ≤ 91999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 91000) (hi := 91999) (m0 := 125556) (fuel := 2390) (by decide) n m hlo hhi hmn

private lemma c092 : ∀ n, 92000 ≤ n → n ≤ 92999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 92000) (hi := 92999) (m0 := 126935) (fuel := 2391) (by decide) n m hlo hhi hmn

private lemma c093 : ∀ n, 93000 ≤ n → n ≤ 93999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 93000) (hi := 93999) (m0 := 128315) (fuel := 2391) (by decide) n m hlo hhi hmn

private lemma c094 : ∀ n, 94000 ≤ n → n ≤ 94999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 94000) (hi := 94999) (m0 := 129695) (fuel := 2391) (by decide) n m hlo hhi hmn

private lemma c095 : ∀ n, 95000 ≤ n → n ≤ 95999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 95000) (hi := 95999) (m0 := 131075) (fuel := 2390) (by decide) n m hlo hhi hmn

private lemma c096 : ∀ n, 96000 ≤ n → n ≤ 96999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 96000) (hi := 96999) (m0 := 132454) (fuel := 2391) (by decide) n m hlo hhi hmn

private lemma c097 : ∀ n, 97000 ≤ n → n ≤ 97999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 97000) (hi := 97999) (m0 := 133834) (fuel := 2391) (by decide) n m hlo hhi hmn

private lemma c098 : ∀ n, 98000 ≤ n → n ≤ 98999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 98000) (hi := 98999) (m0 := 135214) (fuel := 2390) (by decide) n m hlo hhi hmn

private lemma c099 : ∀ n, 99000 ≤ n → n ≤ 99999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 99000) (hi := 99999) (m0 := 136593) (fuel := 2391) (by decide) n m hlo hhi hmn

private lemma c100 : ∀ n, 100000 ≤ n → n ≤ 100999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 100000) (hi := 100999) (m0 := 137973) (fuel := 2391) (by decide) n m hlo hhi hmn

private lemma c101 : ∀ n, 101000 ≤ n → n ≤ 101999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 101000) (hi := 101999) (m0 := 139353) (fuel := 2391) (by decide) n m hlo hhi hmn

private lemma c102 : ∀ n, 102000 ≤ n → n ≤ 102999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 102000) (hi := 102999) (m0 := 140733) (fuel := 2390) (by decide) n m hlo hhi hmn

private lemma c103 : ∀ n, 103000 ≤ n → n ≤ 103999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 103000) (hi := 103999) (m0 := 142112) (fuel := 2391) (by decide) n m hlo hhi hmn

private lemma c104 : ∀ n, 104000 ≤ n → n ≤ 104999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 104000) (hi := 104999) (m0 := 143492) (fuel := 2391) (by decide) n m hlo hhi hmn

private lemma c105 : ∀ n, 105000 ≤ n → n ≤ 105999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 105000) (hi := 105999) (m0 := 144872) (fuel := 2391) (by decide) n m hlo hhi hmn

private lemma c106 : ∀ n, 106000 ≤ n → n ≤ 106999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 106000) (hi := 106999) (m0 := 146252) (fuel := 2390) (by decide) n m hlo hhi hmn

private lemma c107 : ∀ n, 107000 ≤ n → n ≤ 107999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 107000) (hi := 107999) (m0 := 147631) (fuel := 2391) (by decide) n m hlo hhi hmn

private lemma c108 : ∀ n, 108000 ≤ n → n ≤ 108999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 108000) (hi := 108999) (m0 := 149011) (fuel := 2391) (by decide) n m hlo hhi hmn

private lemma c109 : ∀ n, 109000 ≤ n → n ≤ 109999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 109000) (hi := 109999) (m0 := 150391) (fuel := 2390) (by decide) n m hlo hhi hmn

private lemma c110 : ∀ n, 110000 ≤ n → n ≤ 110999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 110000) (hi := 110999) (m0 := 151770) (fuel := 2391) (by decide) n m hlo hhi hmn

private lemma c111 : ∀ n, 111000 ≤ n → n ≤ 111999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 111000) (hi := 111999) (m0 := 153150) (fuel := 2391) (by decide) n m hlo hhi hmn

private lemma c112 : ∀ n, 112000 ≤ n → n ≤ 112999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 112000) (hi := 112999) (m0 := 154530) (fuel := 2391) (by decide) n m hlo hhi hmn

private lemma c113 : ∀ n, 113000 ≤ n → n ≤ 113999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 113000) (hi := 113999) (m0 := 155910) (fuel := 2390) (by decide) n m hlo hhi hmn

private lemma c114 : ∀ n, 114000 ≤ n → n ≤ 114999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 114000) (hi := 114999) (m0 := 157289) (fuel := 2391) (by decide) n m hlo hhi hmn

private lemma c115 : ∀ n, 115000 ≤ n → n ≤ 115999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 115000) (hi := 115999) (m0 := 158669) (fuel := 2391) (by decide) n m hlo hhi hmn

private lemma c116 : ∀ n, 116000 ≤ n → n ≤ 116999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 116000) (hi := 116999) (m0 := 160049) (fuel := 2391) (by decide) n m hlo hhi hmn

private lemma c117 : ∀ n, 117000 ≤ n → n ≤ 117999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 117000) (hi := 117999) (m0 := 161429) (fuel := 2390) (by decide) n m hlo hhi hmn

private lemma c118 : ∀ n, 118000 ≤ n → n ≤ 118999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 118000) (hi := 118999) (m0 := 162808) (fuel := 2391) (by decide) n m hlo hhi hmn

private lemma c119 : ∀ n, 119000 ≤ n → n ≤ 119999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 119000) (hi := 119999) (m0 := 164188) (fuel := 2391) (by decide) n m hlo hhi hmn

private lemma c120 : ∀ n, 120000 ≤ n → n ≤ 120999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 120000) (hi := 120999) (m0 := 165568) (fuel := 2390) (by decide) n m hlo hhi hmn

private lemma c121 : ∀ n, 121000 ≤ n → n ≤ 121999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 121000) (hi := 121999) (m0 := 166947) (fuel := 2391) (by decide) n m hlo hhi hmn

private lemma c122 : ∀ n, 122000 ≤ n → n ≤ 122999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 122000) (hi := 122999) (m0 := 168327) (fuel := 2391) (by decide) n m hlo hhi hmn

private lemma c123 : ∀ n, 123000 ≤ n → n ≤ 123999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 123000) (hi := 123999) (m0 := 169707) (fuel := 2391) (by decide) n m hlo hhi hmn

private lemma c124 : ∀ n, 124000 ≤ n → n ≤ 124999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 124000) (hi := 124999) (m0 := 171087) (fuel := 2390) (by decide) n m hlo hhi hmn

private lemma c125 : ∀ n, 125000 ≤ n → n ≤ 125999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 125000) (hi := 125999) (m0 := 172466) (fuel := 2391) (by decide) n m hlo hhi hmn

private lemma c126 : ∀ n, 126000 ≤ n → n ≤ 126999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 126000) (hi := 126999) (m0 := 173846) (fuel := 2391) (by decide) n m hlo hhi hmn

private lemma c127 : ∀ n, 127000 ≤ n → n ≤ 127999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 127000) (hi := 127999) (m0 := 175226) (fuel := 2391) (by decide) n m hlo hhi hmn

private lemma c128 : ∀ n, 128000 ≤ n → n ≤ 128999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 128000) (hi := 128999) (m0 := 176606) (fuel := 2390) (by decide) n m hlo hhi hmn

private lemma c129 : ∀ n, 129000 ≤ n → n ≤ 129999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 129000) (hi := 129999) (m0 := 177985) (fuel := 2391) (by decide) n m hlo hhi hmn

private lemma c130 : ∀ n, 130000 ≤ n → n ≤ 130999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 130000) (hi := 130999) (m0 := 179365) (fuel := 2391) (by decide) n m hlo hhi hmn

private lemma c131 : ∀ n, 131000 ≤ n → n ≤ 131999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 131000) (hi := 131999) (m0 := 180745) (fuel := 2391) (by decide) n m hlo hhi hmn

private lemma c132 : ∀ n, 132000 ≤ n → n ≤ 132999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 132000) (hi := 132999) (m0 := 182125) (fuel := 2390) (by decide) n m hlo hhi hmn

private lemma c133 : ∀ n, 133000 ≤ n → n ≤ 133999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 133000) (hi := 133999) (m0 := 183504) (fuel := 2391) (by decide) n m hlo hhi hmn

private lemma c134 : ∀ n, 134000 ≤ n → n ≤ 134999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 134000) (hi := 134999) (m0 := 184884) (fuel := 2391) (by decide) n m hlo hhi hmn

private lemma c135 : ∀ n, 135000 ≤ n → n ≤ 135999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 135000) (hi := 135999) (m0 := 186264) (fuel := 2390) (by decide) n m hlo hhi hmn

private lemma c136 : ∀ n, 136000 ≤ n → n ≤ 136999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 136000) (hi := 136999) (m0 := 187643) (fuel := 2391) (by decide) n m hlo hhi hmn

private lemma c137 : ∀ n, 137000 ≤ n → n ≤ 137999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 137000) (hi := 137999) (m0 := 189023) (fuel := 2391) (by decide) n m hlo hhi hmn

private lemma c138 : ∀ n, 138000 ≤ n → n ≤ 138999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 138000) (hi := 138999) (m0 := 190403) (fuel := 2391) (by decide) n m hlo hhi hmn

private lemma c139 : ∀ n, 139000 ≤ n → n ≤ 139999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 139000) (hi := 139999) (m0 := 191783) (fuel := 2390) (by decide) n m hlo hhi hmn

private lemma c140 : ∀ n, 140000 ≤ n → n ≤ 140999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 140000) (hi := 140999) (m0 := 193162) (fuel := 2391) (by decide) n m hlo hhi hmn

private lemma c141 : ∀ n, 141000 ≤ n → n ≤ 141999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 141000) (hi := 141999) (m0 := 194542) (fuel := 2391) (by decide) n m hlo hhi hmn

private lemma c142 : ∀ n, 142000 ≤ n → n ≤ 142999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 142000) (hi := 142999) (m0 := 195922) (fuel := 2391) (by decide) n m hlo hhi hmn

private lemma c143 : ∀ n, 143000 ≤ n → n ≤ 143999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 143000) (hi := 143999) (m0 := 197302) (fuel := 2390) (by decide) n m hlo hhi hmn

private lemma c144 : ∀ n, 144000 ≤ n → n ≤ 144999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 144000) (hi := 144999) (m0 := 198681) (fuel := 2391) (by decide) n m hlo hhi hmn

private lemma c145 : ∀ n, 145000 ≤ n → n ≤ 145999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 145000) (hi := 145999) (m0 := 200061) (fuel := 2391) (by decide) n m hlo hhi hmn

private lemma c146 : ∀ n, 146000 ≤ n → n ≤ 146999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 146000) (hi := 146999) (m0 := 201441) (fuel := 2390) (by decide) n m hlo hhi hmn

private lemma c147 : ∀ n, 147000 ≤ n → n ≤ 147999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 147000) (hi := 147999) (m0 := 202820) (fuel := 2391) (by decide) n m hlo hhi hmn

private lemma c148 : ∀ n, 148000 ≤ n → n ≤ 148999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 148000) (hi := 148999) (m0 := 204200) (fuel := 2391) (by decide) n m hlo hhi hmn

private lemma c149 : ∀ n, 149000 ≤ n → n ≤ 149999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 149000) (hi := 149999) (m0 := 205580) (fuel := 2391) (by decide) n m hlo hhi hmn

private lemma c150 : ∀ n, 150000 ≤ n → n ≤ 150999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 150000) (hi := 150999) (m0 := 206960) (fuel := 2390) (by decide) n m hlo hhi hmn

private lemma c151 : ∀ n, 151000 ≤ n → n ≤ 151999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 151000) (hi := 151999) (m0 := 208339) (fuel := 2391) (by decide) n m hlo hhi hmn

private lemma c152 : ∀ n, 152000 ≤ n → n ≤ 152999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 152000) (hi := 152999) (m0 := 209719) (fuel := 2391) (by decide) n m hlo hhi hmn

private lemma c153 : ∀ n, 153000 ≤ n → n ≤ 153999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 153000) (hi := 153999) (m0 := 211099) (fuel := 2391) (by decide) n m hlo hhi hmn

private lemma c154 : ∀ n, 154000 ≤ n → n ≤ 154999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 154000) (hi := 154999) (m0 := 212479) (fuel := 2390) (by decide) n m hlo hhi hmn

private lemma c155 : ∀ n, 155000 ≤ n → n ≤ 155999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 155000) (hi := 155999) (m0 := 213858) (fuel := 2391) (by decide) n m hlo hhi hmn

private lemma c156 : ∀ n, 156000 ≤ n → n ≤ 156999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 156000) (hi := 156999) (m0 := 215238) (fuel := 2391) (by decide) n m hlo hhi hmn

private lemma c157 : ∀ n, 157000 ≤ n → n ≤ 157999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 157000) (hi := 157999) (m0 := 216618) (fuel := 2390) (by decide) n m hlo hhi hmn

private lemma c158 : ∀ n, 158000 ≤ n → n ≤ 158999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 158000) (hi := 158999) (m0 := 217997) (fuel := 2391) (by decide) n m hlo hhi hmn

private lemma c159 : ∀ n, 159000 ≤ n → n ≤ 159999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 159000) (hi := 159999) (m0 := 219377) (fuel := 2391) (by decide) n m hlo hhi hmn

private lemma c160 : ∀ n, 160000 ≤ n → n ≤ 160999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 160000) (hi := 160999) (m0 := 220757) (fuel := 2391) (by decide) n m hlo hhi hmn

private lemma c161 : ∀ n, 161000 ≤ n → n ≤ 161999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 161000) (hi := 161999) (m0 := 222137) (fuel := 2390) (by decide) n m hlo hhi hmn

private lemma c162 : ∀ n, 162000 ≤ n → n ≤ 162999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 162000) (hi := 162999) (m0 := 223516) (fuel := 2391) (by decide) n m hlo hhi hmn

private lemma c163 : ∀ n, 163000 ≤ n → n ≤ 163999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 163000) (hi := 163999) (m0 := 224896) (fuel := 2391) (by decide) n m hlo hhi hmn

private lemma c164 : ∀ n, 164000 ≤ n → n ≤ 164999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 164000) (hi := 164999) (m0 := 226276) (fuel := 2391) (by decide) n m hlo hhi hmn

private lemma c165 : ∀ n, 165000 ≤ n → n ≤ 165999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 165000) (hi := 165999) (m0 := 227656) (fuel := 2390) (by decide) n m hlo hhi hmn

private lemma c166 : ∀ n, 166000 ≤ n → n ≤ 166999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 166000) (hi := 166999) (m0 := 229035) (fuel := 2391) (by decide) n m hlo hhi hmn

private lemma c167 : ∀ n, 167000 ≤ n → n ≤ 167999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 167000) (hi := 167999) (m0 := 230415) (fuel := 2391) (by decide) n m hlo hhi hmn

private lemma c168 : ∀ n, 168000 ≤ n → n ≤ 168999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 168000) (hi := 168999) (m0 := 231795) (fuel := 2391) (by decide) n m hlo hhi hmn

private lemma c169 : ∀ n, 169000 ≤ n → n ≤ 169999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 169000) (hi := 169999) (m0 := 233175) (fuel := 2390) (by decide) n m hlo hhi hmn

private lemma c170 : ∀ n, 170000 ≤ n → n ≤ 170999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 170000) (hi := 170999) (m0 := 234554) (fuel := 2391) (by decide) n m hlo hhi hmn

private lemma c171 : ∀ n, 171000 ≤ n → n ≤ 171999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 171000) (hi := 171999) (m0 := 235934) (fuel := 2391) (by decide) n m hlo hhi hmn

private lemma c172 : ∀ n, 172000 ≤ n → n ≤ 172999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 172000) (hi := 172999) (m0 := 237314) (fuel := 2390) (by decide) n m hlo hhi hmn

private lemma c173 : ∀ n, 173000 ≤ n → n ≤ 173999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 173000) (hi := 173999) (m0 := 238693) (fuel := 2391) (by decide) n m hlo hhi hmn

private lemma c174 : ∀ n, 174000 ≤ n → n ≤ 174999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 174000) (hi := 174999) (m0 := 240073) (fuel := 2391) (by decide) n m hlo hhi hmn

private lemma c175 : ∀ n, 175000 ≤ n → n ≤ 175999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 175000) (hi := 175999) (m0 := 241453) (fuel := 2391) (by decide) n m hlo hhi hmn

private lemma c176 : ∀ n, 176000 ≤ n → n ≤ 176999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 176000) (hi := 176999) (m0 := 242833) (fuel := 2390) (by decide) n m hlo hhi hmn

private lemma c177 : ∀ n, 177000 ≤ n → n ≤ 177999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 177000) (hi := 177999) (m0 := 244212) (fuel := 2391) (by decide) n m hlo hhi hmn

private lemma c178 : ∀ n, 178000 ≤ n → n ≤ 178999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 178000) (hi := 178999) (m0 := 245592) (fuel := 2391) (by decide) n m hlo hhi hmn

private lemma c179 : ∀ n, 179000 ≤ n → n ≤ 179999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 179000) (hi := 179999) (m0 := 246972) (fuel := 2391) (by decide) n m hlo hhi hmn

private lemma c180 : ∀ n, 180000 ≤ n → n ≤ 180999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 180000) (hi := 180999) (m0 := 248352) (fuel := 2390) (by decide) n m hlo hhi hmn

private lemma c181 : ∀ n, 181000 ≤ n → n ≤ 181999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 181000) (hi := 181999) (m0 := 249731) (fuel := 2391) (by decide) n m hlo hhi hmn

private lemma c182 : ∀ n, 182000 ≤ n → n ≤ 182999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 182000) (hi := 182999) (m0 := 251111) (fuel := 2391) (by decide) n m hlo hhi hmn

private lemma c183 : ∀ n, 183000 ≤ n → n ≤ 183999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 183000) (hi := 183999) (m0 := 252491) (fuel := 2390) (by decide) n m hlo hhi hmn

private lemma c184 : ∀ n, 184000 ≤ n → n ≤ 184999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 184000) (hi := 184999) (m0 := 253870) (fuel := 2391) (by decide) n m hlo hhi hmn

private lemma c185 : ∀ n, 185000 ≤ n → n ≤ 185999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 185000) (hi := 185999) (m0 := 255250) (fuel := 2391) (by decide) n m hlo hhi hmn

private lemma c186 : ∀ n, 186000 ≤ n → n ≤ 186999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 186000) (hi := 186999) (m0 := 256630) (fuel := 2391) (by decide) n m hlo hhi hmn

private lemma c187 : ∀ n, 187000 ≤ n → n ≤ 187999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 187000) (hi := 187999) (m0 := 258010) (fuel := 2390) (by decide) n m hlo hhi hmn

private lemma c188 : ∀ n, 188000 ≤ n → n ≤ 188999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 188000) (hi := 188999) (m0 := 259389) (fuel := 2391) (by decide) n m hlo hhi hmn

private lemma c189 : ∀ n, 189000 ≤ n → n ≤ 189999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 189000) (hi := 189999) (m0 := 260769) (fuel := 2391) (by decide) n m hlo hhi hmn

private lemma c190 : ∀ n, 190000 ≤ n → n ≤ 190999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 190000) (hi := 190999) (m0 := 262149) (fuel := 2391) (by decide) n m hlo hhi hmn

private lemma c191 : ∀ n, 191000 ≤ n → n ≤ 191999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 191000) (hi := 191999) (m0 := 263529) (fuel := 2390) (by decide) n m hlo hhi hmn

private lemma c192 : ∀ n, 192000 ≤ n → n ≤ 192999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 192000) (hi := 192999) (m0 := 264908) (fuel := 2391) (by decide) n m hlo hhi hmn

private lemma c193 : ∀ n, 193000 ≤ n → n ≤ 193999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 193000) (hi := 193999) (m0 := 266288) (fuel := 2391) (by decide) n m hlo hhi hmn

private lemma c194 : ∀ n, 194000 ≤ n → n ≤ 194999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 194000) (hi := 194999) (m0 := 267668) (fuel := 2390) (by decide) n m hlo hhi hmn

private lemma c195 : ∀ n, 195000 ≤ n → n ≤ 195999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 195000) (hi := 195999) (m0 := 269047) (fuel := 2391) (by decide) n m hlo hhi hmn

private lemma c196 : ∀ n, 196000 ≤ n → n ≤ 196999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 196000) (hi := 196999) (m0 := 270427) (fuel := 2391) (by decide) n m hlo hhi hmn

private lemma c197 : ∀ n, 197000 ≤ n → n ≤ 197999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 197000) (hi := 197999) (m0 := 271807) (fuel := 2391) (by decide) n m hlo hhi hmn

private lemma c198 : ∀ n, 198000 ≤ n → n ≤ 198999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 198000) (hi := 198999) (m0 := 273187) (fuel := 2390) (by decide) n m hlo hhi hmn

private lemma c199 : ∀ n, 199000 ≤ n → n ≤ 199999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 199000) (hi := 199999) (m0 := 274566) (fuel := 2391) (by decide) n m hlo hhi hmn

private lemma c200 : ∀ n, 200000 ≤ n → n ≤ 200999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 200000) (hi := 200999) (m0 := 275946) (fuel := 2391) (by decide) n m hlo hhi hmn

private lemma c201 : ∀ n, 201000 ≤ n → n ≤ 201999 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 201000) (hi := 201999) (m0 := 277326) (fuel := 2391) (by decide) n m hlo hhi hmn

private lemma c202 : ∀ n, 202000 ≤ n → n ≤ 202807 → ∀ m, n + 10 ≤ m → F10 m ≠ 25 * F10 n :=
  fun n hlo hhi m hmn => checkRange10_sound (t := 5) (lo := 202000) (hi := 202807) (m0 := 278706) (fuel := 1933) (by decide) n m hlo hhi hmn

end Chunks

theorem not_rep_25_k10_nat : ∀ n m : ℕ, n + 10 ≤ m → F10 m ≠ 25 * F10 n := by
  have hAllLLLLLLL := range_union c000 c001
  have hAllLLLLLLR := range_union c002 c003
  have hAllLLLLLL := range_union hAllLLLLLLL hAllLLLLLLR
  have hAllLLLLLRL := range_union c004 c005
  have hAllLLLLLR := range_union hAllLLLLLRL c006
  have hAllLLLLL := range_union hAllLLLLLL hAllLLLLLR
  have hAllLLLLRLL := range_union c007 c008
  have hAllLLLLRL := range_union hAllLLLLRLL c009
  have hAllLLLLRRL := range_union c010 c011
  have hAllLLLLRR := range_union hAllLLLLRRL c012
  have hAllLLLLR := range_union hAllLLLLRL hAllLLLLRR
  have hAllLLLL := range_union hAllLLLLL hAllLLLLR
  have hAllLLLRLLL := range_union c013 c014
  have hAllLLLRLLR := range_union c015 c016
  have hAllLLLRLL := range_union hAllLLLRLLL hAllLLLRLLR
  have hAllLLLRLRL := range_union c017 c018
  have hAllLLLRLR := range_union hAllLLLRLRL c019
  have hAllLLLRL := range_union hAllLLLRLL hAllLLLRLR
  have hAllLLLRRLL := range_union c020 c021
  have hAllLLLRRL := range_union hAllLLLRRLL c022
  have hAllLLLRRRL := range_union c023 c024
  have hAllLLLRRR := range_union hAllLLLRRRL c025
  have hAllLLLRR := range_union hAllLLLRRL hAllLLLRRR
  have hAllLLLR := range_union hAllLLLRL hAllLLLRR
  have hAllLLL := range_union hAllLLLL hAllLLLR
  have hAllLLRLLLL := range_union c026 c027
  have hAllLLRLLLR := range_union c028 c029
  have hAllLLRLLL := range_union hAllLLRLLLL hAllLLRLLLR
  have hAllLLRLLRL := range_union c030 c031
  have hAllLLRLLR := range_union hAllLLRLLRL c032
  have hAllLLRLL := range_union hAllLLRLLL hAllLLRLLR
  have hAllLLRLRLL := range_union c033 c034
  have hAllLLRLRL := range_union hAllLLRLRLL c035
  have hAllLLRLRRL := range_union c036 c037
  have hAllLLRLRR := range_union hAllLLRLRRL c038
  have hAllLLRLR := range_union hAllLLRLRL hAllLLRLRR
  have hAllLLRL := range_union hAllLLRLL hAllLLRLR
  have hAllLLRRLLL := range_union c039 c040
  have hAllLLRRLL := range_union hAllLLRRLLL c041
  have hAllLLRRLRL := range_union c042 c043
  have hAllLLRRLR := range_union hAllLLRRLRL c044
  have hAllLLRRL := range_union hAllLLRRLL hAllLLRRLR
  have hAllLLRRRLL := range_union c045 c046
  have hAllLLRRRL := range_union hAllLLRRRLL c047
  have hAllLLRRRRL := range_union c048 c049
  have hAllLLRRRR := range_union hAllLLRRRRL c050
  have hAllLLRRR := range_union hAllLLRRRL hAllLLRRRR
  have hAllLLRR := range_union hAllLLRRL hAllLLRRR
  have hAllLLR := range_union hAllLLRL hAllLLRR
  have hAllLL := range_union hAllLLL hAllLLR
  have hAllLRLLLLL := range_union c051 c052
  have hAllLRLLLLR := range_union c053 c054
  have hAllLRLLLL := range_union hAllLRLLLLL hAllLRLLLLR
  have hAllLRLLLRL := range_union c055 c056
  have hAllLRLLLR := range_union hAllLRLLLRL c057
  have hAllLRLLL := range_union hAllLRLLLL hAllLRLLLR
  have hAllLRLLRLL := range_union c058 c059
  have hAllLRLLRL := range_union hAllLRLLRLL c060
  have hAllLRLLRRL := range_union c061 c062
  have hAllLRLLRR := range_union hAllLRLLRRL c063
  have hAllLRLLR := range_union hAllLRLLRL hAllLRLLRR
  have hAllLRLL := range_union hAllLRLLL hAllLRLLR
  have hAllLRLRLLL := range_union c064 c065
  have hAllLRLRLLR := range_union c066 c067
  have hAllLRLRLL := range_union hAllLRLRLLL hAllLRLRLLR
  have hAllLRLRLRL := range_union c068 c069
  have hAllLRLRLR := range_union hAllLRLRLRL c070
  have hAllLRLRL := range_union hAllLRLRLL hAllLRLRLR
  have hAllLRLRRLL := range_union c071 c072
  have hAllLRLRRL := range_union hAllLRLRRLL c073
  have hAllLRLRRRL := range_union c074 c075
  have hAllLRLRRR := range_union hAllLRLRRRL c076
  have hAllLRLRR := range_union hAllLRLRRL hAllLRLRRR
  have hAllLRLR := range_union hAllLRLRL hAllLRLRR
  have hAllLRL := range_union hAllLRLL hAllLRLR
  have hAllLRRLLLL := range_union c077 c078
  have hAllLRRLLLR := range_union c079 c080
  have hAllLRRLLL := range_union hAllLRRLLLL hAllLRRLLLR
  have hAllLRRLLRL := range_union c081 c082
  have hAllLRRLLR := range_union hAllLRRLLRL c083
  have hAllLRRLL := range_union hAllLRRLLL hAllLRRLLR
  have hAllLRRLRLL := range_union c084 c085
  have hAllLRRLRL := range_union hAllLRRLRLL c086
  have hAllLRRLRRL := range_union c087 c088
  have hAllLRRLRR := range_union hAllLRRLRRL c089
  have hAllLRRLR := range_union hAllLRRLRL hAllLRRLRR
  have hAllLRRL := range_union hAllLRRLL hAllLRRLR
  have hAllLRRRLLL := range_union c090 c091
  have hAllLRRRLL := range_union hAllLRRRLLL c092
  have hAllLRRRLRL := range_union c093 c094
  have hAllLRRRLR := range_union hAllLRRRLRL c095
  have hAllLRRRL := range_union hAllLRRRLL hAllLRRRLR
  have hAllLRRRRLL := range_union c096 c097
  have hAllLRRRRL := range_union hAllLRRRRLL c098
  have hAllLRRRRRL := range_union c099 c100
  have hAllLRRRRR := range_union hAllLRRRRRL c101
  have hAllLRRRR := range_union hAllLRRRRL hAllLRRRRR
  have hAllLRRR := range_union hAllLRRRL hAllLRRRR
  have hAllLRR := range_union hAllLRRL hAllLRRR
  have hAllLR := range_union hAllLRL hAllLRR
  have hAllL := range_union hAllLL hAllLR
  have hAllRLLLLLL := range_union c102 c103
  have hAllRLLLLLR := range_union c104 c105
  have hAllRLLLLL := range_union hAllRLLLLLL hAllRLLLLLR
  have hAllRLLLLRL := range_union c106 c107
  have hAllRLLLLR := range_union hAllRLLLLRL c108
  have hAllRLLLL := range_union hAllRLLLLL hAllRLLLLR
  have hAllRLLLRLL := range_union c109 c110
  have hAllRLLLRL := range_union hAllRLLLRLL c111
  have hAllRLLLRRL := range_union c112 c113
  have hAllRLLLRR := range_union hAllRLLLRRL c114
  have hAllRLLLR := range_union hAllRLLLRL hAllRLLLRR
  have hAllRLLL := range_union hAllRLLLL hAllRLLLR
  have hAllRLLRLLL := range_union c115 c116
  have hAllRLLRLLR := range_union c117 c118
  have hAllRLLRLL := range_union hAllRLLRLLL hAllRLLRLLR
  have hAllRLLRLRL := range_union c119 c120
  have hAllRLLRLR := range_union hAllRLLRLRL c121
  have hAllRLLRL := range_union hAllRLLRLL hAllRLLRLR
  have hAllRLLRRLL := range_union c122 c123
  have hAllRLLRRL := range_union hAllRLLRRLL c124
  have hAllRLLRRRL := range_union c125 c126
  have hAllRLLRRR := range_union hAllRLLRRRL c127
  have hAllRLLRR := range_union hAllRLLRRL hAllRLLRRR
  have hAllRLLR := range_union hAllRLLRL hAllRLLRR
  have hAllRLL := range_union hAllRLLL hAllRLLR
  have hAllRLRLLLL := range_union c128 c129
  have hAllRLRLLLR := range_union c130 c131
  have hAllRLRLLL := range_union hAllRLRLLLL hAllRLRLLLR
  have hAllRLRLLRL := range_union c132 c133
  have hAllRLRLLR := range_union hAllRLRLLRL c134
  have hAllRLRLL := range_union hAllRLRLLL hAllRLRLLR
  have hAllRLRLRLL := range_union c135 c136
  have hAllRLRLRL := range_union hAllRLRLRLL c137
  have hAllRLRLRRL := range_union c138 c139
  have hAllRLRLRR := range_union hAllRLRLRRL c140
  have hAllRLRLR := range_union hAllRLRLRL hAllRLRLRR
  have hAllRLRL := range_union hAllRLRLL hAllRLRLR
  have hAllRLRRLLL := range_union c141 c142
  have hAllRLRRLL := range_union hAllRLRRLLL c143
  have hAllRLRRLRL := range_union c144 c145
  have hAllRLRRLR := range_union hAllRLRRLRL c146
  have hAllRLRRL := range_union hAllRLRRLL hAllRLRRLR
  have hAllRLRRRLL := range_union c147 c148
  have hAllRLRRRL := range_union hAllRLRRRLL c149
  have hAllRLRRRRL := range_union c150 c151
  have hAllRLRRRR := range_union hAllRLRRRRL c152
  have hAllRLRRR := range_union hAllRLRRRL hAllRLRRRR
  have hAllRLRR := range_union hAllRLRRL hAllRLRRR
  have hAllRLR := range_union hAllRLRL hAllRLRR
  have hAllRL := range_union hAllRLL hAllRLR
  have hAllRRLLLLL := range_union c153 c154
  have hAllRRLLLLR := range_union c155 c156
  have hAllRRLLLL := range_union hAllRRLLLLL hAllRRLLLLR
  have hAllRRLLLRL := range_union c157 c158
  have hAllRRLLLR := range_union hAllRRLLLRL c159
  have hAllRRLLL := range_union hAllRRLLLL hAllRRLLLR
  have hAllRRLLRLL := range_union c160 c161
  have hAllRRLLRL := range_union hAllRRLLRLL c162
  have hAllRRLLRRL := range_union c163 c164
  have hAllRRLLRR := range_union hAllRRLLRRL c165
  have hAllRRLLR := range_union hAllRRLLRL hAllRRLLRR
  have hAllRRLL := range_union hAllRRLLL hAllRRLLR
  have hAllRRLRLLL := range_union c166 c167
  have hAllRRLRLL := range_union hAllRRLRLLL c168
  have hAllRRLRLRL := range_union c169 c170
  have hAllRRLRLR := range_union hAllRRLRLRL c171
  have hAllRRLRL := range_union hAllRRLRLL hAllRRLRLR
  have hAllRRLRRLL := range_union c172 c173
  have hAllRRLRRL := range_union hAllRRLRRLL c174
  have hAllRRLRRRL := range_union c175 c176
  have hAllRRLRRR := range_union hAllRRLRRRL c177
  have hAllRRLRR := range_union hAllRRLRRL hAllRRLRRR
  have hAllRRLR := range_union hAllRRLRL hAllRRLRR
  have hAllRRL := range_union hAllRRLL hAllRRLR
  have hAllRRRLLLL := range_union c178 c179
  have hAllRRRLLLR := range_union c180 c181
  have hAllRRRLLL := range_union hAllRRRLLLL hAllRRRLLLR
  have hAllRRRLLRL := range_union c182 c183
  have hAllRRRLLR := range_union hAllRRRLLRL c184
  have hAllRRRLL := range_union hAllRRRLLL hAllRRRLLR
  have hAllRRRLRLL := range_union c185 c186
  have hAllRRRLRL := range_union hAllRRRLRLL c187
  have hAllRRRLRRL := range_union c188 c189
  have hAllRRRLRR := range_union hAllRRRLRRL c190
  have hAllRRRLR := range_union hAllRRRLRL hAllRRRLRR
  have hAllRRRL := range_union hAllRRRLL hAllRRRLR
  have hAllRRRRLLL := range_union c191 c192
  have hAllRRRRLL := range_union hAllRRRRLLL c193
  have hAllRRRRLRL := range_union c194 c195
  have hAllRRRRLR := range_union hAllRRRRLRL c196
  have hAllRRRRL := range_union hAllRRRRLL hAllRRRRLR
  have hAllRRRRRLL := range_union c197 c198
  have hAllRRRRRL := range_union hAllRRRRRLL c199
  have hAllRRRRRRL := range_union c200 c201
  have hAllRRRRRR := range_union hAllRRRRRRL c202
  have hAllRRRRR := range_union hAllRRRRRL hAllRRRRRR
  have hAllRRRR := range_union hAllRRRRL hAllRRRRR
  have hAllRRR := range_union hAllRRRL hAllRRRR
  have hAllRR := range_union hAllRRL hAllRRR
  have hAllR := range_union hAllRL hAllRR
  have hAll := range_union hAllL hAllR
  intro n m hmn heq
  exact hAll n (Nat.zero_le n) (bound_k10_25 (by omega) heq) m hmn heq

theorem not_rep_25_k10 :
    ¬ ∃ᵉ (n : ℕ) (m ≥ n + 10),
      (25 : ℚ) = (∏ i ∈ Finset.Icc (1 : ℕ) 10, ((m : ℚ) + i)) /
        (∏ i ∈ Finset.Icc (1 : ℕ) 10, ((n : ℚ) + i)) := by
  rintro ⟨n, m, hmn, hq⟩
  have hden_pos : (0 : ℚ) < ∏ i ∈ Finset.Icc (1 : ℕ) 10, ((n : ℚ) + i) :=
    Finset.prod_pos fun i hi => by
      have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
      positivity
  rw [eq_div_iff hden_pos.ne'] at hq
  have hnat : 25 * (∏ i ∈ Finset.Icc (1 : ℕ) 10, (n + i)) = ∏ i ∈ Finset.Icc (1 : ℕ) 10, (m + i) := by
    have hcast : ((25 * ∏ i ∈ Finset.Icc (1 : ℕ) 10, (n + i) : ℕ) : ℚ) =
        ((∏ i ∈ Finset.Icc (1 : ℕ) 10, (m + i) : ℕ) : ℚ) := by
      push_cast
      exact hq
    exact Nat.cast_injective hcast
  rw [prod_Icc_ten, prod_Icc_ten] at hnat
  exact not_rep_25_k10_nat n m hmn hnat.symm

#print axioms not_rep_25_k10

end Erdos686K10N25
