import Mathlib

/-!
# Erdős Problem 686 — Impossibility at `k = 6` for `N ∈ {4, 25, 49, 64, 81}`

We prove that none of the five squares `N = t²` with `t ∈ {2, 5, 7, 8, 9}`
(i.e. `N ∈ {4, 25, 49, 64, 81}`) can be written as
$$
  N = \frac{\prod_{i=1}^{6} (m + i)}{\prod_{i=1}^{6} (n + i)}
$$
for integers `n : ℕ` and `m ≥ n + 6`.

The proof follows Vjeko Kovač's even-`k` square-root expansion, made completely
pure-integer (no real numbers, no `rpow`, no `sorry`, no `native_decide`):
1. Put `X = 2m + 7`, `Y = 2n + 7`, `G₆(X) = 2X³ - 35X`, `R₆(X) = 189X² + 900`.
   Then identically `G₆(X)² - 256 F₆(m) = R₆(X)`.
2. From `(X² - 25)³ ≤ H₆(X) = t² H₆(Y) < t² Y⁶ ≤ (t Y²)³`, we obtain `X² < t Y² + 25`,
   which forces the RHS `189(X² - t²Y²) + 900(1 - t²)` to be strictly negative for
   all `t ≥ 2` and all `Y ≥ 7`.
3. Hence `G₆(X) - t G₆(Y) ≤ -1`, giving `2Y³ - 35Y < 189 t Y² + 900 t`, and therefore
   `Y < 95 t` uniformly for all `t ≥ 2`.
4. A kernel-verified monotonic two-pointer bracket sweep (`sweep6`) rules out every
   `n ≤ bound` for each `t ∈ {2, 5, 7, 8, 9}`.
-/

namespace Erdos686K6

/-- Product of 6 consecutive integers starting at `a + 1`. -/
def F6 (a : ℕ) : ℕ :=
  (a + 1) * (a + 2) * (a + 3) * (a + 4) * (a + 5) * (a + 6)

lemma prod_Icc_six (a : ℕ) : ∏ i ∈ Finset.Icc 1 6, (a + i) = F6 a := by
  have hset : Finset.Icc 1 6 = {1, 2, 3, 4, 5, 6} := by decide
  rw [hset]
  simp [F6]
  ring

lemma F6_lt_succ (a : ℕ) : F6 a < F6 (a + 1) := by
  unfold F6
  have h1 : a + 1 < a + 1 + 1 := by omega
  have h2 : a + 2 < a + 1 + 2 := by omega
  have h3 : a + 3 < a + 1 + 3 := by omega
  have h4 : a + 4 < a + 1 + 4 := by omega
  have h5 : a + 5 < a + 1 + 5 := by omega
  have h6 : a + 6 < a + 1 + 6 := by omega
  have p12 : (a + 1) * (a + 2) < (a + 1 + 1) * (a + 1 + 2) :=
    Nat.mul_lt_mul_of_lt_of_lt h1 h2
  have p123 : (a + 1) * (a + 2) * (a + 3) < (a + 1 + 1) * (a + 1 + 2) * (a + 1 + 3) :=
    Nat.mul_lt_mul_of_lt_of_lt p12 h3
  have p1234 : (a + 1) * (a + 2) * (a + 3) * (a + 4) <
      (a + 1 + 1) * (a + 1 + 2) * (a + 1 + 3) * (a + 1 + 4) :=
    Nat.mul_lt_mul_of_lt_of_lt p123 h4
  have p12345 : (a + 1) * (a + 2) * (a + 3) * (a + 4) * (a + 5) <
      (a + 1 + 1) * (a + 1 + 2) * (a + 1 + 3) * (a + 1 + 4) * (a + 1 + 5) :=
    Nat.mul_lt_mul_of_lt_of_lt p1234 h5
  exact Nat.mul_lt_mul_of_lt_of_lt p12345 h6

lemma F6_strictMono : StrictMono F6 :=
  strictMono_nat_of_lt_succ F6_lt_succ

/-! ### Part 1: Uniform pure-integer Kovač bound `2n + 7 < 95t` -/

private def H6 (X : ℤ) : ℤ := (X ^ 2 - 1) * (X ^ 2 - 9) * (X ^ 2 - 25)
private def G6 (X : ℤ) : ℤ := 2 * X ^ 3 - 35 * X
private def R6 (X : ℤ) : ℤ := 189 * X ^ 2 + 900

private lemma H6_eq_64_F6 (a : ℕ) : H6 (2 * (a : ℤ) + 7) = 64 * (F6 a : ℤ) := by
  unfold H6 F6
  push_cast
  ring

private lemma G6_sq_sub_4_H6 (X : ℤ) : G6 X ^ 2 - 4 * H6 X = R6 X := by
  unfold G6 H6 R6
  ring

set_option maxHeartbeats 1200000 in
/-- Uniform Kovač bound for `k = 6`: any solution to `F₆(m) = t² F₆(n)` with `t ≥ 2` and `m > n`
satisfies `2n + 7 < 95t`. -/
theorem bound_k6 {t n m : ℕ} (ht : 2 ≤ t) (hmn : n < m) (heq : F6 m = t ^ 2 * F6 n) :
    2 * n + 7 < 95 * t := by
  set X : ℤ := 2 * (m : ℤ) + 7
  set Y : ℤ := 2 * (n : ℤ) + 7
  set T : ℤ := (t : ℤ)
  have hT : 2 ≤ T := by omega
  have hY : 7 ≤ Y := by omega
  have hXY : Y < X := by omega
  have hX : 9 ≤ X := by omega
  -- Transfer the equation to H₆.
  have hH : H6 X = T ^ 2 * H6 Y := by
    have hcast : (F6 m : ℤ) = T ^ 2 * (F6 n : ℤ) := by
      change (F6 m : ℤ) = (t : ℤ) ^ 2 * (F6 n : ℤ)
      exact_mod_cast heq
    rw [H6_eq_64_F6, H6_eq_64_F6]
    linarith
  -- Factored identity: (G₆(X) - T G₆(Y))(G₆(X) + T G₆(Y)) = 189(X² - T²Y²) + 900(1 - T²).
  have hFac : (G6 X - T * G6 Y) * (G6 X + T * G6 Y) =
      189 * (X ^ 2 - T ^ 2 * Y ^ 2) + 900 * (1 - T ^ 2) := by
    have h1 := G6_sq_sub_4_H6 X
    have h2 := G6_sq_sub_4_H6 Y
    unfold R6 at h1 h2
    linear_combination h1 - T ^ 2 * h2 + 4 * hH
  -- Pure-integer upper bound X² < T Y² + 25 (avoiding rpow via T² ≤ T³).
  have hX2_sub : 0 ≤ X ^ 2 - 25 := by nlinarith
  have hlow : (X ^ 2 - 25) ^ 3 ≤ H6 X := by
    unfold H6
    have a1 : X ^ 2 - 25 ≤ X ^ 2 - 9 := by omega
    have a2 : X ^ 2 - 25 ≤ X ^ 2 - 1 := by omega
    have p1 : (X ^ 2 - 25) * (X ^ 2 - 25) ≤ (X ^ 2 - 1) * (X ^ 2 - 9) :=
      mul_le_mul a2 a1 hX2_sub (by linarith)
    calc (X ^ 2 - 25) ^ 3
        = (X ^ 2 - 25) * (X ^ 2 - 25) * (X ^ 2 - 25) := by ring
      _ ≤ (X ^ 2 - 1) * (X ^ 2 - 9) * (X ^ 2 - 25) :=
          mul_le_mul_of_nonneg_right p1 hX2_sub
  have hY2_pos : 0 < Y ^ 2 := by positivity
  have hHY_lt : H6 Y < Y ^ 6 := by
    unfold H6
    have b1 : 0 < Y ^ 2 - 1 := by nlinarith
    have b2 : 0 < Y ^ 2 - 9 := by nlinarith
    have b3 : 0 < Y ^ 2 - 25 := by nlinarith
    have c1 : (Y ^ 2 - 1) * (Y ^ 2 - 9) < Y ^ 2 * Y ^ 2 :=
      mul_lt_mul' (by linarith) (by linarith) b2.le hY2_pos
    calc (Y ^ 2 - 1) * (Y ^ 2 - 9) * (Y ^ 2 - 25)
        < (Y ^ 2 * Y ^ 2) * Y ^ 2 :=
          mul_lt_mul' c1.le (by linarith) b3.le (by positivity)
      _ = Y ^ 6 := by ring
  have hT2_le_T3 : T ^ 2 ≤ T ^ 3 := by nlinarith
  have hcube : (X ^ 2 - 25) ^ 3 < (T * Y ^ 2) ^ 3 := by
    calc (X ^ 2 - 25) ^ 3
        ≤ H6 X := hlow
      _ = T ^ 2 * H6 Y := hH
      _ < T ^ 2 * Y ^ 6 := mul_lt_mul_of_pos_left hHY_lt (by positivity)
      _ ≤ T ^ 3 * Y ^ 6 := mul_le_mul_of_nonneg_right hT2_le_T3 (by positivity)
      _ = (T * Y ^ 2) ^ 3 := by ring
  have hX2 : X ^ 2 < T * Y ^ 2 + 25 := by
    by_contra h
    push_neg at h
    have hge : T * Y ^ 2 ≤ X ^ 2 - 25 := by linarith
    have hpow : (T * Y ^ 2) ^ 3 ≤ (X ^ 2 - 25) ^ 3 :=
      pow_le_pow_left₀ (by positivity) hge 3
    linarith
  -- The RHS is strictly negative for all T ≥ 2 and Y ≥ 7.
  have hdiff_neg : X ^ 2 - T ^ 2 * Y ^ 2 < 0 := by
    have hTT : 2 ≤ T * (T - 1) := by nlinarith
    have hYY : 49 ≤ Y ^ 2 := by nlinarith
    have hprod : 98 ≤ T * (T - 1) * Y ^ 2 := by nlinarith
    have hid : T ^ 2 * Y ^ 2 - T * Y ^ 2 = T * (T - 1) * Y ^ 2 := by ring
    linarith
  have hRHS_neg : 189 * (X ^ 2 - T ^ 2 * Y ^ 2) + 900 * (1 - T ^ 2) < 0 := by
    have h1T : 1 - T ^ 2 < 0 := by nlinarith
    linarith
  -- Positivity of G₆(Y) and G₆(X).
  have hGY_pos : 0 < G6 Y := by
    unfold G6
    have : 0 < 2 * Y ^ 2 - 35 := by nlinarith
    nlinarith
  have hGX_pos : 0 < G6 X := by
    unfold G6
    have : 0 < 2 * X ^ 2 - 35 := by nlinarith
    nlinarith
  have hsum_pos : 0 < G6 X + T * G6 Y := by nlinarith
  -- Since Δ := G₆(X) - T G₆(Y) is a negative integer, Δ ≤ -1.
  have hΔ_neg : G6 X - T * G6 Y < 0 := by
    by_contra h
    push_neg at h
    have : 0 ≤ (G6 X - T * G6 Y) * (G6 X + T * G6 Y) := mul_nonneg h hsum_pos.le
    linarith [hFac, hRHS_neg]
  have hΔ_le : G6 X - T * G6 Y ≤ -1 := by omega
  -- Deduce T G₆(Y) < 189 T² Y² + 900 T², then cancel T > 0.
  have hbound_T : T * G6 Y < 189 * T ^ 2 * Y ^ 2 + 900 * T ^ 2 := by
    have h1 : G6 X + T * G6 Y ≤ -(G6 X - T * G6 Y) * (G6 X + T * G6 Y) := by nlinarith
    have h2 : -(G6 X - T * G6 Y) * (G6 X + T * G6 Y) =
        189 * (T ^ 2 * Y ^ 2 - X ^ 2) + 900 * (T ^ 2 - 1) := by linarith [hFac]
    have hX2_pos : 0 < X ^ 2 := by positivity
    linarith
  have hbound : 2 * Y ^ 3 - 35 * Y < 189 * T * Y ^ 2 + 900 * T := by
    have : T * (2 * Y ^ 3 - 35 * Y) < T * (189 * T * Y ^ 2 + 900 * T) := by
      unfold G6 at hbound_T
      linarith
    exact lt_of_mul_lt_mul_left this (by linarith)
  -- Show Y < 95 T.
  suffices hYT : Y < 95 * T by omega
  by_contra h
  push_neg at h
  have hY190 : 190 ≤ Y := by linarith
  have hA : 35 * Y < Y ^ 2 := by nlinarith
  have hB : 900 * T ≤ Y ^ 2 := by nlinarith
  have hC : 2 * Y ^ 2 ≤ T * Y ^ 2 := by nlinarith
  have hD : T * Y ^ 2 ≤ Y ^ 2 * (2 * Y - 189 * T) := by nlinarith
  nlinarith [hbound]

/-! ### Part 2: Kernel-verified monotonic two-pointer bracket sweep -/

/-- Tail-recursive monotonic bracket sweep verifying that for all `n' ∈ [n, bound]` and
all `m' ≥ n' + 6`, we have `F₆(m') ≠ t² F₆(n')`. -/
def sweep6 (t bound n m : ℕ) : ℕ → Bool
  | 0 => false
  | fuel + 1 =>
    if bound < n then true
    else
      let target := t * t * F6 n
      if F6 (m + 1) ≤ target then
        sweep6 t bound n (m + 1) fuel
      else if target < F6 (n + 6) ∨ F6 m < target then
        sweep6 t bound (n + 1) m fuel
      else
        false

theorem sweep6_sound (t bound : ℕ) :
    ∀ (fuel n m : ℕ), sweep6 t bound n m fuel = true →
      ∀ n' m', n ≤ n' → n' ≤ bound → n' + 6 ≤ m' → F6 m' ≠ t ^ 2 * F6 n'
  | 0, _, _, h, _, _, _, _, _ => by simp [sweep6] at h
  | fuel + 1, n, m, h, n', m', hnn', hn'b, hm' => by
    unfold sweep6 at h
    dsimp only at h
    split_ifs at h with hstop hstep hok
    · omega
    · exact sweep6_sound t bound fuel n (m + 1) h n' m' hnn' hn'b hm'
    · by_cases heq : n' = n
      · subst n'
        have hlt : t ^ 2 * F6 n < F6 (m + 1) := by
          rw [pow_two]; omega
        rcases hok with hsmall | hbrack
        · rw [pow_two]
          exact (lt_of_lt_of_le hsmall (F6_strictMono.monotone hm')).ne'
        · rcases le_or_gt m' m with hle | hgt
          · rw [pow_two]
            exact (lt_of_le_of_lt (F6_strictMono.monotone hle) hbrack).ne
          · exact (lt_of_lt_of_le hlt (F6_strictMono.monotone hgt)).ne'
      · exact sweep6_sound t bound fuel (n + 1) m h n' m' (by omega) hn'b hm'

/-! ### Part 3: Main theorems for `N ∈ {4, 25, 49, 64, 81}` -/

private theorem not_rep_of_sweep (t bound fuel : ℕ) (ht : 2 ≤ t)
    (hbound : ∀ n, 2 * n + 7 < 95 * t → n ≤ bound)
    (hsweep : sweep6 t bound 0 0 fuel = true) :
    ∀ n m, n + 6 ≤ m → F6 m ≠ t ^ 2 * F6 n := by
  intro n m hmn heq
  have hn_lt : 2 * n + 7 < 95 * t := bound_k6 ht (by omega) heq
  exact sweep6_sound t bound fuel 0 0 hsweep n m (Nat.zero_le n) (hbound n hn_lt) hmn heq

set_option maxRecDepth 8000 in
theorem not_rep_4_k6_nat : ∀ n m : ℕ, n + 6 ≤ m → F6 m ≠ 4 * F6 n :=
  not_rep_of_sweep 2 91 220 (by omega) (fun n hn => by omega) (by decide)

set_option maxRecDepth 8000 in
theorem not_rep_25_k6_nat : ∀ n m : ℕ, n + 6 ≤ m → F6 m ≠ 25 * F6 n :=
  not_rep_of_sweep 5 233 660 (by omega) (fun n hn => by omega) (by decide)

set_option maxRecDepth 8000 in
theorem not_rep_49_k6_nat : ∀ n m : ℕ, n + 6 ≤ m → F6 m ≠ 49 * F6 n :=
  not_rep_of_sweep 7 328 1000 (by omega) (fun n hn => by omega) (by decide)

set_option maxRecDepth 8000 in
theorem not_rep_64_k6_nat : ∀ n m : ℕ, n + 6 ≤ m → F6 m ≠ 64 * F6 n :=
  not_rep_of_sweep 8 376 1200 (by omega) (fun n hn => by omega) (by decide)

set_option maxRecDepth 8000 in
theorem not_rep_81_k6_nat : ∀ n m : ℕ, n + 6 ≤ m → F6 m ≠ 81 * F6 n :=
  not_rep_of_sweep 9 423 1400 (by omega) (fun n hn => by omega) (by decide)

/-- Helper converting the `ℕ` non-existence statement to the `FormalConjectures` `ℚ` form. -/
private theorem not_rep_rat_of_nat {N : ℕ} (h : ∀ n m : ℕ, n + 6 ≤ m → F6 m ≠ N * F6 n) :
    ¬ ∃ᵉ (n : ℕ) (m ≥ n + 6),
      (N : ℚ) = (∏ i ∈ Finset.Icc (1 : ℕ) 6, ((m : ℚ) + i)) /
        (∏ i ∈ Finset.Icc (1 : ℕ) 6, ((n : ℚ) + i)) := by
  rintro ⟨n, m, hmn, hq⟩
  have hden_pos : (0 : ℚ) < ∏ i ∈ Finset.Icc (1 : ℕ) 6, ((n : ℚ) + i) :=
    Finset.prod_pos fun i hi => by
      have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
      positivity
  rw [eq_div_iff hden_pos.ne'] at hq
  have hnat : N * (∏ i ∈ Finset.Icc (1 : ℕ) 6, (n + i)) = ∏ i ∈ Finset.Icc (1 : ℕ) 6, (m + i) := by
    have hcast : ((N * ∏ i ∈ Finset.Icc (1 : ℕ) 6, (n + i) : ℕ) : ℚ) =
        ((∏ i ∈ Finset.Icc (1 : ℕ) 6, (m + i) : ℕ) : ℚ) := by
      push_cast
      exact hq
    exact Nat.cast_injective hcast
  rw [prod_Icc_six, prod_Icc_six] at hnat
  exact h n m hmn hnat.symm

theorem not_rep_4_k6 :
    ¬ ∃ᵉ (n : ℕ) (m ≥ n + 6),
      (4 : ℚ) = (∏ i ∈ Finset.Icc (1 : ℕ) 6, ((m : ℚ) + i)) /
        (∏ i ∈ Finset.Icc (1 : ℕ) 6, ((n : ℚ) + i)) :=
  not_rep_rat_of_nat not_rep_4_k6_nat

theorem not_rep_25_k6 :
    ¬ ∃ᵉ (n : ℕ) (m ≥ n + 6),
      (25 : ℚ) = (∏ i ∈ Finset.Icc (1 : ℕ) 6, ((m : ℚ) + i)) /
        (∏ i ∈ Finset.Icc (1 : ℕ) 6, ((n : ℚ) + i)) :=
  not_rep_rat_of_nat not_rep_25_k6_nat

theorem not_rep_49_k6 :
    ¬ ∃ᵉ (n : ℕ) (m ≥ n + 6),
      (49 : ℚ) = (∏ i ∈ Finset.Icc (1 : ℕ) 6, ((m : ℚ) + i)) /
        (∏ i ∈ Finset.Icc (1 : ℕ) 6, ((n : ℚ) + i)) :=
  not_rep_rat_of_nat not_rep_49_k6_nat

theorem not_rep_64_k6 :
    ¬ ∃ᵉ (n : ℕ) (m ≥ n + 6),
      (64 : ℚ) = (∏ i ∈ Finset.Icc (1 : ℕ) 6, ((m : ℚ) + i)) /
        (∏ i ∈ Finset.Icc (1 : ℕ) 6, ((n : ℚ) + i)) :=
  not_rep_rat_of_nat not_rep_64_k6_nat

theorem not_rep_81_k6 :
    ¬ ∃ᵉ (n : ℕ) (m ≥ n + 6),
      (81 : ℚ) = (∏ i ∈ Finset.Icc (1 : ℕ) 6, ((m : ℚ) + i)) /
        (∏ i ∈ Finset.Icc (1 : ℕ) 6, ((n : ℚ) + i)) :=
  not_rep_rat_of_nat not_rep_81_k6_nat

#print axioms not_rep_4_k6
#print axioms not_rep_25_k6
#print axioms not_rep_49_k6
#print axioms not_rep_64_k6
#print axioms not_rep_81_k6

end Erdos686K6
