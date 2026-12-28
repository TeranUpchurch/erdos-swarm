import Mathlib

/-!
# Erdős Problem 686 — Impossibility at `k = 8` for `N ∈ {4, 25, 49, 64, 81}`

Self-contained, zero-`sorry`, zero-`axiom`, zero-`native_decide`, zero-`rpow` Lean 4 proof
that none of the five squares `N = t²` with `t ∈ {2, 5, 7, 8, 9}`
(i.e. `N ∈ {4, 25, 49, 64, 81}`) can be written as
$$
  N = \frac{\prod_{i=1}^{8} (m + i)}{\prod_{i=1}^{8} (n + i)}
$$
for integers `n : ℕ` and `m ≥ n + 8`. (The cases `N = 49, 64, 81` at `k = 8` extend
IRAMBONA's Oct 2026 proof for `N = 4, 25`.)

1. `bound_k8`: pure-`ℤ` Kovač identity `G₈(X)² - H₈(X) = 4096 X²` with `G₈(X) = X⁴ - 42X² + 105`
   yields `(2n + 9)² < 4096 t + 42` uniformly for all `t ≥ 2` and `m > n` (using `T² ≤ T⁴`
   to avoid `rpow`).
   * `t = 2 (N = 4)`:  `n ≤ 40`
   * `t = 5 (N = 25)`: `n ≤ 67`
   * `t = 7 (N = 49)`: `n ≤ 80`
   * `t = 8 (N = 64)`: `n ≤ 86`
   * `t = 9 (N = 81)`: `n ≤ 91`
2. `sweep8` + `sweep8_sound`: single kernel-verified monotonic two-pointer bracket sweep
   per `t` (`fuel ≤ 270`).
-/

namespace Erdos686K8

/-- Product of 8 consecutive integers starting at `a + 1`. -/
def F8 (a : ℕ) : ℕ :=
  (a + 1) * (a + 2) * (a + 3) * (a + 4) * (a + 5) * (a + 6) * (a + 7) * (a + 8)

lemma prod_Icc_eight (a : ℕ) : ∏ i ∈ Finset.Icc (1 : ℕ) 8, (a + i) = F8 a := by
  have hset : Finset.Icc (1 : ℕ) 8 = {1, 2, 3, 4, 5, 6, 7, 8} := by decide
  rw [hset]
  simp [F8]
  ring

lemma F8_lt_succ (a : ℕ) : F8 a < F8 (a + 1) := by
  unfold F8
  have h1 : a + 1 < a + 1 + 1 := by omega
  have h2 : a + 2 < a + 1 + 2 := by omega
  have h3 : a + 3 < a + 1 + 3 := by omega
  have h4 : a + 4 < a + 1 + 4 := by omega
  have h5 : a + 5 < a + 1 + 5 := by omega
  have h6 : a + 6 < a + 1 + 6 := by omega
  have h7 : a + 7 < a + 1 + 7 := by omega
  have h8 : a + 8 < a + 1 + 8 := by omega
  have p2 := Nat.mul_lt_mul_of_lt_of_lt h1 h2
  have p3 := Nat.mul_lt_mul_of_lt_of_lt p2 h3
  have p4 := Nat.mul_lt_mul_of_lt_of_lt p3 h4
  have p5 := Nat.mul_lt_mul_of_lt_of_lt p4 h5
  have p6 := Nat.mul_lt_mul_of_lt_of_lt p5 h6
  have p7 := Nat.mul_lt_mul_of_lt_of_lt p6 h7
  exact Nat.mul_lt_mul_of_lt_of_lt p7 h8

lemma F8_strictMono : StrictMono F8 :=
  strictMono_nat_of_lt_succ F8_lt_succ

/-! ### Part 1: Uniform pure-integer Kovač bound `(2n + 9)² < 4096 t + 42` -/

private def H8 (X : ℤ) : ℤ := (X ^ 2 - 1) * (X ^ 2 - 9) * (X ^ 2 - 25) * (X ^ 2 - 49)
private def G8 (X : ℤ) : ℤ := X ^ 4 - 42 * X ^ 2 + 105

private lemma H8_eq_256_F8 (a : ℕ) : H8 (2 * (a : ℤ) + 9) = 256 * (F8 a : ℤ) := by
  unfold H8 F8
  push_cast
  ring

private lemma G8_sq_sub_H8 (X : ℤ) : G8 X ^ 2 - H8 X = 4096 * X ^ 2 := by
  unfold G8 H8
  ring

private lemma G8_pos {X : ℤ} (hX : 9 ≤ X) : 0 < G8 X := by
  have hX2 : 81 ≤ X ^ 2 := by nlinarith
  unfold G8
  nlinarith

set_option maxHeartbeats 1200000 in
/-- Uniform Kovač bound for `k = 8`: any solution to `F₈(m) = t² F₈(n)` with `t ≥ 2` and `m > n`
satisfies `(2n + 9)² < 4096 t + 42`. -/
theorem bound_k8 {t n m : ℕ} (ht : 2 ≤ t) (hmn : n < m) (heq : F8 m = t ^ 2 * F8 n) :
    (2 * n + 9) ^ 2 < 4096 * t + 42 := by
  set X : ℤ := 2 * (m : ℤ) + 9
  set Y : ℤ := 2 * (n : ℤ) + 9
  set T : ℤ := (t : ℤ)
  have hT : 2 ≤ T := by omega
  have hY : 9 ≤ Y := by omega
  have hX : 11 ≤ X := by omega
  have hXY : Y < X := by omega
  -- Transfer equation to H₈.
  have hH : H8 X = T ^ 2 * H8 Y := by
    have h256 : (256 * (F8 m : ℤ)) = T ^ 2 * (256 * (F8 n : ℤ)) := by
      have hcast : (F8 m : ℤ) = T ^ 2 * (F8 n : ℤ) := by
        change (F8 m : ℤ) = (t : ℤ) ^ 2 * (F8 n : ℤ)
        exact_mod_cast heq
      linarith
    rw [H8_eq_256_F8, H8_eq_256_F8]
    exact h256
  -- Factored identity: (G₈(X) - T G₈(Y))(G₈(X) + T G₈(Y)) = 4096(X² - T²Y²).
  have hFac : (G8 X - T * G8 Y) * (G8 X + T * G8 Y) = 4096 * (X ^ 2 - T ^ 2 * Y ^ 2) := by
    have h1 := G8_sq_sub_H8 X
    have h2 := G8_sq_sub_H8 Y
    linear_combination h1 - T ^ 2 * h2 + hH
  -- Pure-integer upper bound X² < T Y² + 49 (avoiding rpow via T² ≤ T⁴).
  have hX49 : 0 ≤ X ^ 2 - 49 := by nlinarith
  have hlow : (X ^ 2 - 49) ^ 4 ≤ H8 X := by
    unfold H8
    have p2 : (X ^ 2 - 49) ^ 2 ≤ (X ^ 2 - 1) * (X ^ 2 - 9) := by
      calc (X ^ 2 - 49) ^ 2 = (X ^ 2 - 49) * (X ^ 2 - 49) := by ring
        _ ≤ (X ^ 2 - 1) * (X ^ 2 - 9) :=
            mul_le_mul (by linarith) (by linarith) hX49 (by linarith)
    have p3 : (X ^ 2 - 49) ^ 3 ≤ (X ^ 2 - 1) * (X ^ 2 - 9) * (X ^ 2 - 25) := by
      calc (X ^ 2 - 49) ^ 3 = (X ^ 2 - 49) ^ 2 * (X ^ 2 - 49) := by ring
        _ ≤ (X ^ 2 - 1) * (X ^ 2 - 9) * (X ^ 2 - 25) :=
            mul_le_mul p2 (by linarith) hX49 (by nlinarith)
    calc (X ^ 2 - 49) ^ 4 = (X ^ 2 - 49) ^ 3 * (X ^ 2 - 49) := by ring
      _ ≤ (X ^ 2 - 1) * (X ^ 2 - 9) * (X ^ 2 - 25) * (X ^ 2 - 49) :=
          mul_le_mul_of_nonneg_right p3 hX49
  have hY2_pos : 0 < Y ^ 2 := by positivity
  have hHY_lt : H8 Y < Y ^ 8 := by
    unfold H8
    have b1 : 0 < Y ^ 2 - 9 := by nlinarith
    have b2 : 0 < Y ^ 2 - 25 := by nlinarith
    have b3 : 0 < Y ^ 2 - 49 := by nlinarith
    have c1 : (Y ^ 2 - 1) * (Y ^ 2 - 9) < Y ^ 4 := by
      calc (Y ^ 2 - 1) * (Y ^ 2 - 9)
          < Y ^ 2 * Y ^ 2 := mul_lt_mul' (by linarith) (by linarith) b1.le hY2_pos
        _ = Y ^ 4 := by ring
    have c2 : (Y ^ 2 - 1) * (Y ^ 2 - 9) * (Y ^ 2 - 25) < Y ^ 6 := by
      calc _ < Y ^ 4 * Y ^ 2 := mul_lt_mul' c1.le (by linarith) b2.le (by positivity)
        _ = Y ^ 6 := by ring
    calc _ < Y ^ 6 * Y ^ 2 := mul_lt_mul' c2.le (by linarith) b3.le (by positivity)
      _ = Y ^ 8 := by ring
  have hT2_le_T4 : T ^ 2 ≤ T ^ 4 := by
    have : 1 ≤ T ^ 2 := by nlinarith
    nlinarith
  have hpow4 : (X ^ 2 - 49) ^ 4 < (T * Y ^ 2) ^ 4 := by
    calc (X ^ 2 - 49) ^ 4
        ≤ H8 X := hlow
      _ = T ^ 2 * H8 Y := hH
      _ < T ^ 2 * Y ^ 8 := mul_lt_mul_of_pos_left hHY_lt (by positivity)
      _ ≤ T ^ 4 * Y ^ 8 := mul_le_mul_of_nonneg_right hT2_le_T4 (by positivity)
      _ = (T * Y ^ 2) ^ 4 := by ring
  have hX2 : X ^ 2 < T * Y ^ 2 + 49 := by
    by_contra h
    push_neg at h
    have hge : T * Y ^ 2 ≤ X ^ 2 - 49 := by linarith
    have := pow_le_pow_left₀ (by positivity) hge 4
    linarith
  -- RHS is strictly negative for all T ≥ 2 and Y ≥ 9.
  have hdiff_neg : X ^ 2 - T ^ 2 * Y ^ 2 < 0 := by
    have hTT : 2 ≤ T * (T - 1) := by nlinarith
    have hYY : 81 ≤ Y ^ 2 := by nlinarith
    have hprod : 162 ≤ T * (T - 1) * Y ^ 2 := by nlinarith
    have hid : T ^ 2 * Y ^ 2 - T * Y ^ 2 = T * (T - 1) * Y ^ 2 := by ring
    linarith
  have hGY_pos : 0 < G8 Y := G8_pos hY
  have hGX_pos : 0 < G8 X := G8_pos (by linarith)
  have hsum_pos : 0 < G8 X + T * G8 Y := by nlinarith
  have hΔ_neg : G8 X - T * G8 Y < 0 := by
    by_contra h
    push_neg at h
    have := mul_nonneg h hsum_pos.le
    linarith [hFac, hdiff_neg]
  have hΔ_le : G8 X - T * G8 Y ≤ -1 := by omega
  have hbound_T : T * G8 Y < 4096 * T ^ 2 * Y ^ 2 := by
    have h1 : G8 X + T * G8 Y ≤ -(G8 X - T * G8 Y) * (G8 X + T * G8 Y) := by nlinarith
    have h2 : -(G8 X - T * G8 Y) * (G8 X + T * G8 Y) = 4096 * (T ^ 2 * Y ^ 2 - X ^ 2) := by
      linarith [hFac]
    have hX2_pos : 0 < X ^ 2 := by positivity
    linarith
  have hbound : G8 Y < 4096 * T * Y ^ 2 := by
    have : T * G8 Y < T * (4096 * T * Y ^ 2) := by linarith
    exact lt_of_mul_lt_mul_left this (by linarith)
  -- Y⁴ - 42 Y² + 105 < 4096 T Y² implies Y² < 4096 T + 42.
  have hZ : Y ^ 2 < 4096 * T + 42 := by
    unfold G8 at hbound
    have h1 : Y ^ 2 * (Y ^ 2 - (4096 * T + 42)) < -105 := by linarith
    by_contra h
    push_neg at h
    have : 0 ≤ Y ^ 2 * (Y ^ 2 - (4096 * T + 42)) := mul_nonneg (by positivity) (by linarith)
    linarith
  change ((2 * (n : ℤ) + 9) ^ 2) < 4096 * (t : ℤ) + 42 at hZ
  exact_mod_cast hZ

/-! ### Part 2: Kernel-verified monotonic two-pointer bracket sweep -/

def sweep8 (t bound n m : ℕ) : ℕ → Bool
  | 0 => false
  | fuel + 1 =>
    if bound < n then true
    else
      let target := t * t * F8 n
      if F8 (m + 1) ≤ target then
        sweep8 t bound n (m + 1) fuel
      else if F8 m < target then
        sweep8 t bound (n + 1) m fuel
      else if target < F8 (n + 8) then
        sweep8 t bound (n + 1) m fuel
      else
        false

theorem sweep8_sound (t bound : ℕ) :
    ∀ (fuel n m : ℕ), sweep8 t bound n m fuel = true →
      ∀ n' m', n ≤ n' → n' ≤ bound → n' + 8 ≤ m' → F8 m' ≠ t ^ 2 * F8 n'
  | 0, _, _, h, _, _, _, _, _ => by simp [sweep8] at h
  | fuel + 1, n, m, h, n', m', hnn', hn'b, hm' => by
    unfold sweep8 at h
    dsimp only at h
    split_ifs at h with hstop hstep hlt1 hlt2
    · omega
    · exact sweep8_sound t bound fuel n (m + 1) h n' m' hnn' hn'b hm'
    · by_cases heq : n' = n
      · subst n'
        have hupper : t ^ 2 * F8 n < F8 (m + 1) := by rw [pow_two]; omega
        have hlower : F8 m < t ^ 2 * F8 n := by rw [pow_two]; exact hlt1
        rcases le_or_gt m' m with hle | hgt
        · exact (lt_of_le_of_lt (F8_strictMono.monotone hle) hlower).ne
        · exact (lt_of_lt_of_le hupper (F8_strictMono.monotone hgt)).ne'
      · exact sweep8_sound t bound fuel (n + 1) m h n' m' (by omega) hn'b hm'
    · by_cases heq : n' = n
      · subst n'
        have hsmall : t ^ 2 * F8 n < F8 (n + 8) := by rw [pow_two]; exact hlt2
        exact (lt_of_lt_of_le hsmall (F8_strictMono.monotone hm')).ne'
      · exact sweep8_sound t bound fuel (n + 1) m h n' m' (by omega) hn'b hm'

private theorem not_rep_of_sweep (t bound fuel : ℕ) (ht : 2 ≤ t)
    (hbound : ∀ n, (2 * n + 9) ^ 2 < 4096 * t + 42 → n ≤ bound)
    (hsweep : sweep8 t bound 0 0 fuel = true) :
    ∀ n m : ℕ, n + 8 ≤ m → F8 m ≠ t ^ 2 * F8 n := by
  intro n m hmn heq
  exact sweep8_sound t bound fuel 0 0 hsweep n m (Nat.zero_le n)
    (hbound n (bound_k8 ht (by omega) heq)) hmn heq

/-! ### Part 3: Main theorems for `N ∈ {4, 25, 49, 64, 81}` -/

section Chunks
set_option maxRecDepth 20000
set_option maxHeartbeats 800000

theorem not_rep_4_k8_nat : ∀ n m : ℕ, n + 8 ≤ m → F8 m ≠ 4 * F8 n :=
  not_rep_of_sweep 2 40 100 (by omega) (fun n h => by nlinarith) (by decide)

theorem not_rep_25_k8_nat : ∀ n m : ℕ, n + 8 ≤ m → F8 m ≠ 25 * F8 n :=
  not_rep_of_sweep 5 67 190 (by omega) (fun n h => by nlinarith) (by decide)

theorem not_rep_49_k8_nat : ∀ n m : ℕ, n + 8 ≤ m → F8 m ≠ 49 * F8 n :=
  not_rep_of_sweep 7 80 230 (by omega) (fun n h => by nlinarith) (by decide)

theorem not_rep_64_k8_nat : ∀ n m : ℕ, n + 8 ≤ m → F8 m ≠ 64 * F8 n :=
  not_rep_of_sweep 8 86 250 (by omega) (fun n h => by nlinarith) (by decide)

theorem not_rep_81_k8_nat : ∀ n m : ℕ, n + 8 ≤ m → F8 m ≠ 81 * F8 n :=
  not_rep_of_sweep 9 91 270 (by omega) (fun n h => by nlinarith) (by decide)

end Chunks

/-- Helper converting the `ℕ` non-existence statement to the `FormalConjectures` `ℚ` form. -/
private theorem not_rep_rat_of_nat {N : ℕ} (h : ∀ n m : ℕ, n + 8 ≤ m → F8 m ≠ N * F8 n) :
    ¬ ∃ᵉ (n : ℕ) (m ≥ n + 8),
      (N : ℚ) = (∏ i ∈ Finset.Icc (1 : ℕ) 8, ((m : ℚ) + i)) /
        (∏ i ∈ Finset.Icc (1 : ℕ) 8, ((n : ℚ) + i)) := by
  rintro ⟨n, m, hmn, hq⟩
  have hden_pos : (0 : ℚ) < ∏ i ∈ Finset.Icc (1 : ℕ) 8, ((n : ℚ) + i) :=
    Finset.prod_pos fun i hi => by
      have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
      positivity
  rw [eq_div_iff hden_pos.ne'] at hq
  have hcast : ((N * ∏ i ∈ Finset.Icc (1 : ℕ) 8, (n + i) : ℕ) : ℚ) =
      ((∏ i ∈ Finset.Icc (1 : ℕ) 8, (m + i) : ℕ) : ℚ) := by
    push_cast
    exact hq
  have hnat : N * ∏ i ∈ Finset.Icc (1 : ℕ) 8, (n + i) = ∏ i ∈ Finset.Icc (1 : ℕ) 8, (m + i) :=
    Nat.cast_injective hcast
  rw [prod_Icc_eight, prod_Icc_eight] at hnat
  exact h n m hmn hnat.symm

theorem not_rep_4_k8 :
    ¬ ∃ᵉ (n : ℕ) (m ≥ n + 8),
      (4 : ℚ) = (∏ i ∈ Finset.Icc (1 : ℕ) 8, ((m : ℚ) + i)) /
        (∏ i ∈ Finset.Icc (1 : ℕ) 8, ((n : ℚ) + i)) :=
  not_rep_rat_of_nat not_rep_4_k8_nat

theorem not_rep_25_k8 :
    ¬ ∃ᵉ (n : ℕ) (m ≥ n + 8),
      (25 : ℚ) = (∏ i ∈ Finset.Icc (1 : ℕ) 8, ((m : ℚ) + i)) /
        (∏ i ∈ Finset.Icc (1 : ℕ) 8, ((n : ℚ) + i)) :=
  not_rep_rat_of_nat not_rep_25_k8_nat

theorem not_rep_49_k8 :
    ¬ ∃ᵉ (n : ℕ) (m ≥ n + 8),
      (49 : ℚ) = (∏ i ∈ Finset.Icc (1 : ℕ) 8, ((m : ℚ) + i)) /
        (∏ i ∈ Finset.Icc (1 : ℕ) 8, ((n : ℚ) + i)) :=
  not_rep_rat_of_nat not_rep_49_k8_nat

theorem not_rep_64_k8 :
    ¬ ∃ᵉ (n : ℕ) (m ≥ n + 8),
      (64 : ℚ) = (∏ i ∈ Finset.Icc (1 : ℕ) 8, ((m : ℚ) + i)) /
        (∏ i ∈ Finset.Icc (1 : ℕ) 8, ((n : ℚ) + i)) :=
  not_rep_rat_of_nat not_rep_64_k8_nat

theorem not_rep_81_k8 :
    ¬ ∃ᵉ (n : ℕ) (m ≥ n + 8),
      (81 : ℚ) = (∏ i ∈ Finset.Icc (1 : ℕ) 8, ((m : ℚ) + i)) /
        (∏ i ∈ Finset.Icc (1 : ℕ) 8, ((n : ℚ) + i)) :=
  not_rep_rat_of_nat not_rep_81_k8_nat

#print axioms not_rep_4_k8
#print axioms not_rep_25_k8
#print axioms not_rep_49_k8
#print axioms not_rep_64_k8
#print axioms not_rep_81_k8

end Erdos686K8
