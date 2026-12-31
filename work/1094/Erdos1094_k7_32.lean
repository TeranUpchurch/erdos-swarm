import Mathlib

/-!
# Erdős Problem 1094 — No Exceptions in `n ≥ k²` for `7 ≤ k ≤ 32`

Self-contained, zero-`sorry`, zero-`axiom`, zero-`native_decide` Lean 4 proof that
there is **NO** pair `(n, k)` with `7 ≤ k ≤ 32`, `k² ≤ n`, and
`(n.choose k).minFac > max (n / k) k`. (Combined with Ecklund's known exception
`C(62, 6)`, this completely classifies `k ≤ 32` in the range `n ≥ k²`.)

Method:
1. Using the exact criterion from `Erdos1094.erdos_1094.R1.H1.R1.H1.R1.H1` (re-proved
   self-contained below in ~35 lines!), write `n = k * q + r` (`0 ≤ r < k`, `q ≥ k`).
   Then `q ∣ (k - 1).choose r` and for every `i < k`, letting
   `G i := gcd (n - i) (k * (k - 1).choose i)` and `L i := (n - i) / G i`,
   we have `L i = 1 ∨ (L i).Prime ∧ q < L i`.
2. For each of the 507 pairs `(k, r)` with `7 ≤ k ≤ 32`, we supply the prime
   factorization `fac` of `(k - 1).choose r` (all primes `< 32`) and for every divisor
   `q ≥ k` (26,391 total triples, **zero `q` cap**!) a single witness `(i, d)` proving
   either `1 < L i ≤ q` (`d = 0`, 24,910 triples) or `1 < d < L i ∧ L i % d = 0`
   (`d > 0`, 1,481 triples).
-/

namespace Erdos1094K7_32

/-! ### Part 1: Fast binomial, divisor-list & witness-verifier soundness -/

/-- Linear-time `n.choose k` for fast pure-kernel `decide` evaluation (avoids Pascal blowup). -/
def chooseFast (n k : ℕ) : ℕ :=
  (List.range k).foldl (fun acc j => acc * (n - j) / (j + 1)) 1

lemma chooseFast_eq_choose (n : ℕ) : ∀ k : ℕ, chooseFast n k = Nat.choose n k
  | 0 => by simp [chooseFast]
  | k + 1 => by
    have ih := chooseFast_eq_choose n k
    simp only [chooseFast] at ih ⊢
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
    have hmul : Nat.choose n (k + 1) * (k + 1) = Nat.choose n k * (n - k) :=
      Nat.choose_succ_right_eq n k
    rw [← hmul, Nat.mul_div_cancel _ (by omega)]

def evalFac : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p, e) :: rest => p ^ e * evalFac rest

def allDivs : List (ℕ × ℕ) → List ℕ
  | [] => [1]
  | (p, e) :: rest =>
    (allDivs rest).flatMap fun d => (List.range (e + 1)).map fun j => d * p ^ j

lemma mem_allDivs_of_dvd :
    ∀ (fac : List (ℕ × ℕ)), (∀ pe ∈ fac, pe.1.Prime) →
      ∀ q : ℕ, q ∣ evalFac fac → q ∈ allDivs fac
  | [], _, q, hq => by
    simp [evalFac] at hq
    simp [allDivs, hq]
  | (p, e) :: rest, hprime, q, hq => by
    have hp : p.Prime := hprime (p, e) (by simp)
    have hrest : ∀ pe ∈ rest, pe.1.Prime := fun pe hpe => hprime pe (by simp [hpe])
    simp only [evalFac] at hq
    obtain ⟨x, y, hx, hy, rfl⟩ := Nat.dvd_mul.mp hq
    obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow hp).mp hx
    have hy_mem : y ∈ allDivs rest := mem_allDivs_of_dvd rest hrest y hy
    simp only [allDivs, List.mem_flatMap, List.mem_map, List.mem_range]
    exact ⟨y, hy_mem, j, by omega, by ring⟩

def isSmallPrime (p : ℕ) : Bool :=
  p == 2 || p == 3 || p == 5 || p == 7 || p == 11 ||
  p == 13 || p == 17 || p == 19 || p == 23 || p == 29 || p == 31

lemma prime_of_isSmallPrime {p : ℕ} (h : isSmallPrime p = true) : p.Prime := by
  have : ∀ x < 32, isSmallPrime x = true → x.Prime := by decide
  have hlt : p < 32 := by
    unfold isSmallPrime at h
    simp only [Bool.or_eq_true, beq_iff_eq] at h
    omega
  exact this p hlt h

def checkWit (k r q i d : ℕ) : Bool :=
  let n := k * q + r
  let g := Nat.gcd (n - i) (k * chooseFast (k - 1) i)
  let L := (n - i) / g
  decide (i < k) && decide (1 < L) &&
    ((d == 0 && decide (L ≤ q)) || (decide (1 < d) && decide (d < L) && (L % d == 0)))

lemma checkWit_sound {k r q i d : ℕ} (h : checkWit k r q i d = true) :
    let n := k * q + r
    let L := (n - i) / Nat.gcd (n - i) (k * Nat.choose (k - 1) i)
    i < k ∧ ¬ (L = 1 ∨ L.Prime ∧ q < L) := by
  dsimp only [checkWit] at h
  rw [chooseFast_eq_choose] at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  rcases h with ⟨⟨hi, hL1⟩, hsmall | ⟨⟨hd1, hdl⟩, hmod⟩⟩
  · refine ⟨hi, ?_⟩
    rintro (h1 | ⟨_, hqL⟩) <;> omega
  · refine ⟨hi, ?_⟩
    rintro (h1 | ⟨hpr, _⟩)
    · omega
    · have hdvd : d ∣ (k * q + r - i) / Nat.gcd (k * q + r - i) (k * Nat.choose (k - 1) i) :=
        Nat.dvd_of_mod_eq_zero hmod
      rcases hpr.eq_one_or_self_of_dvd d hdvd with rfl | heq <;> omega

def checkPairs (k r : ℕ) : List ℕ → List (ℕ × ℕ) → Bool
  | [], [] => true
  | q :: qs, (i, d) :: ws => checkWit k r q i d && checkPairs k r qs ws
  | _, _ => false

lemma checkPairs_sound (k r : ℕ) :
    ∀ (qs : List ℕ) (ws : List (ℕ × ℕ)), checkPairs k r qs ws = true →
      ∀ q ∈ qs, ∃ i < k,
        let n := k * q + r
        let L := (n - i) / Nat.gcd (n - i) (k * Nat.choose (k - 1) i)
        ¬ (L = 1 ∨ L.Prime ∧ q < L)
  | [], [], _ => by simp
  | [], _ :: _, h => by simp [checkPairs] at h
  | _ :: _, [], h => by simp [checkPairs] at h
  | q0 :: qs, (i, d) :: ws, h => by
    simp only [checkPairs, Bool.and_eq_true] at h
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hmem
    · obtain ⟨hi, hnot⟩ := checkWit_sound h.1
      exact ⟨i, hi, hnot⟩
    · exact checkPairs_sound k r qs ws h.2 q hmem

def checkKR (k r : ℕ) (fac : List (ℕ × ℕ)) (ws : List (ℕ × ℕ)) : Bool :=
  (evalFac fac == chooseFast (k - 1) r) &&
  fac.all (fun pe => isSmallPrime pe.1) &&
  checkPairs k r ((allDivs fac).filter (fun q => decide (k ≤ q))) ws

def KRProp (k r : ℕ) : Prop :=
  ∀ q : ℕ, k ≤ q → q ∣ Nat.choose (k - 1) r →
    ∃ i < k,
      let n := k * q + r
      let L := (n - i) / Nat.gcd (n - i) (k * Nat.choose (k - 1) i)
      ¬ (L = 1 ∨ L.Prime ∧ q < L)

lemma checkKR_sound (k r : ℕ) (fac : List (ℕ × ℕ)) (ws : List (ℕ × ℕ))
    (h : checkKR k r fac ws = true) : KRProp k r := by
  simp only [checkKR, chooseFast_eq_choose, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  rcases h with ⟨⟨heval, hallp⟩, hpairs⟩
  intro q hkq hdvd
  rw [← heval] at hdvd
  have hmem : q ∈ allDivs fac :=
    mem_allDivs_of_dvd fac (fun pe hpe => prime_of_isSmallPrime (hallp pe hpe)) q hdvd
  have hfilt : q ∈ (allDivs fac).filter (fun x => decide (k ≤ x)) :=
    List.mem_filter.mpr ⟨hmem, decide_eq_true hkq⟩
  exact checkPairs_sound k r _ ws hpairs q hfilt

/-! ### Part 2: Self-contained reduction from `minFac (n.choose k) > max (n / k) k` -/

private theorem marked_binomial (n k i : ℕ) (hi : i < k) :
    n.choose k * (k * (k - 1).choose i) =
      (n - i) * (n.choose i * (n - i - 1).choose (k - i - 1)) := by
  have left := Nat.choose_mul_succ_eq (k - 1) i
  rw [show k - 1 + 1 = k by omega] at left
  have right := Nat.choose_mul (n := n - i) (k := k - i) (s := 1) (by omega)
  simp only [Nat.choose_one_right] at right
  calc
    n.choose k * (k * (k - 1).choose i)
        = n.choose k * (k.choose i * (k - i)) := by rw [← left, Nat.mul_comm k]
    _ = (n.choose i * (n - i).choose (k - i)) * (k - i) := by
        rw [← Nat.mul_assoc, Nat.choose_mul hi.le]
    _ = n.choose i * ((n - i) * (n - i - 1).choose (k - i - 1)) := by
        rw [Nat.mul_assoc, right]
    _ = _ := by ring

private theorem cancels_from_mark {x C Q : ℕ} (hx : 0 < x) (hd : x ∣ C * Q) :
    x / x.gcd Q ∣ C := by
  have hboth : x ∣ x.gcd Q * x.gcd C :=
    Nat.dvd_gcd_mul_gcd_iff_dvd_mul.mpr (mul_comm C Q ▸ hd)
  have hg := Nat.gcd_dvd_left x Q
  apply (Nat.div_dvd_iff_dvd_mul hg (Nat.gcd_pos_of_pos_left _ hx)).mpr
  exact hboth.trans (Nat.mul_dvd_mul (dvd_refl _) (Nat.gcd_dvd_right x C))

private theorem small_or_prime {L C q n : ℕ} (hL : 0 < L) (hd : L ∣ C)
    (hr : q < C.minFac) (hLn : L ≤ n) (hcap : n < (q + 1) ^ 2) :
    L = 1 ∨ L.Prime ∧ q < L := by
  by_cases h1 : L = 1
  · exact Or.inl h1
  right
  have hp := Nat.minFac_prime h1
  have hq := hr.trans_le (Nat.minFac_le_of_dvd hp.two_le ((Nat.minFac_dvd L).trans hd))
  have hprime : L.Prime := by
    by_contra hn
    have hx := Nat.minFac_sq_le_self hL hn
    have hpow := Nat.pow_le_pow_left (show q + 1 ≤ L.minFac by omega) 2
    omega
  exact ⟨hprime, by simpa [hprime.minFac_eq] using hq⟩

/-! ### Part 3: 507 kernel-verified `(k, r)` certificates (26,391 triples, zero `q` cap) -/

section Certs
set_option maxRecDepth 20000
set_option maxHeartbeats 800000

private lemma h_7_0 : KRProp 7 0 :=
  checkKR_sound 7 0 [] [] (by decide)

private lemma h_7_1 : KRProp 7 1 :=
  checkKR_sound 7 1 [(2,1), (3,1)] [] (by decide)

private lemma h_7_2 : KRProp 7 2 :=
  checkKR_sound 7 2 [(3,1), (5,1)] [(3,2)] (by decide)

private lemma h_7_3 : KRProp 7 3 :=
  checkKR_sound 7 3 [(2,2), (5,1)] [(1,2), (0,11)] (by decide)

private lemma h_7_4 : KRProp 7 4 :=
  checkKR_sound 7 4 [(3,1), (5,1)] [(1,2)] (by decide)

private lemma h_7_5 : KRProp 7 5 :=
  checkKR_sound 7 5 [(2,1), (3,1)] [] (by decide)

private lemma h_7_6 : KRProp 7 6 :=
  checkKR_sound 7 6 [] [] (by decide)

private lemma h_8_0 : KRProp 8 0 :=
  checkKR_sound 8 0 [] [] (by decide)

private lemma h_8_1 : KRProp 8 1 :=
  checkKR_sound 8 1 [(7,1)] [] (by decide)

private lemma h_8_2 : KRProp 8 2 :=
  checkKR_sound 8 2 [(3,1), (7,1)] [(0,5)] (by decide)

private lemma h_8_3 : KRProp 8 3 :=
  checkKR_sound 8 3 [(5,1), (7,1)] [(1,3)] (by decide)

private lemma h_8_4 : KRProp 8 4 :=
  checkKR_sound 8 4 [(5,1), (7,1)] [(5,3)] (by decide)

private lemma h_8_5 : KRProp 8 5 :=
  checkKR_sound 8 5 [(3,1), (7,1)] [(3,0)] (by decide)

private lemma h_8_6 : KRProp 8 6 :=
  checkKR_sound 8 6 [(7,1)] [] (by decide)

private lemma h_8_7 : KRProp 8 7 :=
  checkKR_sound 8 7 [] [] (by decide)

private lemma h_9_0 : KRProp 9 0 :=
  checkKR_sound 9 0 [] [] (by decide)

private lemma h_9_1 : KRProp 9 1 :=
  checkKR_sound 9 1 [(2,3)] [] (by decide)

private lemma h_9_2 : KRProp 9 2 :=
  checkKR_sound 9 2 [(2,2), (7,1)] [(0,2), (4,0)] (by decide)

private lemma h_9_3 : KRProp 9 3 :=
  checkKR_sound 9 3 [(2,3), (7,1)] [(1,2), (0,5), (0,13)] (by decide)

private lemma h_9_4 : KRProp 9 4 :=
  checkKR_sound 9 4 [(2,1), (5,1), (7,1)] [(0,2), (0,2), (7,0), (0,2)] (by decide)

private lemma h_9_5 : KRProp 9 5 :=
  checkKR_sound 9 5 [(2,3), (7,1)] [(1,5), (1,2), (2,13)] (by decide)

private lemma h_9_6 : KRProp 9 6 :=
  checkKR_sound 9 6 [(2,2), (7,1)] [(0,2), (0,2)] (by decide)

private lemma h_9_7 : KRProp 9 7 :=
  checkKR_sound 9 7 [(2,3)] [] (by decide)

private lemma h_9_8 : KRProp 9 8 :=
  checkKR_sound 9 8 [] [] (by decide)

private lemma h_10_0 : KRProp 10 0 :=
  checkKR_sound 10 0 [] [] (by decide)

private lemma h_10_1 : KRProp 10 1 :=
  checkKR_sound 10 1 [(3,2)] [] (by decide)

private lemma h_10_2 : KRProp 10 2 :=
  checkKR_sound 10 2 [(2,2), (3,2)] [(1,11), (0,7), (5,0)] (by decide)

private lemma h_10_3 : KRProp 10 3 :=
  checkKR_sound 10 3 [(2,2), (3,1), (7,1)] [(0,3), (8,0), (7,0), (0,3), (0,3), (0,3)] (by decide)

private lemma h_10_4 : KRProp 10 4 :=
  checkKR_sound 10 4 [(2,1), (3,2), (7,1)] [(0,2), (0,2), (5,11), (0,2), (5,17), (0,2)] (by decide)

private lemma h_10_5 : KRProp 10 5 :=
  checkKR_sound 10 5 [(2,1), (3,2), (7,1)] [(3,0), (1,0), (6,11), (0,5), (6,17), (0,11)] (by decide)

private lemma h_10_6 : KRProp 10 6 :=
  checkKR_sound 10 6 [(2,2), (3,1), (7,1)] [(0,3), (2,0), (1,0), (0,2), (0,3), (0,3)] (by decide)

private lemma h_10_7 : KRProp 10 7 :=
  checkKR_sound 10 7 [(2,2), (3,2)] [(1,0), (5,0), (3,0)] (by decide)

private lemma h_10_8 : KRProp 10 8 :=
  checkKR_sound 10 8 [(3,2)] [] (by decide)

private lemma h_10_9 : KRProp 10 9 :=
  checkKR_sound 10 9 [] [] (by decide)

private lemma h_11_0 : KRProp 11 0 :=
  checkKR_sound 11 0 [] [] (by decide)

private lemma h_11_1 : KRProp 11 1 :=
  checkKR_sound 11 1 [(2,1), (5,1)] [] (by decide)

private lemma h_11_2 : KRProp 11 2 :=
  checkKR_sound 11 2 [(3,2), (5,1)] [(5,0), (5,0)] (by decide)

private lemma h_11_3 : KRProp 11 3 :=
  checkKR_sound 11 3 [(2,3), (3,1), (5,1)] [(0,3), (7,0), (7,0), (8,0), (0,2), (0,3), (5,0), (0,3)] (by decide)

private lemma h_11_4 : KRProp 11 4 :=
  checkKR_sound 11 4 [(2,1), (3,1), (5,1), (7,1)] [(0,13), (0,2), (8,0), (7,0), (0,2), (5,0), (0,2), (7,0), (0,2)] (by decide)

private lemma h_11_5 : KRProp 11 5 :=
  checkKR_sound 11 5 [(2,2), (3,2), (7,1)] [(2,0), (3,0), (1,2), (3,0), (1,2), (0,2), (2,0), (1,2), (8,0), (0,13), (2,0)] (by decide)

private lemma h_11_6 : KRProp 11 6 :=
  checkKR_sound 11 6 [(2,1), (3,1), (5,1), (7,1)] [(3,0), (0,2), (0,2), (0,3), (3,0), (7,0), (0,2), (0,3), (0,2)] (by decide)

private lemma h_11_7 : KRProp 11 7 :=
  checkKR_sound 11 7 [(2,3), (3,1), (5,1)] [(4,0), (5,0), (2,0), (3,0), (4,0), (1,2), (0,23), (4,0)] (by decide)

private lemma h_11_8 : KRProp 11 8 :=
  checkKR_sound 11 8 [(3,2), (5,1)] [(5,0), (3,0)] (by decide)

private lemma h_11_9 : KRProp 11 9 :=
  checkKR_sound 11 9 [(2,1), (5,1)] [] (by decide)

private lemma h_11_10 : KRProp 11 10 :=
  checkKR_sound 11 10 [] [] (by decide)

private lemma h_12_0 : KRProp 12 0 :=
  checkKR_sound 12 0 [] [] (by decide)

private lemma h_12_1 : KRProp 12 1 :=
  checkKR_sound 12 1 [(11,1)] [] (by decide)

private lemma h_12_2 : KRProp 12 2 :=
  checkKR_sound 12 2 [(5,1), (11,1)] [(4,7)] (by decide)

private lemma h_12_3 : KRProp 12 3 :=
  checkKR_sound 12 3 [(3,1), (5,1), (11,1)] [(7,0), (9,0), (5,0), (2,7)] (by decide)

private lemma h_12_4 : KRProp 12 4 :=
  checkKR_sound 12 4 [(2,1), (3,1), (5,1), (11,1)] [(8,0), (1,0), (8,0), (0,2), (1,5), (6,0), (1,3), (0,2), (2,7)] (by decide)

private lemma h_12_5 : KRProp 12 5 :=
  checkKR_sound 12 5 [(2,1), (3,1), (7,1), (11,1)] [(2,3), (2,0), (3,0), (9,0), (1,2), (2,0), (9,0), (8,0), (2,0), (9,0)] (by decide)

private lemma h_12_6 : KRProp 12 6 :=
  checkKR_sound 12 6 [(2,1), (3,1), (7,1), (11,1)] [(5,13), (3,0), (4,0), (0,3), (2,0), (3,0), (0,5), (9,0), (3,0), (0,5)] (by decide)

private lemma h_12_7 : KRProp 12 7 :=
  checkKR_sound 12 7 [(2,1), (3,1), (5,1), (11,1)] [(5,0), (4,0), (5,0), (3,0), (4,0), (0,23), (1,13), (3,2), (5,0)] (by decide)

private lemma h_12_8 : KRProp 12 8 :=
  checkKR_sound 12 8 [(3,1), (5,1), (11,1)] [(6,0), (4,0), (1,23), (0,7)] (by decide)

private lemma h_12_9 : KRProp 12 9 :=
  checkKR_sound 12 9 [(5,1), (11,1)] [(3,0)] (by decide)

private lemma h_12_10 : KRProp 12 10 :=
  checkKR_sound 12 10 [(11,1)] [] (by decide)

private lemma h_12_11 : KRProp 12 11 :=
  checkKR_sound 12 11 [] [] (by decide)

private lemma h_13_0 : KRProp 13 0 :=
  checkKR_sound 13 0 [] [] (by decide)

private lemma h_13_1 : KRProp 13 1 :=
  checkKR_sound 13 1 [(2,2), (3,1)] [] (by decide)

private lemma h_13_2 : KRProp 13 2 :=
  checkKR_sound 13 2 [(2,1), (3,1), (11,1)] [(0,2), (1,5), (6,0)] (by decide)

private lemma h_13_3 : KRProp 13 3 :=
  checkKR_sound 13 3 [(2,2), (5,1), (11,1)] [(8,0), (4,0), (0,5), (0,2), (8,0), (7,0)] (by decide)

private lemma h_13_4 : KRProp 13 4 :=
  checkKR_sound 13 4 [(3,2), (5,1), (11,1)] [(7,0), (9,0), (1,2), (1,5), (5,7), (7,0), (7,0)] (by decide)

private lemma h_13_5 : KRProp 13 5 :=
  checkKR_sound 13 5 [(2,3), (3,2), (11,1)] [(9,0), (8,0), (8,0), (1,5), (0,3), (1,2), (9,0), (0,2), (3,0), (1,2), (0,7), (0,2), (3,2), (8,0), (1,5)] (by decide)

private lemma h_13_6 : KRProp 13 6 :=
  checkKR_sound 13 6 [(2,2), (3,1), (7,1), (11,1)] [(8,0), (7,0), (4,0), (2,0), (0,2), (0,2), (8,0), (0,3), (0,2), (0,2), (0,19), (0,2), (0,2), (9,0), (0,2), (0,2)] (by decide)

private lemma h_13_7 : KRProp 13 7 :=
  checkKR_sound 13 7 [(2,3), (3,2), (11,1)] [(4,0), (10,0), (0,5), (3,0), (5,0), (0,3), (1,5), (0,2), (0,5), (3,0), (4,0), (4,0), (0,29), (0,5), (3,0)] (by decide)

private lemma h_13_8 : KRProp 13 8 :=
  checkKR_sound 13 8 [(3,2), (5,1), (11,1)] [(3,0), (1,2), (5,0), (0,5), (3,0), (1,2), (3,0)] (by decide)

private lemma h_13_9 : KRProp 13 9 :=
  checkKR_sound 13 9 [(2,2), (5,1), (11,1)] [(3,7), (7,0), (5,0), (4,0), (4,7), (4,0)] (by decide)

private lemma h_13_10 : KRProp 13 10 :=
  checkKR_sound 13 10 [(2,1), (3,1), (11,1)] [(0,2), (4,0), (0,2)] (by decide)

private lemma h_13_11 : KRProp 13 11 :=
  checkKR_sound 13 11 [(2,2), (3,1)] [] (by decide)

private lemma h_13_12 : KRProp 13 12 :=
  checkKR_sound 13 12 [] [] (by decide)

private lemma h_14_0 : KRProp 14 0 :=
  checkKR_sound 14 0 [] [] (by decide)

private lemma h_14_1 : KRProp 14 1 :=
  checkKR_sound 14 1 [(13,1)] [] (by decide)

private lemma h_14_2 : KRProp 14 2 :=
  checkKR_sound 14 2 [(2,1), (3,1), (13,1)] [(6,0), (8,0), (5,0)] (by decide)

private lemma h_14_3 : KRProp 14 3 :=
  checkKR_sound 14 3 [(2,1), (11,1), (13,1)] [(5,0), (7,0), (0,5), (2,3)] (by decide)

private lemma h_14_4 : KRProp 14 4 :=
  checkKR_sound 14 4 [(5,1), (11,1), (13,1)] [(6,0), (11,0), (8,0), (6,0)] (by decide)

private lemma h_14_5 : KRProp 14 5 :=
  checkKR_sound 14 5 [(3,2), (11,1), (13,1)] [(12,0), (0,13), (0,19), (0,31), (0,3), (1,5), (0,67)] (by decide)

private lemma h_14_6 : KRProp 14 6 :=
  checkKR_sound 14 6 [(2,2), (3,1), (11,1), (13,1)] [(2,0), (1,3), (0,2), (0,3), (8,0), (7,0), (8,0), (0,2), (0,3), (0,3), (0,2), (0,5), (1,3), (0,2), (0,3), (0,3)] (by decide)

private lemma h_14_7 : KRProp 14 7 :=
  checkKR_sound 14 7 [(2,2), (3,1), (11,1), (13,1)] [(3,0), (2,3), (1,0), (0,7), (9,0), (8,0), (9,0), (3,0), (1,3), (1,3), (0,7), (0,3), (5,0), (1,2), (0,17), (1,3)] (by decide)

private lemma h_14_8 : KRProp 14 8 :=
  checkKR_sound 14 8 [(3,2), (11,1), (13,1)] [(2,0), (0,17), (4,0), (1,5), (0,3), (0,31), (1,5)] (by decide)

private lemma h_14_9 : KRProp 14 9 :=
  checkKR_sound 14 9 [(5,1), (11,1), (13,1)] [(2,0), (7,0), (1,3), (2,0)] (by decide)

private lemma h_14_10 : KRProp 14 10 :=
  checkKR_sound 14 10 [(2,1), (11,1), (13,1)] [(0,3), (0,11), (0,2), (6,0)] (by decide)

private lemma h_14_11 : KRProp 14 11 :=
  checkKR_sound 14 11 [(2,1), (3,1), (13,1)] [(0,3), (7,0), (3,0)] (by decide)

private lemma h_14_12 : KRProp 14 12 :=
  checkKR_sound 14 12 [(13,1)] [] (by decide)

private lemma h_14_13 : KRProp 14 13 :=
  checkKR_sound 14 13 [] [] (by decide)

private lemma h_15_0 : KRProp 15 0 :=
  checkKR_sound 15 0 [] [] (by decide)

private lemma h_15_1 : KRProp 15 1 :=
  checkKR_sound 15 1 [(2,1), (7,1)] [] (by decide)

private lemma h_15_2 : KRProp 15 2 :=
  checkKR_sound 15 2 [(7,1), (13,1)] [(7,0)] (by decide)

private lemma h_15_3 : KRProp 15 3 :=
  checkKR_sound 15 3 [(2,2), (7,1), (13,1)] [(5,0), (1,2), (6,0), (0,2), (5,0), (7,0)] (by decide)

private lemma h_15_4 : KRProp 15 4 :=
  checkKR_sound 15 4 [(7,1), (11,1), (13,1)] [(7,0), (5,0), (7,0), (7,0)] (by decide)

private lemma h_15_5 : KRProp 15 5 :=
  checkKR_sound 15 5 [(2,1), (7,1), (11,1), (13,1)] [(10,0), (0,2), (1,13), (3,0), (0,2), (7,0), (8,0), (11,0), (0,2), (2,3)] (by decide)

private lemma h_15_6 : KRProp 15 6 :=
  checkKR_sound 15 6 [(3,1), (7,1), (11,1), (13,1)] [(9,0), (7,0), (0,3), (11,0), (3,0), (7,0), (9,0), (9,0), (1,0), (0,3), (11,0)] (by decide)

private lemma h_15_7 : KRProp 15 7 :=
  checkKR_sound 15 7 [(2,3), (3,1), (11,1), (13,1)] [(4,0), (1,0), (2,0), (4,0), (12,0), (9,0), (11,0), (2,0), (12,0), (3,0), (5,0), (4,0), (1,0), (2,0), (4,0), (10,0), (13,0), (12,0), (3,0), (2,0), (4,0), (1,0), (2,0)] (by decide)

private lemma h_15_8 : KRProp 15 8 :=
  checkKR_sound 15 8 [(3,1), (7,1), (11,1), (13,1)] [(3,0), (3,0), (3,0), (2,0), (5,0), (9,0), (3,0), (11,0), (3,0), (3,0), (1,2)] (by decide)

private lemma h_15_9 : KRProp 15 9 :=
  checkKR_sound 15 9 [(2,1), (7,1), (11,1), (13,1)] [(3,0), (0,2), (5,0), (0,7), (0,2), (0,11), (12,0), (3,2), (0,2), (0,17)] (by decide)

private lemma h_15_10 : KRProp 15 10 :=
  checkKR_sound 15 10 [(7,1), (11,1), (13,1)] [(1,2), (3,0), (13,0), (0,5)] (by decide)

private lemma h_15_11 : KRProp 15 11 :=
  checkKR_sound 15 11 [(2,2), (7,1), (13,1)] [(2,0), (2,0), (0,7), (0,2), (1,2), (4,0)] (by decide)

private lemma h_15_12 : KRProp 15 12 :=
  checkKR_sound 15 12 [(7,1), (13,1)] [(0,3)] (by decide)

private lemma h_15_13 : KRProp 15 13 :=
  checkKR_sound 15 13 [(2,1), (7,1)] [] (by decide)

private lemma h_15_14 : KRProp 15 14 :=
  checkKR_sound 15 14 [] [] (by decide)

private lemma h_16_0 : KRProp 16 0 :=
  checkKR_sound 16 0 [] [] (by decide)

private lemma h_16_1 : KRProp 16 1 :=
  checkKR_sound 16 1 [(3,1), (5,1)] [] (by decide)

private lemma h_16_2 : KRProp 16 2 :=
  checkKR_sound 16 2 [(3,1), (5,1), (7,1)] [(0,13), (10,0), (5,0)] (by decide)

private lemma h_16_3 : KRProp 16 3 :=
  checkKR_sound 16 3 [(5,1), (7,1), (13,1)] [(11,0), (8,0), (7,0), (11,0)] (by decide)

private lemma h_16_4 : KRProp 16 4 :=
  checkKR_sound 16 4 [(3,1), (5,1), (7,1), (13,1)] [(10,0), (0,3), (7,0), (8,0), (10,0), (9,0), (8,0), (7,0), (0,3), (9,0)] (by decide)

private lemma h_16_5 : KRProp 16 5 :=
  checkKR_sound 16 5 [(3,1), (7,1), (11,1), (13,1)] [(1,0), (13,0), (7,0), (1,0), (9,0), (1,0), (8,0), (4,0), (2,0), (1,0), (13,0)] (by decide)

private lemma h_16_6 : KRProp 16 6 :=
  checkKR_sound 16 6 [(5,1), (7,1), (11,1), (13,1)] [(5,0), (4,0), (3,0), (4,0), (10,0), (2,0), (14,0), (5,0), (0,59), (2,0), (13,0)] (by decide)

private lemma h_16_7 : KRProp 16 7 :=
  checkKR_sound 16 7 [(3,2), (5,1), (11,1), (13,1)] [(12,0), (3,0), (1,0), (3,0), (1,3), (3,0), (1,0), (3,0), (11,0), (12,0), (0,17), (0,3), (1,0), (2,43), (2,0), (13,0), (4,0)] (by decide)

private lemma h_16_8 : KRProp 16 8 :=
  checkKR_sound 16 8 [(3,2), (5,1), (11,1), (13,1)] [(0,7), (4,0), (2,0), (4,0), (2,0), (4,0), (2,0), (4,0), (12,0), (13,0), (2,0), (0,7), (2,0), (0,5), (3,0), (0,7), (5,0)] (by decide)

private lemma h_16_9 : KRProp 16 9 :=
  checkKR_sound 16 9 [(5,1), (7,1), (11,1), (13,1)] [(2,0), (1,0), (1,0), (1,0), (13,0), (1,0), (2,0), (1,7), (1,0), (2,0), (1,0)] (by decide)

private lemma h_16_10 : KRProp 16 10 :=
  checkKR_sound 16 10 [(3,1), (7,1), (11,1), (13,1)] [(6,0), (6,0), (2,0), (6,0), (4,0), (2,0), (3,0), (2,0), (4,0), (6,0), (3,0)] (by decide)

private lemma h_16_11 : KRProp 16 11 :=
  checkKR_sound 16 11 [(3,1), (5,1), (7,1), (13,1)] [(7,0), (1,0), (8,0), (5,0), (1,0), (2,0), (7,0), (4,0), (1,0), (5,0)] (by decide)

private lemma h_16_12 : KRProp 16 12 :=
  checkKR_sound 16 12 [(5,1), (7,1), (13,1)] [(2,0), (2,0), (4,0), (2,0)] (by decide)

private lemma h_16_13 : KRProp 16 13 :=
  checkKR_sound 16 13 [(3,1), (5,1), (7,1)] [(7,0), (0,3), (3,0)] (by decide)

private lemma h_16_14 : KRProp 16 14 :=
  checkKR_sound 16 14 [(3,1), (5,1)] [] (by decide)

private lemma h_16_15 : KRProp 16 15 :=
  checkKR_sound 16 15 [] [] (by decide)

private lemma h_17_0 : KRProp 17 0 :=
  checkKR_sound 17 0 [] [] (by decide)

private lemma h_17_1 : KRProp 17 1 :=
  checkKR_sound 17 1 [(2,4)] [] (by decide)

private lemma h_17_2 : KRProp 17 2 :=
  checkKR_sound 17 2 [(2,3), (3,1), (5,1)] [(11,0), (4,0), (6,0), (5,0), (8,0), (5,0)] (by decide)

private lemma h_17_3 : KRProp 17 3 :=
  checkKR_sound 17 3 [(2,4), (5,1), (7,1)] [(5,0), (7,0), (11,0), (11,0), (9,0), (7,0), (10,0), (10,0), (7,0), (5,0), (7,0)] (by decide)

private lemma h_17_4 : KRProp 17 4 :=
  checkKR_sound 17 4 [(2,2), (5,1), (7,1), (13,1)] [(6,0), (12,0), (11,0), (6,0), (5,0), (5,0), (8,0), (5,0), (14,0), (14,0), (11,0), (2,0), (10,0), (11,0), (8,0), (11,0)] (by decide)

private lemma h_17_5 : KRProp 17 5 :=
  checkKR_sound 17 5 [(2,4), (3,1), (7,1), (13,1)] [(8,0), (7,0), (0,13), (12,0), (9,0), (2,0), (4,0), (13,0), (1,5), (8,0), (0,3), (0,7), (13,0), (13,0), (3,0), (11,0), (11,0), (7,0), (9,0), (12,0), (0,3), (13,0), (0,3), (7,0), (14,0), (7,0), (9,0), (8,0), (0,11)] (by decide)

private lemma h_17_6 : KRProp 17 6 :=
  checkKR_sound 17 6 [(2,3), (7,1), (11,1), (13,1)] [(2,0), (13,0), (0,2), (14,0), (2,0), (0,5), (4,0), (2,0), (8,0), (8,0), (2,0), (10,0), (13,0), (0,2), (2,0), (2,0), (1,3), (3,0), (0,2), (14,0), (3,0), (0,2), (14,0), (2,0)] (by decide)

private lemma h_17_7 : KRProp 17 7 :=
  checkKR_sound 17 7 [(2,4), (5,1), (11,1), (13,1)] [(9,0), (11,0), (2,7), (0,3), (11,0), (3,0), (3,0), (2,0), (5,0), (0,3), (11,0), (0,3), (1,2), (0,3), (11,0), (3,0), (2,0), (5,0), (3,0), (0,3), (5,0), (8,0), (4,0), (11,0), (0,3), (3,0), (2,0), (5,0), (12,0), (3,0), (0,3)] (by decide)

private lemma h_17_8 : KRProp 17 8 :=
  checkKR_sound 17 8 [(2,1), (3,2), (5,1), (11,1), (13,1)] [(2,0), (11,0), (3,0), (2,0), (2,0), (9,0), (2,0), (11,0), (14,0), (3,0), (6,0), (5,0), (2,0), (3,0), (3,0), (10,0), (0,11), (4,0), (5,0), (2,0), (13,0), (6,0), (3,0), (14,0), (9,0), (2,0), (3,0), (0,2), (5,0), (2,0), (5,0), (14,0), (3,0), (0,2), (3,0), (2,0), (3,0), (6,0)] (by decide)

private lemma h_17_9 : KRProp 17 9 :=
  checkKR_sound 17 9 [(2,4), (5,1), (11,1), (13,1)] [(11,0), (7,0), (4,0), (3,0), (1,3), (0,5), (5,0), (4,0), (3,0), (4,0), (13,0), (2,3), (3,0), (5,0), (6,0), (0,5), (14,0), (8,0), (5,0), (1,7), (0,7), (4,0), (1,5), (3,0), (11,0), (13,0), (4,0), (0,83), (5,0), (5,0), (0,43)] (by decide)

private lemma h_17_10 : KRProp 17 10 :=
  checkKR_sound 17 10 [(2,3), (7,1), (11,1), (13,1)] [(0,2), (2,0), (4,0), (4,0), (0,2), (3,0), (3,0), (8,0), (2,0), (2,0), (14,0), (2,0), (0,3), (4,0), (3,0), (2,0), (5,0), (12,0), (4,0), (0,2), (3,0), (4,0), (3,0), (0,2)] (by decide)

private lemma h_17_11 : KRProp 17 11 :=
  checkKR_sound 17 11 [(2,4), (3,1), (7,1), (13,1)] [(1,11), (7,0), (7,0), (3,0), (4,0), (8,0), (5,0), (4,0), (0,47), (3,0), (5,0), (0,5), (0,3), (7,0), (2,0), (0,7), (3,0), (0,5), (0,7), (0,2), (0,3), (4,0), (7,0), (3,0), (2,0), (5,0), (7,0), (4,0), (7,0)] (by decide)

private lemma h_17_12 : KRProp 17 12 :=
  checkKR_sound 17 12 [(2,2), (5,1), (7,1), (13,1)] [(0,2), (5,0), (7,0), (2,0), (0,2), (6,0), (0,2), (1,3), (2,0), (10,0), (5,0), (0,2), (5,0), (7,0), (2,0), (0,2)] (by decide)

private lemma h_17_13 : KRProp 17 13 :=
  checkKR_sound 17 13 [(2,4), (5,1), (7,1)] [(3,0), (0,3), (5,0), (9,0), (5,0), (6,0), (8,0), (3,0), (6,0), (0,3), (5,0)] (by decide)

private lemma h_17_14 : KRProp 17 14 :=
  checkKR_sound 17 14 [(2,3), (3,1), (5,1)] [(2,0), (4,0), (0,2), (4,0), (2,0), (8,0)] (by decide)

private lemma h_17_15 : KRProp 17 15 :=
  checkKR_sound 17 15 [(2,4)] [] (by decide)

private lemma h_17_16 : KRProp 17 16 :=
  checkKR_sound 17 16 [] [] (by decide)

private lemma h_18_0 : KRProp 18 0 :=
  checkKR_sound 18 0 [] [] (by decide)

private lemma h_18_1 : KRProp 18 1 :=
  checkKR_sound 18 1 [(17,1)] [] (by decide)

private lemma h_18_2 : KRProp 18 2 :=
  checkKR_sound 18 2 [(2,3), (17,1)] [(5,0), (1,5), (6,0)] (by decide)

private lemma h_18_3 : KRProp 18 3 :=
  checkKR_sound 18 3 [(2,3), (5,1), (17,1)] [(12,0), (9,0), (6,0), (5,0), (7,0), (12,0), (8,0), (7,0), (0,7)] (by decide)

private lemma h_18_4 : KRProp 18 4 :=
  checkKR_sound 18 4 [(2,2), (5,1), (7,1), (17,1)] [(7,0), (8,0), (7,0), (6,0), (8,0), (0,2), (6,0), (14,0), (9,0), (8,0), (10,0), (8,0), (0,2), (10,0), (7,0), (9,0)] (by decide)

private lemma h_18_5 : KRProp 18 5 :=
  checkKR_sound 18 5 [(2,2), (7,1), (13,1), (17,1)] [(9,0), (11,0), (1,2), (3,0), (0,17), (12,0), (1,2), (4,0), (11,0), (9,0), (13,0), (3,0), (8,0), (13,0), (11,0), (1,2), (9,0)] (by decide)

private lemma h_18_6 : KRProp 18 6 :=
  checkKR_sound 18 6 [(2,3), (7,1), (13,1), (17,1)] [(0,5), (14,0), (12,0), (7,0), (2,7), (4,0), (2,5), (13,0), (3,0), (2,7), (8,0), (4,0), (8,0), (0,5), (14,0), (8,0), (4,0), (9,0), (0,7), (0,5), (12,0), (13,0), (0,5), (14,0)] (by decide)

private lemma h_18_7 : KRProp 18 7 :=
  checkKR_sound 18 7 [(2,3), (11,1), (13,1), (17,1)] [(3,0), (0,17), (5,0), (13,0), (3,0), (3,7), (5,0), (4,0), (1,0), (12,0), (3,7), (9,0), (11,0), (6,0), (5,0), (0,19), (13,0), (0,5), (3,0), (1,7), (0,139), (13,0), (3,0), (4,0), (0,283)] (by decide)

private lemma h_18_8 : KRProp 18 8 :=
  checkKR_sound 18 8 [(2,1), (5,1), (11,1), (13,1), (17,1)] [(4,0), (10,0), (12,0), (0,2), (2,0), (2,0), (6,0), (4,0), (5,0), (10,0), (4,0), (2,0), (10,0), (14,0), (6,0), (14,0), (5,0), (2,0), (4,0), (2,0), (0,2), (14,0), (4,0), (6,0), (4,0)] (by decide)

private lemma h_18_9 : KRProp 18 9 :=
  checkKR_sound 18 9 [(2,1), (5,1), (11,1), (13,1), (17,1)] [(6,0), (11,0), (0,13), (1,0), (3,0), (3,0), (3,0), (5,0), (6,0), (11,0), (5,0), (3,0), (0,11), (15,0), (7,0), (4,0), (6,0), (3,0), (6,0), (3,0), (1,2), (15,0), (0,5), (15,0), (5,0)] (by decide)

private lemma h_18_10 : KRProp 18 10 :=
  checkKR_sound 18 10 [(2,3), (11,1), (13,1), (17,1)] [(0,7), (4,0), (4,0), (2,0), (0,11), (6,0), (4,0), (6,0), (4,0), (1,3), (6,0), (4,0), (1,3), (0,2), (8,0), (4,0), (1,41), (4,0), (0,7), (4,0), (4,0), (4,0), (0,107), (0,7), (4,0)] (by decide)

private lemma h_18_11 : KRProp 18 11 :=
  checkKR_sound 18 11 [(2,3), (7,1), (13,1), (17,1)] [(5,0), (4,0), (3,0), (1,11), (3,0), (4,0), (9,0), (1,0), (8,0), (3,0), (0,5), (2,3), (13,0), (5,0), (4,0), (9,0), (5,0), (0,31), (3,0), (0,5), (0,89), (3,0), (9,0), (4,0)] (by decide)

private lemma h_18_12 : KRProp 18 12 :=
  checkKR_sound 18 12 [(2,2), (7,1), (13,1), (17,1)] [(6,0), (0,2), (3,0), (0,5), (3,0), (2,0), (4,0), (4,0), (14,0), (6,0), (0,2), (6,0), (3,0), (4,0), (3,0), (4,0), (10,0)] (by decide)

private lemma h_18_13 : KRProp 18 13 :=
  checkKR_sound 18 13 [(2,2), (5,1), (7,1), (17,1)] [(9,0), (7,0), (3,0), (8,0), (11,0), (9,0), (5,0), (3,0), (5,0), (10,0), (10,0), (7,0), (1,2), (3,0), (9,0), (5,0)] (by decide)

private lemma h_18_14 : KRProp 18 14 :=
  checkKR_sound 18 14 [(2,3), (5,1), (17,1)] [(10,0), (8,0), (2,0), (6,0), (5,0), (4,0), (2,0), (11,0), (4,0)] (by decide)

private lemma h_18_15 : KRProp 18 15 :=
  checkKR_sound 18 15 [(2,3), (17,1)] [(3,0), (7,0), (3,0)] (by decide)

private lemma h_18_16 : KRProp 18 16 :=
  checkKR_sound 18 16 [(17,1)] [] (by decide)

private lemma h_18_17 : KRProp 18 17 :=
  checkKR_sound 18 17 [] [] (by decide)

private lemma h_19_0 : KRProp 19 0 :=
  checkKR_sound 19 0 [] [] (by decide)

private lemma h_19_1 : KRProp 19 1 :=
  checkKR_sound 19 1 [(2,1), (3,2)] [] (by decide)

private lemma h_19_2 : KRProp 19 2 :=
  checkKR_sound 19 2 [(3,2), (17,1)] [(5,0), (5,0)] (by decide)

private lemma h_19_3 : KRProp 19 3 :=
  checkKR_sound 19 3 [(2,4), (3,1), (17,1)] [(0,3), (12,0), (5,0), (0,5), (0,13), (5,0), (6,0), (0,3), (15,0), (6,0), (11,0)] (by decide)

private lemma h_19_4 : KRProp 19 4 :=
  checkKR_sound 19 4 [(2,2), (3,2), (5,1), (17,1)] [(8,0), (6,0), (13,0), (0,2), (9,0), (6,0), (7,0), (6,0), (9,0), (11,0), (0,2), (6,0), (7,0), (7,0), (10,0), (7,0), (10,0), (14,0), (5,0), (6,0), (0,2), (0,7), (6,0), (8,0)] (by decide)

private lemma h_19_5 : KRProp 19 5 :=
  checkKR_sound 19 5 [(2,3), (3,2), (7,1), (17,1)] [(2,0), (9,0), (8,0), (9,0), (9,0), (4,0), (11,0), (3,0), (12,0), (6,0), (2,0), (8,0), (0,11), (3,0), (1,2), (6,0), (12,0), (0,29), (7,0), (9,0), (8,0), (8,0), (11,0), (0,7), (0,2), (12,0), (4,0), (9,0), (12,0), (8,0), (0,11), (7,0), (9,0), (0,13), (8,0), (8,0)] (by decide)

private lemma h_19_6 : KRProp 19 6 :=
  checkKR_sound 19 6 [(2,2), (3,1), (7,1), (13,1), (17,1)] [(10,0), (9,0), (4,0), (4,0), (0,2), (4,0), (3,0), (0,2), (12,0), (7,0), (4,0), (13,0), (13,0), (10,0), (8,0), (4,0), (11,0), (15,0), (4,0), (8,0), (11,0), (13,0), (8,0), (9,0), (0,2), (0,2), (5,0), (4,0), (0,2), (3,0), (10,0), (14,0), (14,0), (4,0), (10,0), (9,0), (4,0), (0,2)] (by decide)

private lemma h_19_7 : KRProp 19 7 :=
  checkKR_sound 19 7 [(2,4), (3,2), (13,1), (17,1)] [(4,0), (9,0), (9,0), (10,0), (6,0), (0,3), (9,0), (11,0), (15,0), (13,0), (4,0), (13,0), (13,0), (2,29), (8,0), (9,0), (0,11), (9,0), (11,0), (5,0), (3,0), (1,5), (15,0), (4,0), (9,0), (9,0), (11,0), (13,0), (4,0), (10,0), (0,5), (9,0), (0,11), (6,0), (5,0), (3,0), (11,0), (12,0), (4,0), (0,11), (0,5), (0,97), (4,0), (0,2), (9,0), (9,0), (0,5), (0,113)] (by decide)

private lemma h_19_8 : KRProp 19 8 :=
  checkKR_sound 19 8 [(2,1), (3,2), (11,1), (13,1), (17,1)] [(6,0), (5,0), (4,0), (2,0), (0,2), (0,2), (5,0), (6,0), (5,0), (10,0), (5,0), (0,2), (14,0), (0,2), (5,0), (5,0), (14,0), (5,0), (10,0), (11,0), (5,0), (5,0), (4,0), (7,0), (6,0), (0,5), (0,2), (7,0), (6,0), (5,0), (0,2), (2,43), (0,2), (0,3), (0,2), (11,0), (5,0), (5,0), (6,0)] (by decide)

private lemma h_19_9 : KRProp 19 9 :=
  checkKR_sound 19 9 [(2,2), (5,1), (11,1), (13,1), (17,1)] [(5,0), (11,0), (5,0), (4,0), (6,0), (4,0), (8,0), (11,0), (4,0), (4,0), (2,0), (6,0), (3,0), (5,0), (4,0), (5,0), (13,0), (7,0), (5,0), (4,0), (5,0), (13,0), (6,0), (11,0), (13,0), (14,0), (7,0), (5,0), (0,2), (7,0), (5,0), (4,0), (14,0), (13,0), (0,2), (11,0), (13,0), (14,0), (0,127), (5,0)] (by decide)

private lemma h_19_10 : KRProp 19 10 :=
  checkKR_sound 19 10 [(2,1), (3,2), (11,1), (13,1), (17,1)] [(12,0), (13,0), (4,0), (4,0), (13,0), (4,0), (3,0), (13,0), (0,7), (0,2), (7,0), (4,0), (13,0), (4,0), (7,0), (7,0), (5,0), (7,0), (4,0), (5,0), (4,0), (11,0), (0,2), (4,0), (8,0), (7,0), (4,0), (9,0), (0,2), (7,0), (4,0), (0,103), (13,0), (11,0), (0,2), (5,0), (4,0), (7,0), (0,2)] (by decide)

private lemma h_19_11 : KRProp 19 11 :=
  checkKR_sound 19 11 [(2,4), (3,2), (13,1), (17,1)] [(5,0), (5,0), (15,0), (2,0), (8,0), (10,0), (9,0), (7,0), (3,0), (4,0), (5,0), (0,5), (3,7), (9,0), (14,0), (3,0), (0,29), (8,0), (5,0), (6,0), (7,0), (3,0), (4,0), (0,2), (5,0), (0,13), (8,0), (0,5), (6,0), (0,5), (5,0), (0,53), (9,0), (8,0), (9,0), (7,0), (3,0), (0,5), (0,2), (5,0), (8,0), (1,7), (5,0), (0,2), (0,7), (0,5), (0,463), (8,0)] (by decide)

private lemma h_19_12 : KRProp 19 12 :=
  checkKR_sound 19 12 [(2,2), (3,1), (7,1), (13,1), (17,1)] [(4,0), (0,3), (0,2), (10,0), (0,2), (10,0), (5,0), (9,0), (0,2), (5,0), (2,0), (9,0), (14,0), (0,2), (3,0), (8,0), (4,0), (6,0), (0,2), (0,2), (5,0), (4,0), (5,0), (3,0), (6,0), (4,0), (9,0), (0,2), (0,2), (9,0), (6,0), (0,2), (5,0), (0,2), (4,0), (15,0), (0,2), (0,2)] (by decide)

private lemma h_19_13 : KRProp 19 13 :=
  checkKR_sound 19 13 [(2,3), (3,2), (7,1), (17,1)] [(9,0), (0,17), (4,0), (5,0), (6,0), (4,0), (1,3), (9,0), (7,0), (6,0), (7,0), (7,0), (4,0), (9,0), (0,3), (5,0), (7,0), (7,0), (9,0), (10,0), (4,0), (2,5), (0,7), (4,0), (6,0), (11,0), (6,0), (5,0), (10,0), (7,0), (0,5), (1,2), (6,0), (7,0), (4,0), (6,0)] (by decide)

private lemma h_19_14 : KRProp 19 14 :=
  checkKR_sound 19 14 [(2,2), (3,2), (5,1), (17,1)] [(5,0), (4,0), (4,0), (6,0), (2,0), (4,0), (0,2), (10,0), (6,0), (8,0), (0,2), (5,0), (5,0), (0,2), (0,2), (5,0), (4,0), (6,0), (8,0), (4,0), (11,0), (5,0), (4,0), (5,0)] (by decide)

private lemma h_19_15 : KRProp 19 15 :=
  checkKR_sound 19 15 [(2,4), (3,1), (17,1)] [(9,0), (9,0), (11,0), (5,0), (7,0), (9,0), (4,0), (0,3), (3,0), (6,0), (9,0)] (by decide)

private lemma h_19_16 : KRProp 19 16 :=
  checkKR_sound 19 16 [(3,2), (17,1)] [(5,0), (7,0)] (by decide)

private lemma h_19_17 : KRProp 19 17 :=
  checkKR_sound 19 17 [(2,1), (3,2)] [] (by decide)

private lemma h_19_18 : KRProp 19 18 :=
  checkKR_sound 19 18 [] [] (by decide)

private lemma h_20_0 : KRProp 20 0 :=
  checkKR_sound 20 0 [] [] (by decide)

private lemma h_20_1 : KRProp 20 1 :=
  checkKR_sound 20 1 [(19,1)] [] (by decide)

private lemma h_20_2 : KRProp 20 2 :=
  checkKR_sound 20 2 [(3,2), (19,1)] [(11,0), (5,0)] (by decide)

private lemma h_20_3 : KRProp 20 3 :=
  checkKR_sound 20 3 [(3,1), (17,1), (19,1)] [(9,0), (12,0), (7,0), (15,0)] (by decide)

private lemma h_20_4 : KRProp 20 4 :=
  checkKR_sound 20 4 [(2,2), (3,1), (17,1), (19,1)] [(8,0), (12,0), (10,0), (9,0), (18,0), (8,0), (12,0), (0,2), (6,0), (8,0), (8,0), (10,0), (14,0), (0,2), (0,11), (13,0)] (by decide)

private lemma h_20_5 : KRProp 20 5 :=
  checkKR_sound 20 5 [(2,2), (3,2), (17,1), (19,1)] [(3,0), (1,0), (15,0), (11,0), (10,0), (17,0), (6,0), (7,0), (9,0), (11,0), (13,0), (1,2), (7,0), (9,0), (8,0), (7,0), (9,0), (15,0), (13,0), (15,0), (17,0), (13,0), (17,0), (9,0), (0,13), (8,0)] (by decide)

private lemma h_20_6 : KRProp 20 6 :=
  checkKR_sound 20 6 [(2,2), (3,1), (7,1), (17,1), (19,1)] [(5,0), (8,0), (13,0), (3,0), (10,0), (16,0), (12,0), (0,3), (1,0), (7,0), (8,0), (7,0), (2,0), (12,0), (10,0), (12,0), (14,0), (0,3), (8,0), (10,0), (2,0), (13,0), (4,0), (13,0), (3,0), (11,0), (16,0), (2,0), (16,0), (0,3), (0,3), (0,3), (12,0), (14,0), (13,0), (11,0), (0,3), (0,3)] (by decide)

private lemma h_20_7 : KRProp 20 7 :=
  checkKR_sound 20 7 [(2,2), (3,1), (13,1), (17,1), (19,1)] [(14,0), (2,0), (5,0), (3,0), (11,0), (3,0), (17,0), (1,0), (0,23), (2,0), (11,0), (6,0), (2,0), (5,0), (3,0), (1,3), (2,0), (9,0), (13,0), (9,0), (11,0), (0,3), (9,0), (6,0), (3,0), (16,0), (0,101), (11,0), (15,0), (17,0), (1,3), (1,3), (1,3), (11,0), (15,0), (2,0), (1,3), (13,0), (1,3)] (by decide)

private lemma h_20_8 : KRProp 20 8 :=
  checkKR_sound 20 8 [(2,1), (3,2), (13,1), (17,1), (19,1)] [(15,0), (6,0), (4,0), (11,0), (13,0), (4,0), (2,0), (0,2), (10,0), (10,0), (12,0), (13,0), (6,0), (4,0), (2,0), (13,0), (3,0), (0,7), (10,0), (11,0), (10,0), (4,0), (10,0), (4,0), (0,2), (13,0), (0,2), (12,0), (13,0), (0,37), (0,2), (12,0), (0,2), (12,0), (0,2), (3,41), (0,2), (1,29), (0,2)] (by decide)

private lemma h_20_9 : KRProp 20 9 :=
  checkKR_sound 20 9 [(2,1), (11,1), (13,1), (17,1), (19,1)] [(17,0), (16,0), (0,19), (5,0), (14,0), (5,0), (3,0), (13,0), (14,0), (5,0), (7,0), (4,0), (7,0), (5,0), (5,0), (0,11), (13,0), (5,0), (13,0), (5,0), (5,0), (0,13), (13,0), (0,23), (5,0), (0,31)] (by decide)

private lemma h_20_10 : KRProp 20 10 :=
  checkKR_sound 20 10 [(2,1), (11,1), (13,1), (17,1), (19,1)] [(0,3), (17,0), (14,0), (0,3), (6,0), (6,0), (2,0), (2,0), (15,0), (6,0), (5,0), (14,0), (5,0), (6,0), (3,0), (6,0), (14,0), (0,3), (14,0), (8,0), (6,0), (2,0), (2,0), (0,3), (6,0), (5,0)] (by decide)

private lemma h_20_11 : KRProp 20 11 :=
  checkKR_sound 20 11 [(2,1), (3,2), (13,1), (17,1), (19,1)] [(6,0), (9,0), (7,0), (5,0), (16,0), (7,0), (5,0), (0,7), (0,37), (6,0), (9,0), (16,0), (6,0), (7,0), (5,0), (0,47), (6,0), (7,0), (13,0), (14,0), (9,0), (4,0), (0,3), (7,0), (3,0), (9,0), (0,113), (15,0), (9,0), (8,0), (0,137), (1,5), (0,7), (15,0), (6,0), (0,7), (0,367), (6,0), (9,0)] (by decide)

private lemma h_20_12 : KRProp 20 12 :=
  checkKR_sound 20 12 [(2,2), (3,1), (13,1), (17,1), (19,1)] [(4,0), (2,0), (10,0), (8,0), (4,0), (2,0), (4,0), (6,0), (0,3), (7,0), (10,0), (2,0), (4,0), (10,0), (8,0), (4,0), (4,0), (2,0), (8,0), (14,0), (16,0), (2,0), (4,0), (2,0), (6,0), (4,0), (0,3), (0,2), (2,0), (4,0), (10,0), (6,0), (0,3), (13,0), (2,0), (4,0), (0,2), (0,3), (0,3)] (by decide)

private lemma h_20_13 : KRProp 20 13 :=
  checkKR_sound 20 13 [(2,2), (3,1), (7,1), (17,1), (19,1)] [(6,0), (8,0), (3,0), (10,0), (3,0), (8,0), (7,0), (1,0), (8,0), (8,0), (3,0), (5,0), (9,0), (5,0), (16,0), (5,0), (3,0), (1,2), (15,0), (0,17), (3,0), (5,0), (3,0), (3,0), (9,0), (7,0), (1,2), (3,0), (5,0), (0,11), (7,0), (0,23), (8,0), (3,0), (5,0), (0,211), (1,3), (7,0)] (by decide)

private lemma h_20_14 : KRProp 20 14 :=
  checkKR_sound 20 14 [(2,2), (3,2), (17,1), (19,1)] [(6,0), (4,0), (6,0), (8,0), (2,0), (6,0), (0,29), (11,0), (8,0), (6,0), (4,0), (2,0), (16,0), (2,0), (0,17), (0,23), (9,0), (6,0), (4,0), (6,0), (11,0), (2,0), (1,23), (2,2), (9,0), (6,0)] (by decide)

private lemma h_20_15 : KRProp 20 15 :=
  checkKR_sound 20 15 [(2,2), (3,1), (17,1), (19,1)] [(5,0), (7,0), (6,0), (3,0), (10,0), (7,0), (1,13), (11,0), (6,0), (10,0), (0,5), (5,0), (7,0), (12,0), (9,0), (0,3)] (by decide)

private lemma h_20_16 : KRProp 20 16 :=
  checkKR_sound 20 16 [(3,1), (17,1), (19,1)] [(4,0), (4,0), (1,5), (4,0)] (by decide)

private lemma h_20_17 : KRProp 20 17 :=
  checkKR_sound 20 17 [(3,2), (19,1)] [(5,0), (3,0)] (by decide)

private lemma h_20_18 : KRProp 20 18 :=
  checkKR_sound 20 18 [(19,1)] [] (by decide)

private lemma h_20_19 : KRProp 20 19 :=
  checkKR_sound 20 19 [] [] (by decide)

private lemma h_21_0 : KRProp 21 0 :=
  checkKR_sound 21 0 [] [] (by decide)

private lemma h_21_1 : KRProp 21 1 :=
  checkKR_sound 21 1 [(2,2), (5,1)] [] (by decide)

private lemma h_21_2 : KRProp 21 2 :=
  checkKR_sound 21 2 [(2,1), (5,1), (19,1)] [(0,2), (5,0), (10,0)] (by decide)

private lemma h_21_3 : KRProp 21 3 :=
  checkKR_sound 21 3 [(2,2), (3,1), (5,1), (19,1)] [(6,0), (5,0), (9,0), (9,0), (10,0), (10,0), (15,0), (6,0), (9,0), (10,0), (8,0), (5,0), (7,0)] (by decide)

private lemma h_21_4 : KRProp 21 4 :=
  checkKR_sound 21 4 [(3,1), (5,1), (17,1), (19,1)] [(9,0), (3,0), (7,0), (1,0), (7,0), (5,0), (7,0), (8,0), (7,0), (10,0)] (by decide)

private lemma h_21_5 : KRProp 21 5 :=
  checkKR_sound 21 5 [(2,4), (3,1), (17,1), (19,1)] [(14,0), (12,0), (19,0), (8,0), (11,0), (12,0), (10,0), (11,0), (9,0), (13,0), (3,0), (11,0), (11,0), (12,0), (14,0), (2,0), (14,0), (9,0), (11,0), (8,0), (8,0), (11,0), (12,0), (17,0), (9,0), (9,0), (19,0), (8,0), (11,0), (14,0)] (by decide)

private lemma h_21_6 : KRProp 21 6 :=
  checkKR_sound 21 6 [(2,3), (3,1), (5,1), (17,1), (19,1)] [(0,2), (13,0), (9,0), (8,0), (10,0), (0,2), (9,0), (12,0), (11,0), (13,0), (15,0), (14,0), (5,0), (0,2), (2,0), (12,0), (3,0), (0,2), (13,0), (11,0), (0,2), (12,0), (3,0), (3,0), (8,0), (10,0), (12,0), (9,0), (0,2), (13,0), (0,2), (7,0), (8,0), (10,0), (14,0), (9,0), (12,0), (3,0), (8,0), (15,0), (0,2), (9,0), (12,0), (9,0), (10,0), (11,0), (0,2), (15,0), (0,2), (8,0), (10,0)] (by decide)

private lemma h_21_7 : KRProp 21 7 :=
  checkKR_sound 21 7 [(2,4), (3,1), (5,1), (17,1), (19,1)] [(1,0), (0,5), (11,0), (4,0), (13,0), (9,0), (11,0), (12,0), (1,0), (10,0), (13,0), (4,0), (12,0), (13,0), (1,0), (0,5), (5,0), (6,0), (5,0), (3,0), (0,13), (10,0), (4,0), (13,0), (10,0), (2,0), (16,0), (13,0), (5,0), (4,0), (1,0), (8,0), (1,0), (10,0), (13,0), (10,0), (13,0), (13,0), (14,0), (4,0), (12,0), (8,0), (9,0), (11,0), (15,0), (9,0), (14,0), (10,0), (4,0), (1,0), (11,0), (11,0), (0,5), (10,0), (10,0), (1,0), (14,0), (13,0), (12,0), (0,83), (1,3), (0,2), (0,7), (9,0), (11,0), (0,7)] (by decide)

private lemma h_21_8 : KRProp 21 8 :=
  checkKR_sound 21 8 [(2,1), (3,1), (5,1), (13,1), (17,1), (19,1)] [(11,0), (10,0), (11,0), (1,0), (1,0), (2,0), (15,0), (14,0), (2,0), (0,13), (14,0), (1,0), (6,0), (5,0), (2,0), (1,0), (18,0), (1,0), (14,0), (1,0), (14,0), (7,0), (6,0), (1,0), (1,0), (2,0), (11,0), (14,0), (1,0), (10,0), (11,0), (2,0), (1,0), (0,2), (15,0), (11,0), (1,0), (0,2), (1,0), (14,0), (1,0), (1,0), (11,0), (14,0), (1,0), (0,2), (11,0), (1,0), (1,0), (2,0), (15,0), (14,0), (1,0), (10,0)] (by decide)

private lemma h_21_9 : KRProp 21 9 :=
  checkKR_sound 21 9 [(2,3), (5,1), (13,1), (17,1), (19,1)] [(13,0), (11,0), (13,0), (3,0), (10,0), (3,0), (12,0), (4,0), (3,0), (2,0), (15,0), (8,0), (7,0), (5,0), (0,11), (6,0), (3,0), (3,0), (2,0), (6,0), (2,0), (14,0), (0,19), (2,0), (7,0), (5,0), (15,0), (3,0), (16,0), (6,0), (6,0), (3,0), (2,0), (0,5), (0,2), (3,0), (15,0), (4,0), (2,0), (3,0), (6,0), (3,0), (0,2), (15,0), (0,41), (0,149), (18,0), (2,0), (0,5), (16,0), (0,2), (15,0), (1,353), (1,2)] (by decide)

private lemma h_21_10 : KRProp 21 10 :=
  checkKR_sound 21 10 [(2,2), (11,1), (13,1), (17,1), (19,1)] [(13,0), (3,0), (12,0), (14,0), (3,0), (12,0), (7,0), (2,0), (3,0), (4,0), (12,0), (3,0), (1,0), (17,0), (14,0), (1,0), (6,0), (2,0), (3,0), (6,0), (3,0), (3,0), (6,0), (7,0), (14,0), (3,0), (3,0), (4,0), (3,0), (3,0), (0,2), (7,0), (3,0), (16,0), (8,0), (13,0), (3,0), (6,0), (3,0), (3,0), (6,0)] (by decide)

private lemma h_21_11 : KRProp 21 11 :=
  checkKR_sound 21 11 [(2,3), (5,1), (13,1), (17,1), (19,1)] [(15,0), (5,0), (15,0), (0,5), (8,0), (4,0), (14,0), (6,0), (3,0), (4,0), (17,0), (10,0), (5,0), (7,0), (3,0), (2,0), (2,0), (0,5), (4,0), (17,0), (4,0), (16,0), (2,0), (4,0), (7,0), (7,0), (6,0), (5,0), (9,0), (8,0), (8,0), (15,0), (4,0), (17,0), (4,0), (5,0), (0,17), (6,0), (4,0), (5,0), (8,0), (0,5), (6,0), (17,0), (2,41), (8,0), (14,0), (4,0), (7,0), (18,0), (14,0), (17,0), (0,113), (0,127)] (by decide)

private lemma h_21_12 : KRProp 21 12 :=
  checkKR_sound 21 12 [(2,1), (3,1), (5,1), (13,1), (17,1), (19,1)] [(15,0), (6,0), (3,0), (0,2), (5,0), (5,0), (3,0), (8,0), (6,0), (3,0), (9,0), (5,0), (6,0), (3,0), (6,0), (3,0), (3,0), (3,0), (3,0), (5,0), (5,0), (3,0), (10,0), (0,2), (5,0), (6,0), (7,0), (6,0), (5,0), (6,0), (9,0), (6,0), (3,0), (6,0), (5,0), (6,0), (5,0), (6,0), (9,0), (6,0), (5,0), (6,0), (7,0), (8,0), (5,0), (6,0), (15,0), (6,0), (5,0), (6,0), (15,0), (0,2), (5,0), (6,0)] (by decide)

private lemma h_21_13 : KRProp 21 13 :=
  checkKR_sound 21 13 [(2,4), (3,1), (5,1), (17,1), (19,1)] [(4,0), (1,0), (8,0), (10,0), (16,0), (15,0), (6,0), (4,0), (5,0), (1,0), (9,0), (6,0), (4,0), (10,0), (3,0), (1,0), (4,0), (6,0), (7,0), (9,0), (5,0), (16,0), (10,0), (7,0), (9,0), (8,0), (3,0), (1,0), (9,0), (9,0), (5,0), (6,0), (7,0), (1,0), (4,0), (6,0), (0,2), (7,0), (11,0), (9,0), (7,0), (6,0), (7,0), (0,17), (4,0), (1,23), (6,0), (7,0), (0,5), (7,0), (1,0), (6,0), (1,0), (4,0), (0,5), (7,0), (0,2), (9,0), (10,0), (10,0), (0,71), (6,0), (7,0), (1,2), (0,41), (8,0)] (by decide)

private lemma h_21_14 : KRProp 21 14 :=
  checkKR_sound 21 14 [(2,3), (3,1), (5,1), (17,1), (19,1)] [(5,0), (4,0), (17,0), (0,2), (7,0), (6,0), (2,0), (10,0), (2,0), (11,0), (8,0), (2,0), (7,0), (9,0), (10,0), (6,0), (5,0), (8,0), (2,0), (9,0), (2,0), (11,0), (6,0), (7,0), (8,0), (2,0), (0,2), (9,0), (9,0), (4,0), (10,0), (7,0), (11,0), (8,0), (5,0), (5,0), (8,0), (0,2), (8,0), (7,0), (2,0), (10,0), (6,0), (9,0), (10,0), (0,2), (11,0), (7,0), (0,2), (0,2), (0,2)] (by decide)

private lemma h_21_15 : KRProp 21 15 :=
  checkKR_sound 21 15 [(2,4), (3,1), (17,1), (19,1)] [(6,0), (3,0), (1,0), (3,0), (1,0), (3,0), (1,0), (1,0), (5,0), (3,0), (1,0), (1,0), (1,0), (3,0), (7,0), (12,0), (1,0), (3,0), (1,0), (7,0), (3,0), (1,0), (3,0), (9,0), (3,0), (0,2), (1,0), (1,0), (7,0), (9,0)] (by decide)

private lemma h_21_16 : KRProp 21 16 :=
  checkKR_sound 21 16 [(3,1), (5,1), (17,1), (19,1)] [(2,0), (1,0), (1,0), (9,0), (1,0), (1,0), (4,0), (9,0), (1,0), (1,0)] (by decide)

private lemma h_21_17 : KRProp 21 17 :=
  checkKR_sound 21 17 [(2,2), (3,1), (5,1), (19,1)] [(3,0), (5,0), (3,0), (3,0), (10,0), (3,0), (5,0), (2,0), (3,0), (5,0), (2,0), (3,0), (5,0)] (by decide)

private lemma h_21_18 : KRProp 21 18 :=
  checkKR_sound 21 18 [(2,1), (5,1), (19,1)] [(6,0), (3,0), (3,0)] (by decide)

private lemma h_21_19 : KRProp 21 19 :=
  checkKR_sound 21 19 [(2,2), (5,1)] [] (by decide)

private lemma h_21_20 : KRProp 21 20 :=
  checkKR_sound 21 20 [] [] (by decide)

private lemma h_22_0 : KRProp 22 0 :=
  checkKR_sound 22 0 [] [] (by decide)

private lemma h_22_1 : KRProp 22 1 :=
  checkKR_sound 22 1 [(3,1), (7,1)] [] (by decide)

private lemma h_22_2 : KRProp 22 2 :=
  checkKR_sound 22 2 [(2,1), (3,1), (5,1), (7,1)] [(12,0), (8,0), (12,0), (6,0), (8,0), (5,0)] (by decide)

private lemma h_22_3 : KRProp 22 3 :=
  checkKR_sound 22 3 [(2,1), (5,1), (7,1), (19,1)] [(13,0), (4,0), (6,0), (14,0), (7,0), (4,0), (7,0), (8,0), (7,0)] (by decide)

private lemma h_22_4 : KRProp 22 4 :=
  checkKR_sound 22 4 [(3,2), (5,1), (7,1), (19,1)] [(6,0), (12,0), (6,0), (10,0), (14,0), (10,0), (9,0), (6,0), (2,0), (12,0), (6,0), (7,0), (10,0), (9,0), (14,0), (9,0)] (by decide)

private lemma h_22_5 : KRProp 22 5 :=
  checkKR_sound 22 5 [(3,2), (7,1), (17,1), (19,1)] [(14,0), (7,0), (8,0), (7,0), (11,0), (7,0), (11,0), (7,0), (7,0), (8,0), (11,0), (7,0), (8,0), (14,0), (7,0), (19,0), (11,0)] (by decide)

private lemma h_22_6 : KRProp 22 6 :=
  checkKR_sound 22 6 [(2,3), (3,1), (7,1), (17,1), (19,1)] [(2,0), (10,0), (3,0), (12,0), (14,0), (10,0), (4,0), (2,0), (2,0), (8,0), (8,0), (9,0), (12,0), (11,0), (10,0), (8,0), (12,0), (13,0), (10,0), (15,0), (13,0), (2,0), (12,0), (14,0), (12,0), (15,0), (7,0), (8,0), (7,0), (8,0), (10,0), (5,0), (9,0), (12,0), (13,0), (0,3), (2,0), (8,0), (10,0), (4,0), (9,0), (12,0), (11,0), (2,0), (8,0), (10,0), (9,0), (7,0), (17,0), (13,0), (0,3), (14,0)] (by decide)

private lemma h_22_7 : KRProp 22 7 :=
  checkKR_sound 22 7 [(2,3), (3,2), (5,1), (17,1), (19,1)] [(0,5), (1,0), (10,0), (5,0), (2,0), (4,0), (1,0), (11,0), (13,0), (12,0), (3,0), (11,0), (15,0), (3,0), (4,0), (9,0), (1,0), (13,0), (10,0), (13,0), (3,0), (12,0), (15,0), (2,0), (11,0), (15,0), (12,0), (13,0), (9,0), (3,0), (2,0), (10,0), (1,0), (2,0), (3,0), (13,0), (15,0), (1,0), (16,0), (8,0), (1,0), (12,0), (13,0), (10,0), (3,0), (6,0), (5,0), (2,0), (9,0), (11,0), (3,0), (10,0), (12,0), (1,0), (2,0), (5,0), (1,0), (8,0), (9,0), (11,0), (15,0), (13,0), (13,0), (4,0), (3,0), (9,0), (11,0), (1,0), (9,0), (5,0), (3,0), (11,0), (12,0), (1,0), (2,0), (11,0), (1,0), (17,0), (12,0), (12,0), (3,0)] (by decide)

private lemma h_22_8 : KRProp 22 8 :=
  checkKR_sound 22 8 [(2,1), (3,2), (5,1), (7,1), (17,1), (19,1)] [(5,0), (12,0), (12,0), (2,0), (14,0), (6,0), (10,0), (0,2), (6,0), (11,0), (3,0), (10,0), (15,0), (10,0), (2,0), (11,0), (14,0), (2,0), (3,0), (13,0), (18,0), (3,0), (11,0), (4,0), (19,0), (2,0), (12,0), (10,0), (2,0), (0,3), (6,0), (5,0), (0,2), (12,0), (0,2), (4,0), (2,0), (0,2), (18,0), (2,0), (7,0), (6,0), (5,0), (18,0), (2,0), (3,0), (6,0), (10,0), (11,0), (14,0), (2,0), (10,0), (13,0), (0,2), (10,0), (12,0), (13,0), (0,2), (2,0), (0,2), (14,0), (14,0), (2,0), (12,0), (6,0), (4,0), (2,0), (3,0), (18,0), (0,2), (12,0), (0,2), (14,0), (0,2), (14,0), (14,0), (6,0), (19,0), (0,193), (11,0), (14,0), (0,2)] (by decide)

private lemma h_22_9 : KRProp 22 9 :=
  checkKR_sound 22 9 [(2,1), (5,1), (7,1), (13,1), (17,1), (19,1)] [(11,0), (10,0), (11,0), (4,0), (13,0), (5,0), (8,0), (6,0), (3,0), (1,0), (3,0), (4,0), (2,0), (16,0), (4,0), (7,0), (7,0), (3,0), (1,0), (8,0), (11,0), (2,0), (7,0), (14,0), (5,0), (8,0), (4,0), (7,0), (11,0), (14,0), (19,0), (7,0), (13,0), (5,0), (1,0), (2,0), (20,0), (20,0), (4,0), (3,0), (1,2), (7,0), (5,0), (20,0), (13,0), (4,0), (20,0), (11,0), (13,0), (4,0), (13,0), (20,0), (0,67), (7,0), (14,0)] (by decide)

private lemma h_22_10 : KRProp 22 10 :=
  checkKR_sound 22 10 [(2,2), (3,1), (7,1), (13,1), (17,1), (19,1)] [(18,0), (3,0), (3,0), (6,0), (6,0), (0,2), (4,0), (8,0), (2,0), (6,0), (3,0), (12,0), (7,0), (4,0), (2,0), (0,3), (7,0), (4,0), (4,0), (3,0), (14,0), (17,0), (4,0), (3,0), (0,19), (8,0), (4,0), (0,3), (4,0), (6,0), (2,0), (15,0), (3,0), (0,3), (6,0), (4,0), (3,0), (6,0), (2,0), (4,0), (2,17), (0,7), (11,0), (6,0), (14,0), (3,0), (1,5), (17,0), (8,0), (6,0), (18,0), (2,0), (4,0), (6,0), (3,0), (6,0), (2,0), (4,0), (3,0), (16,0), (0,2), (2,0), (0,3), (13,0), (2,0), (7,0), (17,0), (14,0), (3,0), (0,2), (17,0), (4,0), (0,2), (8,0), (6,0), (4,0), (4,0), (0,167), (0,2), (2,0), (0,3), (3,0), (0,389), (7,0)] (by decide)

private lemma h_22_11 : KRProp 22 11 :=
  checkKR_sound 22 11 [(2,2), (3,1), (7,1), (13,1), (17,1), (19,1)] [(15,0), (4,0), (4,0), (5,0), (15,0), (1,2), (5,0), (9,0), (7,0), (7,0), (4,0), (13,0), (8,0), (14,0), (3,0), (2,0), (8,0), (13,0), (5,0), (4,0), (3,0), (7,0), (18,0), (4,0), (17,0), (1,0), (7,0), (3,0), (2,0), (18,0), (3,0), (16,0), (4,0), (4,0), (7,0), (3,0), (4,0), (7,0), (3,0), (5,0), (3,17), (9,0), (12,0), (4,0), (0,3), (4,0), (7,0), (18,0), (5,0), (1,0), (12,0), (3,0), (9,0), (7,0), (4,0), (7,0), (13,0), (0,5), (4,0), (17,0), (7,0), (13,0), (1,0), (9,0), (3,0), (8,0), (13,0), (15,0), (4,0), (17,0), (9,0), (0,5), (4,0), (2,0), (13,0), (8,0), (5,0), (17,0), (7,0), (15,0), (4,0), (4,0), (7,0), (8,0)] (by decide)

private lemma h_22_12 : KRProp 22 12 :=
  checkKR_sound 22 12 [(2,1), (5,1), (7,1), (13,1), (17,1), (19,1)] [(2,0), (1,0), (6,0), (2,0), (1,0), (1,0), (0,2), (2,0), (1,0), (1,0), (1,0), (2,0), (8,0), (1,0), (1,0), (2,0), (2,0), (1,0), (1,0), (2,0), (14,0), (1,0), (1,0), (2,0), (1,0), (2,0), (1,0), (1,0), (5,0), (2,0), (1,0), (1,0), (2,0), (1,0), (1,0), (1,0), (8,0), (2,0), (1,0), (6,0), (1,0), (1,0), (1,0), (14,0), (1,0), (1,0), (2,0), (14,0), (1,0), (1,0), (2,0), (8,0), (1,0), (1,0), (2,0)] (by decide)

private lemma h_22_13 : KRProp 22 13 :=
  checkKR_sound 22 13 [(2,1), (3,2), (5,1), (7,1), (17,1), (19,1)] [(1,0), (2,0), (17,0), (2,0), (4,0), (11,0), (15,0), (2,0), (5,0), (9,0), (7,0), (3,0), (2,0), (1,0), (2,0), (4,0), (4,0), (2,0), (8,0), (2,0), (4,0), (1,0), (3,0), (9,0), (2,0), (2,0), (0,79), (7,0), (2,0), (2,0), (11,0), (7,0), (7,0), (4,0), (0,101), (2,0), (2,0), (1,0), (2,0), (2,0), (3,0), (2,0), (10,0), (2,0), (7,0), (1,0), (2,0), (0,3), (7,0), (19,0), (2,0), (15,0), (6,0), (2,0), (7,0), (5,0), (0,37), (6,0), (15,0), (2,0), (2,0), (9,0), (1,0), (1,2), (2,0), (2,0), (7,0), (1,0), (2,0), (19,0), (0,3), (2,0), (7,0), (11,0), (10,0), (4,0), (2,0), (0,3), (7,0), (1,2), (11,0), (9,0)] (by decide)

private lemma h_22_14 : KRProp 22 14 :=
  checkKR_sound 22 14 [(2,3), (3,2), (5,1), (17,1), (19,1)] [(2,0), (0,13), (2,0), (6,0), (2,0), (8,0), (8,0), (3,0), (5,0), (3,0), (3,0), (6,0), (0,5), (3,0), (2,0), (3,0), (2,0), (2,0), (17,0), (5,0), (3,0), (2,0), (3,0), (2,0), (4,0), (4,0), (3,0), (5,0), (19,0), (3,0), (2,0), (4,0), (8,0), (2,0), (3,0), (6,0), (3,0), (3,0), (2,0), (12,0), (8,0), (3,0), (3,0), (2,0), (3,0), (4,0), (12,0), (2,0), (4,0), (11,0), (3,0), (6,0), (19,0), (5,0), (2,0), (4,0), (8,0), (8,0), (2,0), (3,0), (6,0), (2,0), (6,0), (1,5), (3,0), (2,0), (2,0), (8,0), (2,0), (12,0), (3,0), (6,0), (4,0), (8,0), (2,0), (4,0), (8,0), (3,0), (6,0), (5,0), (3,0)] (by decide)

private lemma h_22_15 : KRProp 22 15 :=
  checkKR_sound 22 15 [(2,3), (3,1), (7,1), (17,1), (19,1)] [(4,0), (1,0), (7,0), (4,0), (8,0), (5,0), (3,0), (1,5), (4,0), (17,0), (4,0), (0,3), (3,0), (8,0), (1,0), (7,0), (1,0), (3,0), (8,0), (5,0), (7,0), (4,0), (4,0), (4,0), (4,0), (3,0), (19,0), (2,0), (1,0), (8,0), (1,0), (8,0), (8,0), (0,3), (5,0), (4,0), (9,0), (3,0), (4,0), (4,0), (4,0), (11,0), (7,0), (4,0), (17,0), (1,0), (8,0), (1,0), (0,3), (0,3), (4,0), (8,0)] (by decide)

private lemma h_22_16 : KRProp 22 16 :=
  checkKR_sound 22 16 [(3,2), (7,1), (17,1), (19,1)] [(2,0), (4,0), (7,0), (2,0), (2,0), (2,0), (10,0), (5,0), (2,0), (2,0), (2,0), (10,0), (4,0), (4,0), (2,0), (2,0), (2,0)] (by decide)

private lemma h_22_17 : KRProp 22 17 :=
  checkKR_sound 22 17 [(3,2), (5,1), (7,1), (19,1)] [(6,0), (3,0), (3,0), (3,0), (3,0), (11,0), (5,0), (7,0), (7,0), (8,0), (3,0), (3,0), (3,0), (3,0), (3,0), (3,0)] (by decide)

private lemma h_22_18 : KRProp 22 18 :=
  checkKR_sound 22 18 [(2,1), (5,1), (7,1), (19,1)] [(6,0), (4,0), (9,0), (8,0), (7,0), (4,0), (5,0), (8,0), (4,0)] (by decide)

private lemma h_22_19 : KRProp 22 19 :=
  checkKR_sound 22 19 [(2,1), (3,1), (5,1), (7,1)] [(4,0), (7,0), (7,0), (5,0), (11,0), (3,0)] (by decide)

private lemma h_22_20 : KRProp 22 20 :=
  checkKR_sound 22 20 [(3,1), (7,1)] [] (by decide)

private lemma h_22_21 : KRProp 22 21 :=
  checkKR_sound 22 21 [] [] (by decide)

private lemma h_23_0 : KRProp 23 0 :=
  checkKR_sound 23 0 [] [] (by decide)

private lemma h_23_1 : KRProp 23 1 :=
  checkKR_sound 23 1 [(2,1), (11,1)] [] (by decide)

private lemma h_23_2 : KRProp 23 2 :=
  checkKR_sound 23 2 [(3,1), (7,1), (11,1)] [(5,0), (6,0), (14,0)] (by decide)

private lemma h_23_3 : KRProp 23 3 :=
  checkKR_sound 23 3 [(2,2), (5,1), (7,1), (11,1)] [(10,0), (10,0), (15,0), (7,0), (7,0), (8,0), (6,0), (9,0), (7,0), (9,0), (7,0), (8,0), (5,0), (7,0)] (by decide)

private lemma h_23_4 : KRProp 23 4 :=
  checkKR_sound 23 4 [(5,1), (7,1), (11,1), (19,1)] [(17,0), (9,0), (7,0), (5,0), (5,0), (11,0), (9,0), (11,0), (15,0), (11,0), (15,0)] (by decide)

private lemma h_23_5 : KRProp 23 5 :=
  checkKR_sound 23 5 [(2,1), (3,2), (7,1), (11,1), (19,1)] [(3,0), (2,0), (13,0), (4,0), (11,0), (0,2), (9,0), (8,0), (11,0), (8,0), (10,0), (14,0), (8,0), (4,0), (7,0), (11,0), (8,0), (3,0), (19,0), (7,0), (8,0), (19,0), (14,0), (11,0), (0,2), (14,0), (10,0), (15,0), (8,0), (11,0), (10,0), (7,0), (0,2), (7,0), (8,0), (11,0)] (by decide)

private lemma h_23_6 : KRProp 23 6 :=
  checkKR_sound 23 6 [(3,1), (7,1), (11,1), (17,1), (19,1)] [(5,0), (9,0), (15,0), (3,0), (7,0), (9,0), (11,0), (0,3), (8,0), (15,0), (8,0), (13,0), (13,0), (18,0), (11,0), (7,0), (7,0), (0,5), (11,0), (13,0), (13,0), (17,0), (0,3), (17,0), (13,0)] (by decide)

private lemma h_23_7 : KRProp 23 7 :=
  checkKR_sound 23 7 [(2,4), (3,1), (11,1), (17,1), (19,1)] [(9,0), (9,0), (4,0), (15,0), (8,0), (12,0), (5,0), (18,0), (3,0), (13,0), (0,3), (3,0), (15,0), (5,0), (10,0), (16,0), (2,0), (5,0), (0,5), (3,0), (13,0), (12,0), (3,0), (5,0), (9,0), (11,0), (15,0), (11,0), (11,0), (13,0), (6,0), (3,0), (3,0), (0,2), (4,0), (15,0), (0,5), (11,0), (14,0), (0,3), (8,0), (9,0), (3,0), (12,0), (9,0), (10,0), (13,0), (18,0), (0,2), (4,0), (11,0), (6,0), (5,0), (12,0), (9,0), (3,0), (13,0), (12,0), (0,2), (9,0), (11,0), (0,31), (15,0), (10,0), (13,0), (19,0), (3,0), (1,3)] (by decide)

private lemma h_23_8 : KRProp 23 8 :=
  checkKR_sound 23 8 [(2,1), (3,2), (5,1), (11,1), (17,1), (19,1)] [(14,0), (11,0), (11,0), (7,0), (0,2), (5,0), (12,0), (13,0), (11,0), (11,0), (3,0), (11,0), (0,2), (10,0), (5,0), (9,0), (7,0), (17,0), (3,0), (13,0), (10,0), (12,0), (3,0), (9,0), (4,0), (0,2), (3,0), (12,0), (14,0), (11,0), (5,0), (3,0), (11,0), (0,2), (3,0), (10,0), (15,0), (3,0), (0,2), (14,0), (9,0), (9,0), (3,0), (7,0), (11,0), (3,0), (2,0), (15,0), (0,2), (9,0), (0,2), (11,0), (14,0), (19,0), (0,2), (13,0), (18,0), (11,0), (3,0), (0,3), (5,0), (20,0), (0,2), (5,0), (12,0), (18,0), (15,0), (2,0), (18,0), (0,7), (5,0), (7,0), (10,0), (11,0), (0,2), (3,0), (19,0), (13,0), (18,0), (9,0), (3,0), (11,0), (0,2)] (by decide)

private lemma h_23_9 : KRProp 23 9 :=
  checkKR_sound 23 9 [(2,2), (5,1), (7,1), (11,1), (17,1), (19,1)] [(1,2), (16,0), (2,0), (16,0), (13,0), (14,0), (12,0), (15,0), (12,0), (15,0), (0,41), (10,0), (7,0), (13,0), (11,0), (15,0), (4,0), (3,0), (8,0), (7,0), (5,0), (11,0), (14,0), (0,11), (2,0), (20,0), (0,79), (18,0), (12,0), (4,0), (13,0), (20,0), (7,0), (15,0), (7,0), (5,0), (0,251), (3,0), (8,0), (10,0), (4,0), (4,0), (8,0), (7,0), (2,0), (14,0), (8,0), (7,0), (0,2), (5,0), (10,0), (6,0), (3,0), (4,0), (0,2), (11,0), (16,0), (14,0), (1,3), (14,0), (13,0), (6,0), (3,0), (14,0), (16,0), (12,0), (12,0), (0,5), (0,11), (11,0), (3,0), (8,0), (3,0), (7,0), (13,0), (0,2), (5,0), (0,563), (20,0), (0,5), (11,0), (0,2), (11,0), (0,167)] (by decide)

private lemma h_23_10 : KRProp 23 10 :=
  checkKR_sound 23 10 [(2,1), (7,1), (11,1), (13,1), (17,1), (19,1)] [(13,0), (0,2), (3,0), (3,0), (5,0), (9,0), (14,0), (3,0), (0,2), (12,0), (3,0), (6,0), (15,0), (5,0), (0,3), (14,0), (8,0), (12,0), (3,0), (17,0), (6,0), (0,2), (0,3), (11,0), (4,0), (9,0), (3,0), (1,2), (0,2), (3,0), (3,0), (13,0), (20,0), (0,3), (3,0), (5,0), (8,0), (3,0), (0,2), (3,0), (18,0), (3,0), (0,2), (4,0), (8,0), (3,0), (11,0), (7,0), (4,0), (14,0), (3,0), (9,0), (14,0), (3,0), (3,0)] (by decide)

private lemma h_23_11 : KRProp 23 11 :=
  checkKR_sound 23 11 [(2,3), (3,1), (7,1), (13,1), (17,1), (19,1)] [(2,0), (7,0), (4,0), (9,0), (5,0), (3,0), (4,0), (3,0), (6,0), (8,0), (13,0), (2,0), (5,0), (4,0), (6,0), (4,0), (0,3), (20,0), (4,0), (3,0), (7,0), (9,0), (15,0), (3,0), (14,0), (5,0), (6,0), (9,0), (12,0), (7,0), (3,0), (0,19), (5,0), (8,0), (4,0), (4,0), (12,0), (13,0), (13,0), (15,0), (14,0), (14,0), (17,0), (2,0), (18,0), (3,0), (6,0), (4,0), (4,0), (9,0), (7,0), (3,0), (0,3), (7,0), (0,3), (2,0), (15,0), (5,0), (5,0), (10,0), (4,0), (4,0), (8,0), (3,0), (17,0), (4,0), (2,0), (14,0), (0,3), (6,0), (7,0), (4,0), (8,0), (3,0), (15,0), (13,0), (4,0), (4,0), (9,0), (6,0), (18,0), (2,0), (4,0), (15,0), (19,0), (5,0), (13,0), (3,0), (2,0), (4,0), (3,0), (4,0), (0,41), (13,0), (4,0), (18,0), (4,0), (17,0), (8,0), (8,0), (16,0), (3,0), (9,0), (2,0), (8,0), (8,0), (5,0), (0,2), (4,0), (4,0), (8,0), (3,0), (17,0), (4,0), (2,0)] (by decide)

private lemma h_23_12 : KRProp 23 12 :=
  checkKR_sound 23 12 [(2,1), (7,1), (11,1), (13,1), (17,1), (19,1)] [(7,0), (14,0), (16,0), (5,0), (7,0), (1,2), (11,0), (7,0), (5,0), (2,0), (13,0), (5,0), (0,19), (4,0), (4,0), (10,0), (7,0), (3,0), (8,0), (4,0), (8,0), (13,0), (5,0), (19,0), (0,2), (2,0), (10,0), (3,0), (0,2), (0,41), (0,2), (9,0), (0,2), (3,0), (5,0), (7,0), (9,0), (19,0), (5,0), (16,0), (9,0), (7,0), (2,0), (11,0), (0,2), (5,0), (0,2), (9,0), (17,0), (19,0), (14,0), (4,0), (0,2), (5,0), (0,2)] (by decide)

private lemma h_23_13 : KRProp 23 13 :=
  checkKR_sound 23 13 [(2,2), (5,1), (7,1), (11,1), (17,1), (19,1)] [(0,3), (8,0), (6,0), (0,53), (2,0), (18,0), (2,0), (7,0), (2,0), (0,3), (2,0), (14,0), (2,0), (17,0), (3,0), (9,0), (0,2), (3,0), (5,0), (14,0), (15,0), (5,0), (3,0), (4,0), (6,0), (2,0), (2,0), (0,3), (2,0), (7,0), (2,0), (12,0), (2,0), (0,3), (2,0), (9,0), (2,0), (5,0), (0,3), (8,0), (15,0), (3,0), (12,0), (11,0), (6,0), (8,0), (0,3), (0,11), (2,0), (2,0), (2,0), (3,0), (2,0), (0,3), (2,0), (15,0), (2,0), (12,0), (2,0), (0,3), (17,0), (3,0), (11,0), (0,2), (5,0), (18,0), (8,0), (3,0), (0,5), (0,2), (7,0), (0,3), (0,2), (2,0), (0,3), (2,0), (2,0), (2,0), (0,2), (2,0), (0,3), (2,0), (15,0), (2,0)] (by decide)

private lemma h_23_14 : KRProp 23 14 :=
  checkKR_sound 23 14 [(2,1), (3,2), (5,1), (11,1), (17,1), (19,1)] [(4,0), (13,0), (5,0), (13,0), (11,0), (3,0), (3,0), (3,0), (3,0), (9,0), (4,0), (3,0), (0,2), (0,2), (9,0), (17,0), (2,0), (0,2), (9,0), (4,0), (5,0), (19,0), (4,0), (4,0), (3,0), (10,0), (9,0), (18,0), (3,0), (5,0), (3,0), (8,0), (3,0), (0,2), (3,0), (4,0), (8,0), (5,0), (10,0), (11,0), (5,0), (6,0), (9,0), (2,0), (0,2), (9,0), (4,0), (11,0), (3,0), (3,0), (0,2), (3,0), (10,0), (4,0), (8,0), (3,0), (3,0), (1,2), (9,0), (7,0), (0,2), (13,0), (5,0), (11,0), (20,0), (3,0), (0,2), (8,0), (2,0), (7,0), (5,0), (3,0), (0,2), (3,0), (3,0), (9,0), (0,2), (19,0), (3,0), (3,0), (9,0), (3,0), (0,2)] (by decide)

private lemma h_23_15 : KRProp 23 15 :=
  checkKR_sound 23 15 [(2,4), (3,1), (11,1), (17,1), (19,1)] [(0,3), (14,0), (7,0), (4,0), (3,0), (4,0), (13,0), (11,0), (4,0), (4,0), (5,0), (4,0), (19,0), (7,0), (10,0), (5,0), (3,0), (5,0), (6,0), (4,0), (11,0), (4,0), (4,0), (13,0), (3,0), (0,3), (4,0), (3,0), (9,0), (9,0), (3,0), (7,0), (0,7), (6,0), (11,0), (6,0), (3,0), (3,0), (12,0), (4,0), (16,0), (0,17), (4,0), (0,2), (10,0), (4,0), (0,3), (3,0), (19,0), (5,0), (9,0), (3,0), (7,0), (0,2), (6,0), (8,0), (0,3), (20,0), (4,0), (3,0), (5,0), (7,0), (3,0), (4,0), (4,0), (13,0), (4,0), (11,0)] (by decide)

private lemma h_23_16 : KRProp 23 16 :=
  checkKR_sound 23 16 [(3,1), (7,1), (11,1), (17,1), (19,1)] [(5,0), (5,0), (9,0), (11,0), (3,0), (11,0), (5,0), (4,0), (8,0), (9,0), (7,0), (6,0), (8,0), (5,0), (1,2), (5,0), (0,17), (9,0), (7,0), (9,0), (9,0), (3,0), (5,0), (9,0), (11,0)] (by decide)

private lemma h_23_17 : KRProp 23 17 :=
  checkKR_sound 23 17 [(2,1), (3,2), (7,1), (11,1), (19,1)] [(3,0), (3,0), (3,0), (6,0), (15,0), (14,0), (11,0), (3,0), (3,0), (10,0), (3,0), (10,0), (3,0), (7,0), (5,0), (0,7), (11,0), (7,0), (7,0), (3,0), (9,0), (3,0), (3,0), (2,0), (6,0), (6,0), (8,0), (5,0), (6,0), (8,0), (6,0), (3,0), (14,0), (3,0), (3,0), (3,0)] (by decide)

private lemma h_23_18 : KRProp 23 18 :=
  checkKR_sound 23 18 [(5,1), (7,1), (11,1), (19,1)] [(11,0), (7,0), (4,0), (8,0), (3,0), (8,0), (12,0), (7,0), (15,0), (7,0), (7,0)] (by decide)

private lemma h_23_19 : KRProp 23 19 :=
  checkKR_sound 23 19 [(2,2), (5,1), (7,1), (11,1)] [(3,0), (5,0), (12,0), (5,0), (5,0), (9,0), (8,0), (4,0), (8,0), (12,0), (5,0), (0,2), (5,0), (4,0)] (by decide)

private lemma h_23_20 : KRProp 23 20 :=
  checkKR_sound 23 20 [(3,1), (7,1), (11,1)] [(11,0), (5,0), (9,0)] (by decide)

private lemma h_23_21 : KRProp 23 21 :=
  checkKR_sound 23 21 [(2,1), (11,1)] [] (by decide)

private lemma h_23_22 : KRProp 23 22 :=
  checkKR_sound 23 22 [] [] (by decide)

private lemma h_24_0 : KRProp 24 0 :=
  checkKR_sound 24 0 [] [] (by decide)

private lemma h_24_1 : KRProp 24 1 :=
  checkKR_sound 24 1 [(23,1)] [] (by decide)

private lemma h_24_2 : KRProp 24 2 :=
  checkKR_sound 24 2 [(11,1), (23,1)] [(13,0)] (by decide)

private lemma h_24_3 : KRProp 24 3 :=
  checkKR_sound 24 3 [(7,1), (11,1), (23,1)] [(11,0), (6,0), (14,0), (7,0)] (by decide)

private lemma h_24_4 : KRProp 24 4 :=
  checkKR_sound 24 4 [(5,1), (7,1), (11,1), (23,1)] [(11,0), (15,0), (12,0), (10,0), (9,0), (7,0), (8,0), (7,0), (12,0), (8,0), (7,0)] (by decide)

private lemma h_24_5 : KRProp 24 5 :=
  checkKR_sound 24 5 [(7,1), (11,1), (19,1), (23,1)] [(13,0), (12,0), (7,0), (12,0), (8,0), (8,0), (9,0), (17,0), (15,0), (11,0), (13,0)] (by decide)

private lemma h_24_6 : KRProp 24 6 :=
  checkKR_sound 24 6 [(3,1), (7,1), (11,1), (19,1), (23,1)] [(0,7), (0,3), (8,0), (10,0), (0,13), (14,0), (8,0), (4,0), (13,0), (2,0), (9,0), (9,0), (8,0), (9,0), (15,0), (10,0), (9,0), (14,0), (10,0), (16,0), (14,0), (12,0), (0,5), (14,0), (13,0)] (by decide)

private lemma h_24_7 : KRProp 24 7 :=
  checkKR_sound 24 7 [(3,1), (11,1), (17,1), (19,1), (23,1)] [(17,0), (10,0), (10,0), (3,0), (3,0), (9,0), (10,0), (3,0), (10,0), (12,0), (17,0), (10,0), (3,0), (16,0), (5,0), (10,0), (11,0), (13,0), (0,5), (11,0), (13,0), (3,0), (4,0), (11,0), (3,0), (0,5)] (by decide)

private lemma h_24_8 : KRProp 24 8 :=
  checkKR_sound 24 8 [(2,1), (3,1), (11,1), (17,1), (19,1), (23,1)] [(18,0), (5,0), (12,0), (16,0), (5,0), (11,0), (14,0), (4,0), (0,7), (0,5), (4,0), (5,0), (9,0), (10,0), (11,0), (4,0), (4,0), (2,0), (10,0), (12,0), (19,0), (4,0), (14,0), (5,0), (10,0), (11,0), (14,0), (4,0), (11,0), (11,0), (12,0), (6,0), (1,5), (20,0), (4,0), (5,0), (12,0), (18,0), (20,0), (2,0), (12,0), (12,0), (5,0), (14,0), (14,0), (4,0), (10,0), (5,0), (2,0), (11,0), (14,0), (4,0), (0,5), (17,0), (12,0)] (by decide)

private lemma h_24_9 : KRProp 24 9 :=
  checkKR_sound 24 9 [(2,1), (5,1), (11,1), (17,1), (19,1), (23,1)] [(6,0), (3,0), (6,0), (3,0), (18,0), (3,0), (15,0), (1,0), (5,0), (1,0), (11,0), (4,0), (11,0), (3,0), (12,0), (6,0), (5,0), (3,0), (3,0), (4,0), (20,0), (5,0), (13,0), (3,0), (11,0), (4,0), (13,0), (5,0), (11,0), (3,0), (4,0), (6,0), (3,0), (3,0), (8,0), (6,0), (6,0), (5,0), (17,0), (3,0), (6,0), (5,0), (4,0), (3,0), (0,5), (0,7), (5,0), (6,0), (3,0), (4,0), (6,0), (5,0), (1,5), (3,0), (4,0)] (by decide)

private lemma h_24_10 : KRProp 24 10 :=
  checkKR_sound 24 10 [(2,1), (7,1), (11,1), (17,1), (19,1), (23,1)] [(12,0), (3,0), (0,7), (6,0), (2,0), (4,0), (16,0), (8,0), (6,0), (2,0), (1,11), (3,0), (12,0), (4,0), (1,0), (4,0), (6,0), (4,0), (4,0), (1,0), (21,0), (4,0), (4,0), (3,0), (4,0), (2,0), (5,0), (6,0), (4,0), (4,0), (12,0), (4,0), (4,0), (6,0), (2,0), (4,0), (0,7), (8,0), (6,0), (4,0), (8,0), (1,5), (3,0), (4,0), (0,113), (0,13), (0,31), (7,0), (4,0), (0,11), (4,0), (6,0), (0,127), (0,53), (4,0)] (by decide)

private lemma h_24_11 : KRProp 24 11 :=
  checkKR_sound 24 11 [(2,1), (7,1), (13,1), (17,1), (19,1), (23,1)] [(5,0), (10,0), (4,0), (2,0), (7,0), (3,0), (2,0), (4,0), (3,0), (15,0), (3,0), (2,0), (1,0), (3,0), (20,0), (4,0), (8,0), (8,0), (3,0), (18,0), (2,0), (1,0), (5,0), (2,0), (4,0), (13,0), (3,0), (4,0), (5,0), (8,0), (7,0), (0,5), (9,0), (2,0), (4,0), (3,0), (2,0), (3,0), (3,0), (4,0), (5,0), (9,0), (2,0), (4,0), (15,0), (9,0), (4,0), (8,0), (3,0), (5,0), (1,11), (2,0), (5,0), (1,41), (2,0), (4,0)] (by decide)

private lemma h_24_12 : KRProp 24 12 :=
  checkKR_sound 24 12 [(2,1), (7,1), (13,1), (17,1), (19,1), (23,1)] [(6,0), (11,0), (10,0), (3,0), (8,0), (4,0), (15,0), (16,0), (4,0), (16,0), (0,7), (3,0), (2,0), (4,0), (10,0), (5,0), (4,0), (4,0), (4,0), (19,0), (3,0), (2,0), (4,0), (3,0), (5,0), (11,0), (4,0), (7,0), (6,0), (4,0), (4,0), (0,3), (10,0), (3,0), (8,0), (4,0), (3,0), (4,0), (4,0), (9,0), (6,0), (10,0), (3,0), (4,0), (16,0), (21,0), (5,0), (9,0), (4,0), (4,0), (4,0), (3,0), (6,0), (0,7), (3,0), (4,0)] (by decide)

private lemma h_24_13 : KRProp 24 13 :=
  checkKR_sound 24 13 [(2,1), (7,1), (11,1), (17,1), (19,1), (23,1)] [(21,0), (6,0), (1,0), (9,0), (5,0), (16,0), (19,0), (11,0), (9,0), (5,0), (4,0), (3,0), (11,0), (15,0), (4,0), (10,0), (10,0), (5,0), (20,0), (4,0), (1,0), (1,61), (21,0), (6,0), (12,0), (5,0), (8,0), (5,0), (5,0), (0,17), (15,0), (3,0), (4,0), (9,0), (5,0), (10,0), (7,0), (11,0), (9,0), (7,0), (11,0), (4,0), (6,0), (0,7), (19,0), (19,0), (0,5), (5,0), (7,0), (0,5), (4,0), (11,0), (5,0), (0,5), (11,0)] (by decide)

private lemma h_24_14 : KRProp 24 14 :=
  checkKR_sound 24 14 [(2,1), (5,1), (11,1), (17,1), (19,1), (23,1)] [(4,0), (9,0), (2,0), (8,0), (2,0), (17,0), (20,0), (6,0), (3,0), (2,0), (6,0), (9,0), (12,0), (16,0), (6,0), (11,0), (10,0), (6,0), (10,0), (6,0), (2,0), (3,0), (4,0), (9,0), (16,0), (2,0), (4,0), (3,0), (6,0), (12,0), (10,0), (4,0), (5,0), (6,0), (2,0), (11,0), (8,0), (3,0), (6,0), (8,0), (2,0), (6,0), (6,0), (0,31), (0,5), (10,0), (3,0), (6,0), (8,0), (10,0), (4,0), (3,0), (6,0), (0,109), (0,89)] (by decide)

private lemma h_24_15 : KRProp 24 15 :=
  checkKR_sound 24 15 [(2,1), (3,1), (11,1), (17,1), (19,1), (23,1)] [(9,0), (3,0), (3,0), (7,0), (6,0), (18,0), (3,0), (1,0), (0,7), (7,0), (3,0), (14,0), (17,0), (11,0), (6,0), (4,0), (11,0), (9,0), (3,0), (19,0), (3,0), (4,0), (0,53), (3,0), (9,0), (18,0), (12,0), (4,0), (4,0), (3,0), (5,0), (5,0), (6,0), (6,0), (4,0), (3,0), (9,0), (6,0), (4,0), (3,0), (3,0), (9,0), (6,0), (1,31), (3,0), (4,0), (12,0), (0,7), (9,0), (6,0), (19,0), (4,0), (11,0), (3,0), (19,0)] (by decide)

private lemma h_24_16 : KRProp 24 16 :=
  checkKR_sound 24 16 [(3,1), (11,1), (17,1), (19,1), (23,1)] [(3,0), (8,0), (4,0), (2,0), (7,0), (18,0), (4,0), (12,0), (4,0), (4,0), (3,0), (20,0), (5,0), (4,0), (6,0), (8,0), (4,0), (7,0), (4,0), (13,0), (4,0), (5,0), (13,0), (4,0), (5,0), (4,0)] (by decide)

private lemma h_24_17 : KRProp 24 17 :=
  checkKR_sound 24 17 [(3,1), (7,1), (11,1), (19,1), (23,1)] [(9,0), (2,0), (13,0), (5,0), (8,0), (2,0), (19,0), (11,0), (7,0), (13,0), (7,0), (5,0), (4,0), (6,0), (5,0), (11,0), (9,0), (5,0), (14,0), (8,0), (13,0), (11,0), (6,0), (8,0), (7,0)] (by decide)

private lemma h_24_18 : KRProp 24 18 :=
  checkKR_sound 24 18 [(7,1), (11,1), (19,1), (23,1)] [(3,0), (6,0), (20,0), (8,0), (6,0), (6,0), (6,0), (6,0), (4,0), (6,0), (4,0)] (by decide)

private lemma h_24_19 : KRProp 24 19 :=
  checkKR_sound 24 19 [(5,1), (7,1), (11,1), (23,1)] [(9,0), (5,0), (4,0), (7,0), (5,0), (0,11), (7,0), (7,0), (11,0), (7,0), (5,0)] (by decide)

private lemma h_24_20 : KRProp 24 20 :=
  checkKR_sound 24 20 [(7,1), (11,1), (23,1)] [(5,0), (4,0), (8,0), (4,0)] (by decide)

private lemma h_24_21 : KRProp 24 21 :=
  checkKR_sound 24 21 [(11,1), (23,1)] [(3,0)] (by decide)

private lemma h_24_22 : KRProp 24 22 :=
  checkKR_sound 24 22 [(23,1)] [] (by decide)

private lemma h_24_23 : KRProp 24 23 :=
  checkKR_sound 24 23 [] [] (by decide)

private lemma h_25_0 : KRProp 25 0 :=
  checkKR_sound 25 0 [] [] (by decide)

private lemma h_25_1 : KRProp 25 1 :=
  checkKR_sound 25 1 [(2,3), (3,1)] [] (by decide)

private lemma h_25_2 : KRProp 25 2 :=
  checkKR_sound 25 2 [(2,2), (3,1), (23,1)] [(12,0), (6,0), (5,0), (20,0), (5,0)] (by decide)

private lemma h_25_3 : KRProp 25 3 :=
  checkKR_sound 25 3 [(2,3), (11,1), (23,1)] [(11,0), (7,0), (5,0), (8,0), (11,0), (0,2), (8,0), (13,0), (11,0)] (by decide)

private lemma h_25_4 : KRProp 25 4 :=
  checkKR_sound 25 4 [(2,1), (3,1), (7,1), (11,1), (23,1)] [(14,0), (19,0), (14,0), (9,0), (12,0), (11,0), (11,0), (6,0), (9,0), (14,0), (14,0), (14,0), (9,0), (9,0), (9,0), (14,0), (7,0), (10,0), (9,0), (14,0), (13,0), (12,0)] (by decide)

private lemma h_25_5 : KRProp 25 5 :=
  checkKR_sound 25 5 [(2,3), (3,1), (7,1), (11,1), (23,1)] [(15,0), (11,0), (15,0), (14,0), (14,0), (13,0), (20,0), (2,0), (15,0), (16,0), (4,0), (10,0), (13,0), (10,0), (15,0), (12,0), (9,0), (13,0), (16,0), (15,0), (6,0), (7,0), (10,0), (11,0), (8,0), (11,0), (4,0), (3,0), (12,0), (19,0), (10,0), (10,0), (7,0), (9,0), (10,0), (13,0), (9,0), (13,0), (8,0), (11,0), (11,0), (14,0), (10,0), (12,0), (16,0), (7,0), (20,0), (13,0), (8,0), (11,0)] (by decide)

private lemma h_25_6 : KRProp 25 6 :=
  checkKR_sound 25 6 [(2,2), (7,1), (11,1), (19,1), (23,1)] [(16,0), (2,0), (11,0), (14,0), (11,0), (11,0), (14,0), (1,0), (9,0), (7,0), (11,0), (12,0), (11,0), (11,0), (16,0), (17,0), (12,0), (7,0), (5,0), (4,0), (12,0), (1,0), (8,0), (10,0), (1,0), (16,0), (7,0), (8,0), (10,0), (14,0), (1,0), (0,2), (8,0), (1,0), (10,0), (14,0), (1,0), (17,0), (11,0)] (by decide)

private lemma h_25_7 : KRProp 25 7 :=
  checkKR_sound 25 7 [(2,3), (3,2), (11,1), (19,1), (23,1)] [(10,0), (3,0), (3,0), (14,0), (4,0), (5,0), (9,0), (6,0), (4,0), (10,0), (13,0), (4,0), (5,0), (15,0), (12,0), (4,0), (5,0), (3,0), (11,0), (4,0), (10,0), (12,0), (12,0), (0,2), (13,0), (12,0), (12,0), (18,0), (9,0), (9,0), (11,0), (10,0), (5,0), (13,0), (13,0), (0,13), (8,0), (9,0), (16,0), (12,0), (10,0), (13,0), (14,0), (17,0), (16,0), (3,0), (2,0), (9,0), (11,0), (11,0), (10,0), (13,0), (13,0), (12,0), (16,0), (9,0), (9,0), (11,0), (12,0), (12,0), (15,0), (5,0), (22,0), (19,0), (11,0), (16,0), (22,0), (10,0), (12,0), (19,0), (2,0), (5,0), (15,0), (0,3), (4,0), (12,0), (0,311), (11,0), (12,0), (9,0), (11,0), (12,0)] (by decide)

private lemma h_25_8 : KRProp 25 8 :=
  checkKR_sound 25 8 [(3,2), (11,1), (17,1), (19,1), (23,1)] [(5,0), (3,0), (3,0), (5,0), (3,0), (3,0), (3,0), (3,0), (3,0), (13,0), (3,0), (11,0), (3,0), (13,0), (3,0), (7,0), (3,0), (5,0), (11,0), (23,0), (5,0), (11,0), (9,0), (4,0), (13,0), (5,0), (13,0), (19,0), (11,0), (10,0), (3,0), (4,0), (19,0), (5,0), (9,0), (9,0), (11,0), (13,0), (13,0), (13,0), (19,0)] (by decide)

private lemma h_25_9 : KRProp 25 9 :=
  checkKR_sound 25 9 [(2,4), (11,1), (17,1), (19,1), (23,1)] [(5,0), (4,0), (13,0), (1,11), (4,0), (5,0), (5,0), (4,0), (11,0), (5,0), (11,0), (13,0), (0,7), (5,0), (0,13), (10,0), (14,0), (17,0), (2,0), (5,0), (4,0), (11,0), (13,0), (4,0), (6,0), (14,0), (4,0), (7,0), (5,0), (4,0), (13,0), (7,0), (10,0), (11,0), (4,0), (4,0), (11,0), (4,0), (13,0), (15,0), (4,0), (8,0), (4,0), (5,0), (19,0), (14,0), (17,0), (17,0), (19,0), (5,0), (14,0), (7,0), (17,0), (14,0), (5,0), (4,0), (13,0), (5,0), (8,0), (19,0), (4,0), (4,0), (13,0), (17,0), (4,0), (14,0), (19,0), (4,0), (13,0), (20,0)] (by decide)

private lemma h_25_10 : KRProp 25 10 :=
  checkKR_sound 25 10 [(2,3), (3,1), (11,1), (17,1), (19,1), (23,1)] [(6,0), (2,0), (2,7), (4,0), (6,0), (14,0), (20,0), (5,0), (6,0), (5,0), (5,0), (4,0), (4,0), (5,0), (12,0), (6,0), (12,0), (5,0), (4,0), (5,0), (15,0), (0,2), (6,0), (15,0), (5,0), (4,0), (5,0), (2,0), (20,0), (18,0), (0,2), (6,0), (5,0), (12,0), (4,0), (5,0), (5,0), (14,0), (5,0), (18,0), (7,0), (5,0), (0,2), (12,0), (5,0), (0,2), (6,0), (2,0), (5,0), (4,0), (6,0), (0,2), (12,0), (15,0), (12,0), (6,0), (0,2), (13,0), (5,0), (5,0), (6,0), (5,0), (0,2), (13,0), (16,0), (0,2), (0,2), (5,0), (0,2), (5,0), (6,0), (5,0), (7,0), (4,0), (5,0), (15,0), (18,0), (0,2), (20,0), (21,0), (5,0), (0,2), (4,0), (15,0), (14,0), (18,0), (15,0), (5,0), (5,0), (0,2), (4,0), (5,0), (14,0), (6,0), (0,2), (15,0), (4,0), (5,0), (0,2), (5,0), (5,0), (12,0), (18,0), (13,0), (5,0), (0,2), (6,0), (21,0), (20,0), (5,0), (20,0), (7,0), (20,0), (0,2), (12,0)] (by decide)

private lemma h_25_11 : KRProp 25 11 :=
  checkKR_sound 25 11 [(2,4), (3,1), (7,1), (17,1), (19,1), (23,1)] [(14,0), (7,0), (1,0), (5,0), (3,0), (18,0), (2,0), (7,0), (6,0), (1,0), (7,0), (1,0), (10,0), (1,0), (5,0), (3,0), (6,0), (4,0), (1,0), (1,0), (6,0), (1,0), (4,0), (8,0), (5,0), (9,0), (4,0), (1,0), (19,0), (1,0), (21,0), (6,0), (5,0), (6,0), (3,0), (5,0), (0,2), (1,0), (17,0), (1,0), (4,0), (4,0), (1,0), (3,0), (6,0), (14,0), (13,0), (1,0), (1,0), (19,0), (1,0), (14,0), (6,0), (1,11), (13,0), (15,0), (2,0), (16,0), (1,0), (0,3), (1,0), (10,0), (1,0), (7,0), (2,0), (6,0), (1,0), (1,0), (13,0), (1,0), (20,0), (21,0), (3,0), (6,0), (1,11), (4,0), (9,0), (1,0), (3,0), (1,0), (8,0), (1,0), (13,0), (15,0), (7,0), (18,0), (1,0), (6,0), (1,0), (0,3), (6,0), (8,0), (5,0), (3,0), (6,0), (16,0), (1,0), (16,0), (1,0), (3,0), (4,0), (1,0), (5,0), (21,0), (14,0), (0,2), (16,0), (1,0), (16,0), (1,0), (6,0), (1,0), (1,7), (5,0), (6,0), (4,0), (1,0), (1,0), (15,0), (1,0), (12,0), (14,0), (3,0), (6,0), (0,1249), (12,0), (1,0), (15,0), (1,0), (6,0), (14,0), (1,0), (1,11), (0,7), (15,0), (18,0), (1,0), (6,0), (1,0), (0,3), (21,0), (9,0), (7,0), (3,0), (6,0)] (by decide)

private lemma h_25_12 : KRProp 25 12 :=
  checkKR_sound 25 12 [(2,2), (7,1), (13,1), (17,1), (19,1), (23,1)] [(19,0), (2,0), (7,0), (9,0), (2,0), (4,0), (4,0), (2,0), (5,0), (5,0), (2,0), (8,0), (7,0), (2,0), (5,0), (7,0), (2,0), (2,0), (22,0), (2,0), (2,0), (18,0), (7,0), (2,0), (7,0), (5,0), (2,0), (22,0), (7,0), (6,0), (2,0), (3,0), (4,0), (2,0), (3,0), (4,0), (2,0), (5,0), (7,0), (2,0), (7,0), (2,0), (5,0), (6,0), (2,0), (7,0), (22,0), (2,0), (5,0), (10,0), (2,0), (7,0), (2,0), (7,0), (5,0), (2,0), (10,0), (4,0), (2,0), (22,0), (5,0), (2,0), (7,0), (14,0), (16,0), (2,0), (5,0), (7,0), (2,0), (5,0), (9,0), (2,0), (5,0), (22,0), (2,0), (7,0), (2,0), (7,0), (7,0), (2,0), (7,0), (7,0), (2,0), (22,0), (4,0), (2,0), (7,0)] (by decide)

private lemma h_25_13 : KRProp 25 13 :=
  checkKR_sound 25 13 [(2,4), (3,1), (7,1), (17,1), (19,1), (23,1)] [(3,0), (9,0), (5,0), (7,0), (5,0), (20,0), (4,0), (9,0), (5,0), (5,0), (3,0), (5,0), (0,2), (3,0), (7,0), (5,0), (7,0), (18,0), (3,0), (0,3), (6,0), (3,0), (6,0), (7,0), (7,0), (11,0), (6,0), (3,0), (9,0), (5,0), (8,0), (8,0), (3,0), (4,0), (5,0), (10,0), (3,0), (8,0), (3,0), (8,0), (6,0), (6,0), (3,0), (5,0), (3,0), (3,0), (3,0), (3,0), (17,0), (21,0), (18,0), (4,0), (7,0), (3,0), (4,0), (17,0), (4,0), (5,0), (8,0), (3,0), (7,0), (0,2), (3,0), (9,0), (4,0), (8,0), (3,0), (3,0), (15,0), (17,0), (0,2), (7,0), (5,0), (8,0), (3,0), (6,0), (7,0), (9,0), (5,0), (8,0), (10,0), (3,0), (15,0), (17,0), (8,0), (12,0), (3,0), (8,0), (3,0), (5,0), (0,2), (10,0), (7,0), (5,0), (8,0), (6,0), (6,0), (18,0), (9,0), (5,0), (6,0), (3,0), (7,0), (0,43), (16,0), (4,0), (17,0), (5,0), (11,0), (0,3), (8,0), (3,0), (4,0), (17,0), (10,0), (0,2), (3,0), (3,0), (23,0), (6,0), (6,0), (7,0), (5,0), (8,0), (3,0), (3,0), (15,0), (8,0), (21,0), (18,0), (16,0), (3,0), (3,0), (4,0), (5,0), (20,0), (3,0), (8,0), (3,0), (8,0), (6,0), (23,0), (9,0), (5,0), (8,0)] (by decide)

private lemma h_25_14 : KRProp 25 14 :=
  checkKR_sound 25 14 [(2,3), (3,1), (11,1), (17,1), (19,1), (23,1)] [(4,0), (6,0), (3,0), (8,0), (2,0), (6,0), (9,0), (4,0), (4,0), (9,0), (11,0), (4,0), (2,0), (9,0), (3,0), (18,0), (4,0), (3,0), (4,0), (17,0), (4,0), (4,0), (10,0), (4,0), (4,0), (4,0), (5,0), (4,0), (3,0), (9,0), (4,0), (0,2), (3,0), (4,0), (0,2), (18,0), (4,0), (18,0), (4,0), (4,0), (5,0), (9,0), (4,0), (5,0), (3,0), (4,0), (10,0), (4,0), (9,0), (8,0), (2,0), (6,0), (9,0), (15,0), (12,0), (11,0), (6,0), (6,0), (9,0), (3,0), (4,0), (6,0), (4,0), (5,0), (0,2), (6,0), (19,0), (21,0), (4,0), (9,0), (4,0), (11,0), (4,0), (8,0), (6,0), (3,0), (0,2), (4,0), (19,0), (7,0), (0,2), (4,0), (0,2), (5,0), (0,2), (4,0), (19,0), (9,0), (4,0), (4,0), (18,0), (13,0), (4,0), (0,2), (4,0), (3,0), (9,0), (0,2), (4,0), (4,0), (4,0), (4,0), (4,0), (17,0), (9,0), (4,0), (5,0), (4,0), (12,0), (4,0), (4,0), (3,0), (0,2), (6,0), (19,0)] (by decide)

private lemma h_25_15 : KRProp 25 15 :=
  checkKR_sound 25 15 [(2,4), (11,1), (17,1), (19,1), (23,1)] [(5,0), (4,0), (5,0), (7,0), (5,0), (5,0), (5,0), (4,0), (4,0), (4,0), (5,0), (4,0), (5,0), (7,0), (5,0), (3,0), (4,0), (4,0), (5,0), (4,0), (5,0), (5,0), (5,0), (5,0), (5,0), (5,0), (4,0), (5,0), (4,0), (5,0), (4,0), (5,0), (11,0), (7,0), (5,0), (4,0), (5,0), (4,0), (5,0), (4,0), (4,0), (5,0), (10,0), (5,0), (7,0), (20,0), (4,0), (5,0), (4,0), (4,0), (6,0), (19,0), (5,0), (7,0), (3,0), (4,0), (5,0), (4,0), (5,0), (4,0), (5,0), (5,0), (5,0), (5,0), (20,0), (5,0), (4,0), (5,0), (4,0), (5,0)] (by decide)

private lemma h_25_16 : KRProp 25 16 :=
  checkKR_sound 25 16 [(3,2), (11,1), (17,1), (19,1), (23,1)] [(1,0), (1,0), (1,0), (1,0), (5,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (6,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (1,0), (5,0), (1,0), (1,0), (5,0), (1,0), (1,0), (5,0), (1,0), (1,0), (21,0), (1,0), (1,0), (5,0), (1,0), (1,0), (6,0), (1,0), (1,0), (6,0), (1,0), (1,0)] (by decide)

private lemma h_25_17 : KRProp 25 17 :=
  checkKR_sound 25 17 [(2,3), (3,2), (11,1), (19,1), (23,1)] [(20,0), (11,0), (7,0), (5,0), (2,0), (11,0), (5,0), (0,13), (2,0), (7,0), (5,0), (12,0), (7,0), (0,3), (7,0), (2,0), (7,0), (5,0), (9,0), (2,0), (7,0), (5,0), (7,0), (6,0), (2,0), (7,0), (3,0), (2,0), (7,0), (11,0), (5,0), (2,0), (12,0), (6,0), (6,0), (7,0), (7,0), (0,3), (2,0), (9,0), (9,0), (13,0), (2,0), (5,0), (4,0), (5,0), (6,0), (7,0), (5,0), (7,0), (2,0), (6,0), (12,0), (7,0), (2,0), (5,0), (0,7), (6,0), (7,0), (0,3), (7,0), (0,3), (2,0), (5,0), (8,0), (9,0), (2,0), (11,0), (0,251), (7,0), (0,2), (7,0), (6,0), (7,0), (2,0), (11,0), (5,0), (14,0), (2,0), (6,0), (0,197), (8,0)] (by decide)

private lemma h_25_18 : KRProp 25 18 :=
  checkKR_sound 25 18 [(2,2), (7,1), (11,1), (19,1), (23,1)] [(3,0), (13,0), (7,0), (4,0), (13,0), (2,0), (4,0), (8,0), (8,0), (4,0), (3,0), (3,0), (8,0), (8,0), (4,0), (0,2), (12,0), (8,0), (3,0), (4,0), (3,0), (7,0), (12,0), (6,0), (7,0), (8,0), (4,0), (8,0), (0,2), (11,0), (10,0), (4,0), (8,0), (7,0), (0,2), (7,0), (3,0), (8,0), (4,0)] (by decide)

private lemma h_25_19 : KRProp 25 19 :=
  checkKR_sound 25 19 [(2,3), (3,1), (7,1), (11,1), (23,1)] [(4,0), (13,0), (5,0), (3,0), (7,0), (14,0), (8,0), (4,0), (13,0), (7,0), (4,0), (6,0), (8,0), (14,0), (5,0), (4,0), (5,0), (4,0), (11,0), (9,0), (9,0), (11,0), (4,0), (4,0), (7,0), (3,0), (12,0), (5,0), (4,0), (5,0), (4,0), (5,0), (7,0), (0,53), (8,0), (13,0), (8,0), (0,3), (4,0), (7,0), (4,0), (7,0), (8,0), (5,0), (5,0), (0,3), (4,0), (5,0), (0,41), (7,0)] (by decide)

private lemma h_25_20 : KRProp 25 20 :=
  checkKR_sound 25 20 [(2,1), (3,1), (7,1), (11,1), (23,1)] [(6,0), (12,0), (14,0), (7,0), (6,0), (5,0), (6,0), (10,0), (5,0), (5,0), (5,0), (6,0), (5,0), (6,0), (9,0), (10,0), (5,0), (8,0), (6,0), (6,0), (5,0), (6,0)] (by decide)

private lemma h_25_21 : KRProp 25 21 :=
  checkKR_sound 25 21 [(2,3), (11,1), (23,1)] [(1,0), (1,0), (1,0), (1,0), (1,0), (4,0), (11,0), (1,0), (11,0)] (by decide)

private lemma h_25_22 : KRProp 25 22 :=
  checkKR_sound 25 22 [(2,2), (3,1), (23,1)] [(2,0), (10,0), (7,0), (7,0), (6,0)] (by decide)

private lemma h_25_23 : KRProp 25 23 :=
  checkKR_sound 25 23 [(2,3), (3,1)] [] (by decide)

private lemma h_25_24 : KRProp 25 24 :=
  checkKR_sound 25 24 [] [] (by decide)

private lemma h_26_0 : KRProp 26 0 :=
  checkKR_sound 26 0 [] [] (by decide)

private lemma h_26_1 : KRProp 26 1 :=
  checkKR_sound 26 1 [(5,2)] [] (by decide)

private lemma h_26_2 : KRProp 26 2 :=
  checkKR_sound 26 2 [(2,2), (3,1), (5,2)] [(12,0), (12,0), (14,0), (6,0), (5,0), (7,0), (5,0)] (by decide)

private lemma h_26_3 : KRProp 26 3 :=
  checkKR_sound 26 3 [(2,2), (5,2), (23,1)] [(15,0), (7,0), (9,0), (15,0), (23,0), (16,0), (11,0), (0,19), (5,0), (7,0)] (by decide)

private lemma h_26_4 : KRProp 26 4 :=
  checkKR_sound 26 4 [(2,1), (5,2), (11,1), (23,1)] [(14,0), (6,0), (12,0), (10,0), (16,0), (10,0), (19,0), (14,0), (5,0), (17,0), (8,0), (12,0), (14,0), (12,0), (9,0), (14,0)] (by decide)

private lemma h_26_5 : KRProp 26 5 :=
  checkKR_sound 26 5 [(2,1), (3,1), (5,1), (7,1), (11,1), (23,1)] [(3,0), (8,0), (18,0), (10,0), (7,0), (12,0), (18,0), (6,0), (9,0), (9,0), (11,0), (16,0), (7,0), (7,0), (7,0), (9,0), (10,0), (15,0), (13,0), (12,0), (1,0), (13,0), (23,0), (20,0), (0,3), (7,0), (9,0), (9,0), (12,0), (3,0), (8,0), (15,0), (10,0), (7,0), (14,0), (9,0), (11,0), (11,0), (8,0), (15,0), (7,0), (8,0), (9,0), (1,0), (12,0), (13,0), (11,0), (12,0), (0,5), (7,0), (9,0)] (by decide)

private lemma h_26_6 : KRProp 26 6 :=
  checkKR_sound 26 6 [(2,2), (5,2), (7,1), (11,1), (23,1)] [(18,0), (10,0), (8,0), (16,0), (20,0), (12,0), (20,0), (11,0), (13,0), (10,0), (10,0), (10,0), (14,0), (12,0), (17,0), (11,0), (8,0), (8,0), (10,0), (11,0), (16,0), (11,0), (8,0), (10,0), (14,0), (2,0), (0,11), (4,0), (0,41), (14,0), (0,2), (8,0), (10,0), (10,0), (8,0), (19,0), (11,0), (12,0), (5,0), (20,0), (20,0), (0,311), (10,0), (2,0), (8,0), (0,2), (8,0), (10,0), (11,0), (16,0), (14,0), (2,0), (13,0), (12,0), (13,0), (16,0), (1,3), (17,0), (13,0), (13,0)] (by decide)

private lemma h_26_7 : KRProp 26 7 :=
  checkKR_sound 26 7 [(2,2), (5,2), (11,1), (19,1), (23,1)] [(5,0), (0,3), (1,0), (9,0), (11,0), (15,0), (13,0), (20,0), (5,0), (5,0), (5,0), (2,0), (12,0), (17,0), (15,0), (5,0), (3,0), (11,0), (19,0), (8,0), (11,0), (11,0), (12,0), (17,0), (13,0), (9,0), (3,0), (5,0), (5,0), (17,0), (16,0), (5,0), (20,0), (14,0), (5,0), (3,0), (19,0), (8,0), (9,0), (11,0), (12,0), (5,0), (9,0), (13,0), (11,0), (5,0), (5,0), (2,0), (20,0), (17,0), (0,3), (12,0), (0,3), (11,0), (15,0), (13,0), (12,0), (17,0), (0,3), (9,0), (11,0)] (by decide)

private lemma h_26_8 : KRProp 26 8 :=
  checkKR_sound 26 8 [(3,2), (5,2), (11,1), (19,1), (23,1)] [(5,0), (3,0), (6,0), (11,0), (2,0), (10,0), (14,0), (14,0), (14,0), (18,0), (4,0), (5,0), (4,0), (13,0), (12,0), (6,0), (16,0), (5,0), (12,0), (2,0), (20,0), (14,0), (12,0), (6,0), (10,0), (18,0), (21,0), (18,0), (2,0), (14,0), (6,0), (10,0), (14,0), (6,0), (12,0), (6,0), (6,0), (2,0), (10,0), (18,0), (6,0), (14,0), (13,0), (14,0), (6,0), (10,0), (5,0), (10,0), (6,0), (13,0), (18,0), (5,0), (6,0), (18,0), (5,0), (4,0), (6,0), (18,0), (12,0), (6,0), (1,3), (11,0), (14,0)] (by decide)

private lemma h_26_9 : KRProp 26 9 :=
  checkKR_sound 26 9 [(5,2), (11,1), (17,1), (19,1), (23,1)] [(11,0), (15,0), (8,0), (4,0), (6,0), (19,0), (4,0), (4,0), (8,0), (3,0), (5,0), (19,0), (7,0), (1,11), (15,0), (17,0), (13,0), (5,0), (7,0), (0,7), (11,0), (19,0), (11,0), (5,0), (14,0), (4,0), (20,0), (7,0), (19,0), (11,0), (4,0), (6,0), (6,0), (19,0), (20,0), (3,0), (19,0), (11,0), (3,0), (20,0), (0,1429)] (by decide)

private lemma h_26_10 : KRProp 26 10 :=
  checkKR_sound 26 10 [(2,3), (5,1), (11,1), (17,1), (19,1), (23,1)] [(5,0), (6,0), (18,0), (5,0), (14,0), (0,3), (5,0), (14,0), (7,0), (4,0), (12,0), (6,0), (6,0), (20,0), (8,0), (5,0), (8,0), (6,0), (20,0), (8,0), (6,0), (0,3), (12,0), (6,0), (2,0), (5,0), (5,0), (6,0), (16,0), (12,0), (22,0), (11,0), (2,0), (14,0), (14,0), (15,0), (6,0), (4,0), (6,0), (2,0), (6,0), (0,2), (5,0), (5,0), (15,0), (20,0), (6,0), (2,0), (14,0), (5,0), (18,0), (20,0), (5,0), (6,0), (2,0), (6,0), (0,2), (5,0), (0,3), (5,0), (14,0), (6,0), (2,0), (14,0), (11,0), (12,0), (5,0), (18,0), (11,0), (2,0), (14,0), (8,0), (15,0), (0,3), (6,0), (6,0), (11,0), (12,0), (14,0), (18,0), (8,0), (6,0), (0,3), (20,0), (2,0), (14,0), (6,0), (6,0), (5,0), (6,0), (0,3), (12,0), (0,2), (14,0), (18,0), (11,0), (20,0), (0,3), (6,0), (15,0), (4,0), (8,0), (0,3), (2,0), (20,0), (5,0), (20,0), (0,3), (4,0), (6,0), (11,0), (2,0), (0,2), (20,0), (5,0), (20,0)] (by decide)

private lemma h_26_11 : KRProp 26 11 :=
  checkKR_sound 26 11 [(2,3), (3,1), (5,2), (17,1), (19,1), (23,1)] [(1,0), (21,0), (7,0), (3,0), (0,3), (15,0), (9,0), (6,0), (5,0), (6,0), (17,0), (20,0), (8,0), (12,0), (3,0), (8,0), (5,0), (4,0), (13,0), (15,0), (1,0), (0,3), (5,0), (5,0), (7,0), (1,0), (6,0), (19,0), (5,0), (15,0), (18,0), (0,7), (6,0), (9,0), (9,0), (7,0), (3,0), (8,0), (5,0), (5,0), (17,0), (6,0), (1,0), (0,3), (15,0), (9,0), (5,0), (1,0), (20,0), (6,0), (9,0), (7,0), (3,0), (8,0), (5,0), (8,0), (5,0), (5,0), (7,0), (3,0), (7,0), (5,0), (6,0), (5,0), (3,0), (1,0), (6,0), (6,0), (16,0), (20,0), (1,0), (7,0), (3,0), (17,0), (19,0), (16,0), (13,0), (6,0), (5,0), (6,0), (8,0), (7,0), (3,0), (7,0), (5,0), (8,0), (5,0), (3,0), (1,0), (6,0), (21,0), (6,0), (5,0), (1,0), (20,0), (7,0), (0,3), (0,7), (15,0), (16,0), (5,0), (6,0), (13,0), (5,0), (12,0), (13,0), (5,0), (19,0), (9,0), (7,0), (3,0), (5,0), (16,0), (21,0), (7,0), (1,0), (1,0), (5,0), (5,0), (6,0), (5,0), (6,0), (16,0), (15,0), (0,7), (9,0), (6,0), (0,7), (5,0), (15,0), (7,0), (7,0), (8,0), (5,0), (5,0), (9,0), (6,0), (0,3), (1,0), (13,0), (5,0), (6,0), (6,0), (1,0), (0,3), (5,0), (6,0), (0,29), (0,83), (15,0), (8,0), (5,0), (5,0), (19,0), (0,479), (3,0), (8,0), (5,0), (5,0), (7,0), (5,0), (1,0), (0,3), (19,0), (20,0), (7,0), (1,0), (6,0), (0,317), (19,0), (16,0), (21,0), (5,0), (6,0), (15,0), (5,0)] (by decide)

private lemma h_26_12 : KRProp 26 12 :=
  checkKR_sound 26 12 [(2,2), (5,2), (7,1), (17,1), (19,1), (23,1)] [(0,2), (2,0), (4,0), (2,0), (2,0), (2,0), (2,0), (4,0), (2,0), (5,0), (9,0), (2,0), (16,0), (2,0), (7,0), (2,0), (6,0), (6,0), (5,0), (14,0), (2,0), (2,0), (2,0), (2,0), (2,0), (4,0), (10,0), (8,0), (2,0), (2,0), (0,2), (2,0), (10,0), (2,0), (5,0), (5,0), (14,0), (2,0), (2,0), (4,0), (2,0), (0,2), (2,0), (6,0), (8,0), (4,0), (2,0), (7,0), (2,0), (2,0), (2,0), (17,0), (10,0), (5,0), (4,0), (2,0), (22,0), (2,0), (7,0), (2,0), (19,0), (8,0), (4,0), (2,0), (7,0), (2,0), (2,0), (2,0), (0,2), (16,0), (14,0), (6,0), (2,0), (17,0), (2,0), (10,0), (2,0), (7,0), (8,0), (14,0), (6,0), (2,0), (2,0), (0,2), (2,0), (0,2), (2,0), (4,0), (7,0), (5,0), (5,0), (2,0), (2,0), (2,0), (19,0), (2,0), (6,0), (11,0), (0,2), (2,0), (0,2), (2,0), (9,0), (2,0), (0,2), (5,0), (5,0), (10,0), (2,0), (2,0), (2,0), (2,0), (2,0), (5,0), (6,0), (0,2), (8,0), (6,0), (2,0), (0,2), (2,0), (20,0), (2,0), (5,0), (5,0), (9,0), (2,0), (2,0), (19,0), (2,0), (0,2), (2,0)] (by decide)

private lemma h_26_13 : KRProp 26 13 :=
  checkKR_sound 26 13 [(2,2), (5,2), (7,1), (17,1), (19,1), (23,1)] [(8,0), (0,3), (5,0), (23,0), (9,0), (3,0), (3,0), (5,0), (8,0), (17,0), (10,0), (15,0), (8,0), (3,0), (8,0), (0,3), (7,0), (5,0), (1,0), (14,0), (3,0), (3,0), (18,0), (3,0), (15,0), (5,0), (1,0), (9,0), (3,0), (3,0), (3,0), (3,0), (8,0), (9,0), (6,0), (6,0), (20,0), (3,0), (15,0), (5,0), (6,0), (23,0), (6,0), (7,0), (9,0), (5,0), (3,0), (8,0), (23,0), (3,0), (21,0), (14,0), (4,0), (6,0), (5,0), (3,0), (23,0), (19,0), (8,0), (5,0), (20,0), (5,0), (5,0), (3,0), (8,0), (5,0), (3,0), (7,0), (5,0), (8,0), (20,0), (7,0), (23,0), (18,0), (0,3), (11,0), (5,0), (8,0), (4,0), (5,0), (17,0), (3,0), (5,0), (8,0), (3,0), (23,0), (18,0), (5,0), (8,0), (6,0), (6,0), (7,0), (3,0), (17,0), (8,0), (5,0), (5,0), (0,3), (11,0), (8,0), (8,0), (3,0), (10,0), (18,0), (8,0), (6,0), (6,0), (11,0), (3,0), (3,0), (5,0), (3,0), (0,3), (6,0), (7,0), (5,0), (0,3), (5,0), (3,0), (23,0), (23,0), (21,0), (5,0), (6,0), (6,0), (10,0), (3,0), (0,3), (20,0), (3,0), (8,0), (0,3)] (by decide)

private lemma h_26_14 : KRProp 26 14 :=
  checkKR_sound 26 14 [(2,3), (3,1), (5,2), (17,1), (19,1), (23,1)] [(4,0), (2,3), (6,0), (6,0), (5,0), (18,0), (6,0), (17,0), (4,0), (4,0), (5,0), (18,0), (22,0), (8,0), (6,0), (1,0), (8,0), (2,0), (12,0), (18,0), (4,0), (6,0), (20,0), (8,0), (10,0), (4,0), (9,0), (4,0), (8,0), (7,0), (9,0), (5,0), (6,0), (4,0), (2,0), (10,0), (1,0), (1,0), (8,0), (2,0), (5,0), (9,0), (4,0), (4,0), (6,0), (12,0), (6,0), (4,0), (4,0), (0,2), (12,0), (10,0), (6,0), (5,0), (8,0), (0,11), (6,0), (12,0), (10,0), (1,0), (10,0), (8,0), (2,0), (4,0), (1,0), (4,0), (9,0), (4,0), (19,0), (12,0), (4,0), (6,0), (6,0), (20,0), (19,0), (19,0), (6,0), (4,0), (4,0), (17,0), (20,0), (6,0), (1,0), (10,0), (4,0), (2,0), (8,0), (1,0), (4,0), (9,0), (6,0), (9,0), (8,0), (4,0), (19,0), (10,0), (4,0), (8,0), (6,0), (9,0), (17,0), (9,0), (4,0), (5,0), (5,0), (1,0), (18,0), (22,0), (2,0), (5,0), (1,0), (6,0), (0,2), (6,0), (10,0), (4,0), (4,0), (8,0), (17,0), (0,83), (9,0), (4,0), (0,19), (18,0), (0,2), (6,0), (9,0), (4,0), (1,0), (18,0), (10,0), (6,0), (15,0), (1,0), (8,0), (2,0), (9,0), (4,0), (4,0), (16,0), (0,2), (6,0), (9,0), (4,0), (0,2), (19,0), (0,3), (0,307), (5,0), (18,0), (6,0), (8,0), (8,0), (2,0), (5,0), (1,0), (1,0), (8,0), (2,0), (20,0), (0,2), (4,0), (4,0), (24,0), (24,0), (6,0), (4,0), (9,0), (12,0), (0,3), (6,0), (19,0), (4,0), (5,0), (18,0), (0,11)] (by decide)

private lemma h_26_15 : KRProp 26 15 :=
  checkKR_sound 26 15 [(2,3), (5,1), (11,1), (17,1), (19,1), (23,1)] [(2,0), (4,0), (2,0), (2,0), (5,0), (2,0), (17,0), (2,0), (12,0), (1,0), (2,0), (19,0), (2,0), (7,0), (2,0), (4,0), (2,0), (11,0), (0,5), (2,0), (11,0), (2,0), (3,0), (2,0), (2,0), (10,0), (2,0), (5,0), (2,0), (4,0), (2,0), (1,0), (2,0), (2,0), (0,5), (2,0), (13,0), (13,0), (2,0), (2,0), (2,0), (2,0), (10,0), (2,0), (5,0), (2,0), (6,0), (2,0), (3,0), (19,0), (2,0), (0,5), (2,0), (2,0), (2,0), (2,0), (2,0), (10,0), (2,0), (10,0), (2,0), (11,0), (2,0), (4,0), (5,0), (2,0), (0,5), (2,0), (2,0), (2,0), (2,0), (23,0), (0,5), (2,0), (20,0), (2,0), (7,0), (2,0), (4,0), (2,0), (2,0), (11,0), (2,0), (20,0), (2,0), (2,0), (13,0), (2,0), (2,0), (5,0), (2,0), (19,0), (2,0), (4,0), (2,0), (16,0), (0,5), (2,0), (9,0), (2,0), (2,0), (3,0), (2,0), (2,0), (0,5), (2,0), (5,0), (2,0), (4,0), (2,0), (0,7), (2,0), (2,0), (0,5), (2,0), (5,0)] (by decide)

private lemma h_26_16 : KRProp 26 16 :=
  checkKR_sound 26 16 [(5,2), (11,1), (17,1), (19,1), (23,1)] [(6,0), (5,0), (18,0), (3,0), (3,0), (5,0), (6,0), (6,0), (6,0), (5,0), (5,0), (5,0), (10,0), (6,0), (6,0), (3,0), (5,0), (5,0), (6,0), (6,0), (0,3), (5,0), (0,3), (7,0), (6,0), (6,0), (2,0), (14,0), (5,0), (3,0), (12,0), (6,0), (3,0), (5,0), (6,0), (5,0), (8,0), (0,3), (5,0), (6,0), (5,0)] (by decide)

private lemma h_26_17 : KRProp 26 17 :=
  checkKR_sound 26 17 [(3,2), (5,2), (11,1), (19,1), (23,1)] [(9,0), (7,0), (4,0), (5,0), (6,0), (7,0), (6,0), (7,0), (6,0), (5,0), (7,0), (11,0), (8,0), (3,0), (2,0), (5,0), (7,0), (8,0), (7,0), (1,0), (4,0), (3,0), (6,0), (2,0), (11,0), (6,0), (6,0), (5,0), (5,0), (4,0), (4,0), (11,0), (2,0), (7,0), (8,0), (4,0), (0,5), (1,0), (4,0), (7,0), (7,0), (2,0), (9,0), (7,0), (13,0), (4,0), (3,0), (5,0), (13,0), (7,0), (5,0), (0,3), (7,0), (1,11), (4,0), (3,0), (5,0), (7,0), (11,0), (7,0), (7,0), (1,41), (7,0)] (by decide)

private lemma h_26_18 : KRProp 26 18 :=
  checkKR_sound 26 18 [(2,2), (5,2), (11,1), (19,1), (23,1)] [(7,0), (5,0), (2,0), (5,0), (3,0), (5,0), (0,2), (5,0), (6,0), (6,0), (5,0), (4,0), (5,0), (8,0), (4,0), (16,0), (5,0), (2,0), (5,0), (4,0), (5,0), (8,0), (5,0), (5,0), (5,0), (13,0), (4,0), (5,0), (8,0), (6,0), (5,0), (8,0), (5,0), (12,0), (5,0), (7,0), (5,0), (8,0), (5,0), (6,0), (5,0), (0,29), (5,0), (5,0), (2,0), (16,0), (5,0), (8,0), (5,0), (4,0), (5,0), (6,0), (5,0), (5,0), (5,0), (0,2), (5,0), (8,0), (5,0), (0,137), (5,0)] (by decide)

private lemma h_26_19 : KRProp 26 19 :=
  checkKR_sound 26 19 [(2,2), (5,2), (7,1), (11,1), (23,1)] [(10,0), (0,3), (11,0), (9,0), (15,0), (5,0), (4,0), (5,0), (3,0), (3,0), (0,3), (4,0), (6,0), (8,0), (13,0), (7,0), (5,0), (8,0), (2,0), (5,0), (5,0), (7,0), (5,0), (8,0), (4,0), (5,0), (6,0), (6,0), (4,0), (9,0), (9,0), (13,0), (7,0), (5,0), (6,0), (3,0), (5,0), (5,0), (7,0), (4,0), (15,0), (5,0), (0,3), (5,0), (6,0), (8,0), (6,0), (8,0), (11,0), (8,0), (0,3), (5,0), (5,0), (3,0), (5,0), (14,0), (5,0), (5,0), (5,0), (7,0)] (by decide)

private lemma h_26_20 : KRProp 26 20 :=
  checkKR_sound 26 20 [(2,1), (3,1), (5,1), (7,1), (11,1), (23,1)] [(8,0), (2,0), (6,0), (16,0), (6,0), (6,0), (4,0), (7,0), (10,0), (5,0), (5,0), (12,0), (6,0), (9,0), (6,0), (2,0), (6,0), (7,0), (6,0), (4,0), (6,0), (9,0), (8,0), (7,0), (5,0), (14,0), (5,0), (6,0), (7,0), (5,0), (6,0), (6,0), (0,2), (6,0), (10,0), (1,3), (9,0), (4,0), (8,0), (15,0), (10,0), (10,0), (7,0), (6,0), (7,0), (6,0), (6,0), (6,0), (15,0), (6,0), (14,0)] (by decide)

private lemma h_26_21 : KRProp 26 21 :=
  checkKR_sound 26 21 [(2,1), (5,2), (11,1), (23,1)] [(5,0), (1,0), (6,0), (8,0), (6,0), (7,0), (8,0), (1,0), (11,0), (8,0), (5,0), (10,0), (11,0), (1,0), (6,0), (5,0)] (by decide)

private lemma h_26_22 : KRProp 26 22 :=
  checkKR_sound 26 22 [(2,2), (5,2), (23,1)] [(2,0), (0,3), (8,0), (5,0), (9,0), (2,0), (12,0), (2,0), (2,0), (2,0)] (by decide)

private lemma h_26_23 : KRProp 26 23 :=
  checkKR_sound 26 23 [(2,2), (3,1), (5,2)] [(3,0), (8,0), (3,0), (5,0), (13,0), (3,0), (3,0)] (by decide)

private lemma h_26_24 : KRProp 26 24 :=
  checkKR_sound 26 24 [(5,2)] [] (by decide)

private lemma h_26_25 : KRProp 26 25 :=
  checkKR_sound 26 25 [] [] (by decide)

private lemma h_27_0 : KRProp 27 0 :=
  checkKR_sound 27 0 [] [] (by decide)

private lemma h_27_1 : KRProp 27 1 :=
  checkKR_sound 27 1 [(2,1), (13,1)] [] (by decide)

private lemma h_27_2 : KRProp 27 2 :=
  checkKR_sound 27 2 [(5,2), (13,1)] [(7,0), (13,0)] (by decide)

private lemma h_27_3 : KRProp 27 3 :=
  checkKR_sound 27 3 [(2,3), (5,2), (13,1)] [(12,0), (19,0), (8,0), (8,0), (7,0), (5,0), (9,0), (11,0), (8,0), (7,0), (15,0), (8,0), (5,0), (7,0)] (by decide)

private lemma h_27_4 : KRProp 27 4 :=
  checkKR_sound 27 4 [(2,1), (5,2), (13,1), (23,1)] [(20,0), (9,0), (12,0), (16,0), (9,0), (0,2), (7,0), (10,0), (7,0), (10,0), (7,0), (0,2), (10,0), (16,0), (11,0), (9,0)] (by decide)

private lemma h_27_5 : KRProp 27 5 :=
  checkKR_sound 27 5 [(2,2), (5,1), (11,1), (13,1), (23,1)] [(15,0), (8,0), (8,0), (11,0), (9,0), (20,0), (11,0), (10,0), (14,0), (2,0), (13,0), (14,0), (15,0), (9,0), (7,0), (14,0), (8,0), (10,0), (10,0), (11,0), (16,0), (14,0), (17,0), (10,0), (8,0), (14,0), (11,0), (13,0), (12,0), (15,0), (18,0), (8,0), (11,0), (12,0), (14,0), (13,0), (0,5)] (by decide)

private lemma h_27_6 : KRProp 27 6 :=
  checkKR_sound 27 6 [(2,1), (5,1), (7,1), (11,1), (13,1), (23,1)] [(21,0), (11,0), (11,0), (9,0), (5,0), (4,0), (5,0), (4,0), (21,0), (14,0), (3,0), (15,0), (9,0), (9,0), (15,0), (3,0), (15,0), (22,0), (3,0), (10,0), (13,0), (0,2), (13,0), (9,0), (11,0), (3,0), (3,0), (5,0), (0,2), (12,0), (18,0), (18,0), (11,0), (3,0), (12,0), (11,0), (0,2), (9,0), (12,0), (11,0), (18,0), (11,0), (3,0), (12,0), (18,0), (9,0), (12,0), (15,0), (14,0), (15,0), (13,0), (15,0), (13,0)] (by decide)

private lemma h_27_7 : KRProp 27 7 :=
  checkKR_sound 27 7 [(2,3), (5,2), (11,1), (13,1), (23,1)] [(16,0), (5,0), (3,0), (11,0), (17,0), (4,0), (10,0), (10,0), (13,0), (12,0), (22,0), (16,0), (2,0), (10,0), (11,0), (9,0), (12,0), (15,0), (12,0), (17,0), (10,0), (13,0), (9,0), (11,0), (4,0), (4,0), (11,0), (15,0), (12,0), (9,0), (11,0), (13,0), (12,0), (17,0), (0,151), (5,0), (1,0), (6,0), (11,0), (10,0), (12,0), (12,0), (4,0), (10,0), (11,0), (15,0), (6,0), (13,0), (19,0), (9,0), (3,0), (12,0), (2,0), (10,0), (22,0), (1,0), (10,0), (13,0), (11,0), (20,0), (3,0), (16,0), (10,0), (14,0), (13,0), (17,0), (12,0), (14,0), (0,103), (11,0), (15,0), (20,0), (13,0), (14,0), (16,0), (16,0), (15,0), (13,0), (11,0), (22,0), (9,0), (11,0), (10,0)] (by decide)

private lemma h_27_8 : KRProp 27 8 :=
  checkKR_sound 27 8 [(5,2), (11,1), (13,1), (19,1), (23,1)] [(13,0), (13,0), (3,0), (5,0), (5,0), (9,0), (13,0), (13,0), (2,0), (11,0), (13,0), (3,0), (2,0), (3,0), (6,0), (7,0), (3,0), (9,0), (13,0), (11,0), (14,0), (3,0), (2,0), (11,0), (13,0), (5,0), (11,0), (13,0), (3,0), (3,0), (3,0), (7,0), (5,0), (3,0), (11,0), (5,0), (23,0), (3,0), (5,0), (13,0), (13,0)] (by decide)

private lemma h_27_9 : KRProp 27 9 :=
  checkKR_sound 27 9 [(2,1), (5,2), (11,1), (13,1), (19,1), (23,1)] [(6,0), (15,0), (12,0), (24,0), (19,0), (14,0), (15,0), (6,0), (15,0), (6,0), (11,0), (14,0), (11,0), (14,0), (19,0), (20,0), (21,0), (4,0), (3,0), (7,0), (12,0), (11,0), (14,0), (6,0), (6,0), (7,0), (3,0), (7,0), (4,0), (6,0), (7,0), (5,0), (13,0), (7,0), (4,0), (14,0), (0,2), (11,0), (3,0), (6,0), (14,0), (12,0), (6,0), (15,0), (21,0), (14,0), (4,0), (3,0), (12,0), (12,0), (7,0), (18,0), (19,0), (6,0), (11,0), (12,0), (15,0), (24,0), (17,0), (6,0), (11,0), (6,0), (7,0), (4,0), (11,0), (14,0), (6,0), (6,0), (3,0), (4,0), (18,0), (12,0), (15,0), (6,0), (3,0), (0,2), (6,0), (18,0), (13,0), (6,0), (3,0), (6,0), (11,0), (14,0), (19,0)] (by decide)

private lemma h_27_10 : KRProp 27 10 :=
  checkKR_sound 27 10 [(5,1), (11,1), (13,1), (17,1), (19,1), (23,1)] [(13,0), (5,0), (7,0), (11,0), (4,0), (9,0), (13,0), (7,0), (15,0), (5,0), (8,0), (1,0), (3,0), (4,0), (4,0), (5,0), (14,0), (13,0), (8,0), (7,0), (1,0), (4,0), (13,0), (17,0), (7,0), (21,0), (19,0), (16,0), (1,0), (3,0), (5,0), (13,0), (21,0), (7,0), (13,0), (7,0), (21,0), (11,0), (11,0), (6,0), (21,0), (5,0), (15,0), (7,0), (13,0), (7,0), (0,5), (7,0), (11,0), (3,0), (1,0), (11,0), (15,0), (19,0), (13,0), (4,0), (15,0)] (by decide)

private lemma h_27_11 : KRProp 27 11 :=
  checkKR_sound 27 11 [(2,4), (5,1), (13,1), (17,1), (19,1), (23,1)] [(6,0), (9,0), (5,0), (13,0), (2,0), (6,0), (0,7), (16,0), (21,0), (8,0), (5,0), (2,0), (3,0), (5,0), (5,0), (0,43), (6,0), (2,0), (6,0), (5,0), (5,0), (5,0), (2,0), (3,0), (16,0), (6,0), (0,41), (13,0), (6,0), (2,0), (13,0), (5,0), (3,0), (2,0), (6,0), (8,0), (5,0), (10,0), (10,0), (9,0), (2,0), (3,0), (5,0), (6,0), (8,0), (5,0), (17,0), (20,0), (2,0), (3,0), (3,0), (8,0), (2,0), (6,0), (5,0), (23,0), (6,0), (5,0), (14,0), (2,0), (3,0), (5,0), (15,0), (0,2), (0,7), (8,0), (5,0), (8,0), (3,0), (5,0), (7,0), (2,0), (0,2), (6,0), (3,0), (8,0), (5,0), (9,0), (2,0), (3,0), (5,0), (13,0), (6,0), (0,263), (9,0), (16,0), (8,0), (8,0), (5,0), (2,0), (2,0), (3,0), (14,0), (8,0), (5,0), (16,0), (0,7), (2,0), (13,0), (5,0), (7,0), (2,0), (6,0), (6,0), (15,0), (6,0), (8,0), (12,0), (9,0), (2,0), (3,0), (5,0), (16,0), (0,13), (2,0), (5,0), (14,0), (23,0), (5,0), (9,0), (2,0), (3,0), (0,2), (6,0), (5,0), (21,0), (6,0), (4,0), (2,0), (23,0), (5,0), (3,0), (2,0), (6,0), (6,0), (8,0), (5,0), (20,0), (19,0), (2,0), (3,0), (5,0), (0,2), (1,2), (8,0), (5,0), (21,0)] (by decide)

private lemma h_27_12 : KRProp 27 12 :=
  checkKR_sound 27 12 [(2,2), (5,2), (13,1), (17,1), (19,1), (23,1)] [(9,0), (6,0), (6,0), (3,0), (22,0), (17,0), (3,0), (6,0), (14,0), (6,0), (3,0), (3,0), (0,2), (7,0), (3,0), (17,0), (4,0), (3,0), (6,0), (6,0), (3,0), (7,0), (0,2), (3,0), (6,0), (6,0), (3,0), (6,0), (3,0), (7,0), (2,0), (6,0), (17,0), (22,0), (11,0), (10,0), (3,0), (5,0), (6,0), (6,0), (10,0), (8,0), (4,0), (3,0), (4,0), (6,0), (2,0), (6,0), (6,0), (6,0), (3,0), (7,0), (13,0), (3,0), (4,0), (19,0), (0,2), (9,0), (21,0), (6,0), (14,0), (4,0), (6,0), (17,0), (6,0), (17,0), (2,0), (9,0), (6,0), (10,0), (3,0), (4,0), (7,0), (0,2), (22,0), (9,0), (6,0), (0,2), (9,0), (6,0), (3,0), (15,0), (9,0), (6,0), (21,0), (6,0), (9,0), (3,0), (0,2), (6,0), (13,0), (7,0), (6,0), (5,0), (9,0), (6,0), (3,0), (6,0), (3,0), (3,0), (14,0), (3,0), (3,0), (9,0), (6,0), (3,0), (6,0), (0,2), (3,0), (9,0), (6,0), (3,0), (0,2), (0,2), (3,0), (3,0), (0,2), (3,0), (6,0), (2,0), (3,0), (0,2), (21,0), (3,0), (0,2), (3,0), (3,0), (0,2), (9,0), (3,0), (21,0), (0,2)] (by decide)

private lemma h_27_13 : KRProp 27 13 :=
  checkKR_sound 27 13 [(2,3), (5,2), (7,1), (17,1), (19,1), (23,1)] [(1,0), (3,0), (7,0), (5,0), (4,0), (4,0), (8,0), (3,0), (10,0), (5,0), (6,0), (10,0), (7,0), (6,0), (7,0), (4,0), (5,0), (7,0), (1,0), (8,0), (4,0), (12,0), (3,0), (5,0), (7,0), (6,0), (4,0), (6,0), (7,0), (7,0), (7,0), (1,0), (9,0), (16,0), (8,0), (5,0), (10,0), (16,0), (19,0), (7,0), (4,0), (8,0), (3,0), (7,0), (4,0), (1,0), (0,23), (4,0), (4,0), (6,0), (7,0), (6,0), (5,0), (3,0), (4,0), (3,0), (6,0), (3,0), (1,0), (15,0), (4,0), (9,0), (5,0), (10,0), (3,0), (7,0), (25,0), (3,0), (7,0), (4,0), (8,0), (3,0), (10,0), (7,0), (6,0), (4,0), (8,0), (3,0), (3,0), (6,0), (1,0), (3,0), (4,0), (7,0), (7,0), (1,0), (0,17), (16,0), (8,0), (5,0), (3,0), (3,0), (10,0), (7,0), (10,0), (5,0), (6,0), (6,0), (1,0), (12,0), (3,0), (3,0), (5,0), (8,0), (3,0), (6,0), (6,0), (1,0), (2,0), (4,0), (4,0), (16,0), (10,0), (3,0), (1,0), (25,0), (11,0), (10,0), (5,0), (7,0), (1,0), (4,0), (4,0), (7,0), (3,0), (10,0), (7,0), (6,0), (3,0), (15,0), (17,0), (12,0), (3,0), (4,0), (25,0), (1,0), (3,0), (4,0), (7,0), (18,0), (3,0), (7,0), (1,0), (4,0), (4,0), (16,0), (6,0), (7,0), (1,0), (23,0), (4,0), (6,0), (10,0), (7,0), (7,0), (6,0), (4,0), (5,0), (7,0), (4,0), (3,0), (3,0), (10,0), (7,0), (1,0), (0,11), (4,0), (4,0), (6,0), (7,0), (6,0), (20,0), (4,0), (8,0), (3,0), (10,0), (6,0), (1,0), (7,0)] (by decide)

private lemma h_27_14 : KRProp 27 14 :=
  checkKR_sound 27 14 [(2,2), (5,2), (13,1), (17,1), (19,1), (23,1)] [(12,0), (8,0), (12,0), (5,0), (5,0), (5,0), (5,0), (8,0), (0,2), (8,0), (5,0), (5,0), (2,0), (9,0), (5,0), (12,0), (6,0), (5,0), (11,0), (8,0), (5,0), (9,0), (4,0), (5,0), (8,0), (8,0), (17,0), (20,0), (19,0), (9,0), (4,0), (5,0), (2,0), (0,2), (3,0), (2,0), (5,0), (7,0), (4,0), (8,0), (19,0), (10,0), (6,0), (5,0), (10,0), (6,0), (4,0), (5,0), (0,2), (3,0), (5,0), (9,0), (11,0), (5,0), (20,0), (5,0), (5,0), (19,0), (19,0), (0,2), (0,2), (8,0), (2,0), (17,0), (9,0), (8,0), (4,0), (20,0), (8,0), (7,0), (5,0), (21,0), (9,0), (11,0), (5,0), (15,0), (8,0), (0,2), (2,0), (3,0), (5,0), (17,0), (11,0), (4,0), (5,0), (12,0), (17,0), (5,0), (0,2), (11,0), (11,0), (9,0), (0,2), (7,0), (20,0), (8,0), (5,0), (12,0), (5,0), (2,0), (4,0), (5,0), (5,0), (11,0), (8,0), (5,0), (13,0), (12,0), (5,0), (0,2), (4,0), (5,0), (0,2), (6,0), (5,0), (5,0), (6,0), (5,0), (5,0), (4,0), (5,0), (2,0), (0,2), (5,0), (17,0), (5,0), (5,0), (4,0), (0,2), (5,0), (0,2), (0,2)] (by decide)

private lemma h_27_15 : KRProp 27 15 :=
  checkKR_sound 27 15 [(2,4), (5,1), (13,1), (17,1), (19,1), (23,1)] [(3,0), (9,0), (9,0), (3,0), (6,0), (6,0), (5,0), (6,0), (6,0), (11,0), (3,0), (6,0), (7,0), (9,0), (9,0), (3,0), (10,0), (5,0), (6,0), (2,0), (9,0), (3,0), (6,0), (2,0), (18,0), (10,0), (5,0), (6,0), (10,0), (18,0), (10,0), (9,0), (3,0), (4,0), (10,0), (5,0), (9,0), (0,5), (6,0), (3,0), (6,0), (2,0), (9,0), (10,0), (5,0), (9,0), (11,0), (0,5), (6,0), (6,0), (7,0), (3,0), (6,0), (5,0), (6,0), (19,0), (0,5), (9,0), (21,0), (6,0), (2,0), (9,0), (3,0), (6,0), (6,0), (20,0), (6,0), (12,0), (7,0), (3,0), (3,0), (6,0), (18,0), (10,0), (5,0), (6,0), (9,0), (0,2), (6,0), (2,0), (7,0), (3,0), (10,0), (5,0), (6,0), (11,0), (0,5), (3,0), (4,0), (3,0), (6,0), (7,0), (6,0), (12,0), (9,0), (3,0), (6,0), (6,0), (2,0), (9,0), (3,0), (6,0), (18,0), (10,0), (5,0), (6,0), (12,0), (14,0), (3,0), (6,0), (7,0), (6,0), (3,0), (6,0), (6,0), (9,0), (5,0), (2,0), (9,0), (3,0), (6,0), (2,0), (12,0), (0,5), (9,0), (0,5), (0,5), (6,0), (6,0), (7,0), (6,0), (3,0), (5,0), (6,0), (5,0), (21,0), (9,0), (24,0), (3,0), (6,0), (2,0), (6,0), (6,0), (0,5), (6,0), (9,0), (0,5)] (by decide)

private lemma h_27_16 : KRProp 27 16 :=
  checkKR_sound 27 16 [(5,1), (11,1), (13,1), (17,1), (19,1), (23,1)] [(5,0), (3,0), (5,0), (5,0), (7,0), (11,0), (5,0), (3,0), (3,0), (3,0), (5,0), (5,0), (4,0), (7,0), (15,0), (6,0), (3,0), (3,0), (1,0), (6,0), (7,0), (6,0), (19,0), (7,0), (3,0), (3,0), (1,0), (7,0), (7,0), (19,0), (0,11), (3,0), (3,0), (4,0), (21,0), (1,0), (6,0), (7,0), (17,0), (3,0), (3,0), (7,0), (4,0), (5,0), (1,0), (3,0), (3,0), (3,0), (5,0), (7,0), (6,0), (4,0), (5,0), (3,0), (3,0), (5,0), (5,0)] (by decide)

private lemma h_27_17 : KRProp 27 17 :=
  checkKR_sound 27 17 [(2,1), (5,2), (11,1), (13,1), (19,1), (23,1)] [(2,0), (2,0), (11,0), (6,0), (6,0), (22,0), (2,0), (6,0), (7,0), (8,0), (4,0), (22,0), (2,0), (11,0), (5,0), (3,0), (6,0), (11,0), (5,0), (5,0), (5,0), (3,0), (11,0), (5,0), (0,2), (2,0), (16,0), (5,0), (12,0), (7,0), (0,2), (11,0), (6,0), (5,0), (8,0), (7,0), (6,0), (7,0), (5,0), (2,0), (2,0), (7,0), (11,0), (8,0), (3,0), (8,0), (2,0), (6,0), (5,0), (5,0), (3,0), (20,0), (7,0), (0,2), (12,0), (12,0), (8,0), (0,2), (6,0), (11,0), (7,0), (12,0), (5,0), (5,0), (7,0), (5,0), (7,0), (6,0), (5,0), (2,0), (7,0), (7,0), (11,0), (4,0), (11,0), (2,0), (7,0), (0,2), (7,0), (4,0), (6,0), (2,0), (11,0), (0,2), (1,7)] (by decide)

private lemma h_27_18 : KRProp 27 18 :=
  checkKR_sound 27 18 [(5,2), (11,1), (13,1), (19,1), (23,1)] [(3,0), (3,0), (3,0), (3,0), (7,0), (3,0), (3,0), (3,0), (3,0), (6,0), (3,0), (3,0), (7,0), (3,0), (3,0), (5,0), (3,0), (3,0), (3,0), (3,0), (9,0), (3,0), (3,0), (6,0), (3,0), (3,0), (5,0), (3,0), (3,0), (17,0), (3,0), (3,0), (2,0), (3,0), (3,0), (5,0), (3,0), (3,0), (5,0), (3,0), (3,0)] (by decide)

private lemma h_27_19 : KRProp 27 19 :=
  checkKR_sound 27 19 [(2,3), (5,2), (11,1), (13,1), (23,1)] [(7,0), (4,0), (5,0), (7,0), (7,0), (3,0), (4,0), (14,0), (9,0), (4,0), (4,0), (10,0), (1,0), (9,0), (13,0), (6,0), (4,0), (4,0), (9,0), (6,0), (4,0), (6,0), (7,0), (6,0), (10,0), (6,0), (7,0), (7,0), (4,0), (4,0), (5,0), (8,0), (4,0), (7,0), (6,0), (11,0), (7,0), (3,0), (7,0), (4,0), (4,0), (9,0), (3,0), (4,0), (5,0), (1,7), (4,0), (10,0), (5,0), (4,0), (2,0), (4,0), (1,0), (9,0), (9,0), (4,0), (7,0), (8,0), (10,0), (7,0), (6,0), (6,0), (3,0), (4,0), (9,0), (4,0), (15,0), (4,0), (14,0), (7,0), (6,0), (6,0), (10,0), (6,0), (3,0), (4,0), (8,0), (4,0), (13,0), (4,0), (6,0), (0,7), (8,0)] (by decide)

private lemma h_27_20 : KRProp 27 20 :=
  checkKR_sound 27 20 [(2,1), (5,1), (7,1), (11,1), (13,1), (23,1)] [(5,0), (10,0), (5,0), (15,0), (11,0), (5,0), (2,0), (10,0), (5,0), (10,0), (2,0), (6,0), (5,0), (5,0), (11,0), (2,0), (5,0), (0,2), (2,0), (9,0), (5,0), (15,0), (2,0), (5,0), (17,0), (2,0), (4,0), (5,0), (5,0), (0,13), (2,0), (5,0), (2,0), (2,0), (4,0), (5,0), (11,0), (8,0), (7,0), (5,0), (10,0), (6,0), (2,0), (5,0), (5,0), (7,0), (11,0), (5,0), (9,0), (6,0), (2,0), (5,0), (10,0)] (by decide)

private lemma h_27_21 : KRProp 27 21 :=
  checkKR_sound 27 21 [(2,2), (5,1), (11,1), (13,1), (23,1)] [(9,0), (6,0), (3,0), (11,0), (6,0), (5,0), (3,0), (6,0), (12,0), (3,0), (9,0), (6,0), (3,0), (7,0), (3,0), (9,0), (6,0), (3,0), (15,0), (6,0), (3,0), (6,0), (6,0), (3,0), (11,0), (9,0), (3,0), (3,0), (6,0), (3,0), (15,0), (12,0), (3,0), (3,0), (6,0), (3,0), (6,0)] (by decide)

private lemma h_27_22 : KRProp 27 22 :=
  checkKR_sound 27 22 [(2,1), (5,2), (13,1), (23,1)] [(7,0), (7,0), (7,0), (7,0), (16,0), (4,0), (7,0), (7,0), (7,0), (2,0), (10,0), (9,0), (7,0), (0,2), (7,0), (16,0)] (by decide)

private lemma h_27_23 : KRProp 27 23 :=
  checkKR_sound 27 23 [(2,3), (5,2), (13,1)] [(3,0), (5,0), (3,0), (2,0), (2,0), (11,0), (7,0), (5,0), (3,0), (5,0), (12,0), (5,0), (3,0), (10,0)] (by decide)

private lemma h_27_24 : KRProp 27 24 :=
  checkKR_sound 27 24 [(5,2), (13,1)] [(8,0), (9,0)] (by decide)

private lemma h_27_25 : KRProp 27 25 :=
  checkKR_sound 27 25 [(2,1), (13,1)] [] (by decide)

private lemma h_27_26 : KRProp 27 26 :=
  checkKR_sound 27 26 [] [] (by decide)

private lemma h_28_0 : KRProp 28 0 :=
  checkKR_sound 28 0 [] [] (by decide)

private lemma h_28_1 : KRProp 28 1 :=
  checkKR_sound 28 1 [(3,3)] [] (by decide)

private lemma h_28_2 : KRProp 28 2 :=
  checkKR_sound 28 2 [(3,3), (13,1)] [(9,0), (8,0), (9,0)] (by decide)

private lemma h_28_3 : KRProp 28 3 :=
  checkKR_sound 28 3 [(3,2), (5,2), (13,1)] [(13,0), (12,0), (11,0), (6,0), (9,0), (8,0), (7,0), (7,0), (13,0), (15,0), (8,0)] (by decide)

private lemma h_28_4 : KRProp 28 4 :=
  checkKR_sound 28 4 [(2,1), (3,3), (5,2), (13,1)] [(8,0), (8,0), (14,0), (16,0), (12,0), (7,0), (12,0), (13,0), (19,0), (12,0), (7,0), (18,0), (8,0), (7,0), (10,0), (10,0), (11,0), (9,0), (10,0), (9,0), (8,0), (8,0), (16,0), (8,0), (12,0), (7,0), (10,0), (14,0), (11,0), (16,0), (10,0), (9,0), (22,0), (8,0), (9,0)] (by decide)

private lemma h_28_5 : KRProp 28 5 :=
  checkKR_sound 28 5 [(2,1), (3,3), (5,1), (13,1), (23,1)] [(9,0), (12,0), (11,0), (0,5), (2,0), (8,0), (8,0), (13,0), (11,0), (12,0), (8,0), (11,0), (10,0), (11,0), (9,0), (11,0), (9,0), (9,0), (8,0), (17,0), (3,0), (12,0), (12,0), (11,0), (12,0), (12,0), (6,0), (12,0), (1,0), (13,0), (9,0), (8,0), (11,0), (0,5), (8,0), (7,0), (9,0), (8,0), (12,0), (3,0), (11,0), (14,0), (12,0), (10,0), (11,0), (9,0), (11,0), (13,0), (11,0), (8,0), (15,0)] (by decide)

private lemma h_28_6 : KRProp 28 6 :=
  checkKR_sound 28 6 [(2,1), (3,2), (5,1), (11,1), (13,1), (23,1)] [(13,0), (12,0), (0,3), (10,0), (4,0), (3,0), (12,0), (25,0), (5,0), (9,0), (3,0), (11,0), (10,0), (9,0), (5,0), (12,0), (8,0), (20,0), (10,0), (10,0), (12,0), (10,0), (10,0), (5,0), (4,0), (3,0), (14,0), (12,0), (3,0), (10,0), (11,0), (13,0), (20,0), (9,0), (12,0), (4,0), (3,0), (9,0), (12,0), (2,0), (2,0), (2,0), (14,0), (10,0), (9,0), (12,0), (5,0), (4,0), (3,0), (20,0), (10,0), (9,0), (2,0), (14,0), (16,0), (2,0), (0,3), (15,0), (8,0), (10,0), (9,0), (13,0), (4,0), (12,0), (12,0), (12,0), (10,0), (21,0), (14,0), (12,0), (10,0), (5,0), (12,0), (3,0), (9,0), (12,0), (8,0), (10,0), (10,0), (11,0), (18,0), (11,0)] (by decide)

private lemma h_28_7 : KRProp 28 7 :=
  checkKR_sound 28 7 [(2,1), (3,3), (5,1), (11,1), (13,1), (23,1)] [(11,0), (11,0), (13,0), (11,0), (4,0), (10,0), (11,0), (10,0), (4,0), (16,0), (3,0), (10,0), (17,0), (5,0), (10,0), (4,0), (12,0), (11,0), (15,0), (19,0), (10,0), (6,0), (13,0), (9,0), (14,0), (11,0), (21,0), (11,0), (13,0), (13,0), (9,0), (11,0), (10,0), (0,19), (6,0), (5,0), (4,0), (1,0), (13,0), (4,0), (15,0), (13,0), (11,0), (12,0), (14,0), (9,0), (5,0), (13,0), (15,0), (18,0), (5,0), (4,0), (14,0), (3,0), (3,0), (10,0), (8,0), (3,0), (3,0), (1,0), (15,0), (10,0), (14,0), (3,0), (10,0), (6,0), (5,0), (4,0), (11,0), (11,0), (10,0), (19,0), (13,0), (3,0), (15,0), (18,0), (3,0), (25,0), (16,0), (12,0), (10,0), (9,0), (11,0), (10,0), (14,0), (11,0), (3,0), (16,0), (9,0), (13,0), (6,0), (16,0), (13,0), (15,0), (13,0), (10,0), (17,0), (11,0), (6,0), (13,0), (4,0), (17,0), (13,0), (16,0), (10,0), (18,0), (11,0), (11,0), (12,0), (25,0), (12,0), (0,7), (0,281)] (by decide)

private lemma h_28_8 : KRProp 28 8 :=
  checkKR_sound 28 8 [(3,3), (5,2), (11,1), (13,1), (23,1)] [(14,0), (5,0), (2,0), (3,0), (0,29), (1,7), (11,0), (4,0), (9,0), (5,0), (13,0), (16,0), (4,0), (16,0), (5,0), (10,0), (12,0), (4,0), (15,0), (1,0), (11,0), (10,0), (14,0), (13,0), (17,0), (5,0), (22,0), (7,0), (5,0), (4,0), (16,0), (3,0), (15,0), (6,0), (16,0), (1,0), (13,0), (21,0), (14,0), (5,0), (4,0), (2,0), (3,0), (2,0), (11,0), (4,0), (15,0), (10,0), (14,0), (1,13), (7,0), (5,0), (4,0), (20,0), (3,0), (18,0), (2,0), (3,0), (9,0), (2,0), (4,0), (16,0), (1,0), (4,0), (6,0), (12,0), (12,0), (17,0), (11,0), (13,0), (4,0), (13,0), (10,0), (14,0), (12,0), (4,0), (18,0), (12,0), (1,0), (12,0), (23,0), (0,677), (15,0), (12,0), (11,0), (17,0)] (by decide)

private lemma h_28_9 : KRProp 28 9 :=
  checkKR_sound 28 9 [(3,1), (5,2), (11,1), (13,1), (19,1), (23,1)] [(3,0), (3,0), (1,0), (6,0), (5,0), (17,0), (13,0), (2,0), (12,0), (1,0), (18,0), (8,0), (6,0), (4,0), (16,0), (2,0), (14,0), (5,0), (4,0), (16,0), (10,0), (12,0), (2,0), (2,0), (1,0), (21,0), (5,0), (3,0), (5,0), (11,0), (2,0), (15,0), (1,0), (13,0), (5,0), (12,0), (4,0), (21,0), (2,0), (7,0), (6,0), (4,0), (13,0), (2,0), (11,0), (1,0), (6,0), (4,0), (19,0), (10,0), (12,0), (2,0), (5,0), (1,0), (18,0), (5,0), (14,0), (13,0), (5,0), (2,0), (13,0), (1,0), (13,0), (5,0), (5,0), (7,0), (2,0), (11,0), (15,0), (1,0), (12,0), (5,0), (12,0), (2,0), (21,0), (2,0), (3,0), (1,0), (11,0), (5,0), (24,0), (7,0), (3,0), (2,0), (14,0), (1,0), (21,0)] (by decide)

private lemma h_28_10 : KRProp 28 10 :=
  checkKR_sound 28 10 [(3,3), (5,1), (11,1), (13,1), (19,1), (23,1)] [(5,0), (6,0), (4,0), (17,0), (6,0), (2,0), (2,0), (15,0), (3,0), (14,0), (6,0), (3,0), (3,0), (13,0), (12,0), (16,0), (12,0), (7,0), (6,0), (3,0), (5,0), (17,0), (8,0), (0,5), (6,0), (3,0), (4,0), (5,0), (0,5), (4,0), (5,0), (3,0), (3,0), (2,0), (4,0), (2,0), (22,0), (22,0), (7,0), (6,0), (3,0), (4,0), (6,0), (3,0), (16,0), (7,0), (8,0), (6,0), (3,0), (4,0), (17,0), (5,0), (5,0), (18,0), (0,5), (6,0), (6,0), (3,0), (6,0), (4,0), (15,0), (6,0), (2,0), (7,0), (6,0), (3,0), (5,0), (21,0), (4,0), (5,0), (3,0), (6,0), (3,0), (4,0), (2,0), (22,0), (13,0), (15,0), (14,0), (6,0), (3,0), (4,0), (3,0), (14,0), (0,5), (0,5), (6,0), (3,0), (4,0), (17,0), (8,0), (3,0), (2,0), (14,0), (2,0), (3,0), (4,0), (4,0), (6,0), (13,0), (0,5), (6,0), (3,0), (4,0), (17,0), (6,0), (2,0), (12,0), (7,0), (0,5), (3,0), (4,0), (13,0), (6,0), (3,0), (15,0), (0,5), (0,5)] (by decide)

private lemma h_28_11 : KRProp 28 11 :=
  checkKR_sound 28 11 [(3,3), (5,1), (13,1), (17,1), (19,1), (23,1)] [(13,0), (7,0), (3,0), (7,0), (4,0), (4,0), (14,0), (13,0), (17,0), (4,0), (5,0), (6,0), (6,0), (21,0), (7,0), (9,0), (4,0), (5,0), (3,0), (7,0), (16,0), (5,0), (6,0), (7,0), (7,0), (2,0), (5,0), (6,0), (0,61), (5,0), (6,0), (7,0), (4,0), (5,0), (7,0), (4,0), (17,0), (8,0), (9,0), (7,0), (8,0), (7,0), (4,0), (4,0), (3,0), (6,0), (4,0), (7,0), (7,0), (4,0), (5,0), (9,0), (5,0), (15,0), (0,23), (7,0), (7,0), (4,0), (7,0), (5,0), (6,0), (7,0), (4,0), (7,0), (4,0), (5,0), (3,0), (23,0), (14,0), (16,0), (4,0), (4,0), (3,0), (7,0), (4,0), (2,0), (23,0), (8,0), (6,0), (5,0), (7,0), (4,0), (19,0), (0,137), (6,0), (7,0), (7,0), (4,0), (5,0), (8,0), (9,0), (4,0), (3,0), (15,0), (4,0), (5,0), (17,0), (7,0), (3,0), (13,0), (8,0), (0,73), (3,0), (7,0), (2,0), (5,0), (4,0), (8,0), (5,0), (6,0), (7,0), (4,0), (5,0), (18,0), (1,0), (0,4153), (1,5), (0,6389)] (by decide)

private lemma h_28_12 : KRProp 28 12 :=
  checkKR_sound 28 12 [(2,2), (3,2), (5,1), (13,1), (17,1), (19,1), (23,1)] [(5,0), (7,0), (9,0), (14,0), (16,0), (8,0), (10,0), (4,0), (6,0), (5,0), (3,0), (4,0), (6,0), (5,0), (7,0), (2,0), (15,0), (7,0), (6,0), (14,0), (16,0), (5,0), (4,0), (5,0), (5,0), (16,0), (4,0), (18,0), (5,0), (3,0), (7,0), (11,0), (10,0), (15,0), (5,0), (6,0), (8,0), (4,0), (9,0), (5,0), (4,0), (4,0), (6,0), (5,0), (16,0), (4,0), (6,0), (5,0), (10,0), (8,0), (4,0), (17,0), (19,0), (9,0), (7,0), (10,0), (8,0), (5,0), (5,0), (8,0), (4,0), (6,0), (3,0), (3,0), (4,0), (7,0), (4,0), (5,0), (6,0), (8,0), (4,0), (6,0), (6,0), (6,0), (5,0), (4,0), (7,0), (5,0), (8,0), (4,0), (6,0), (5,0), (3,0), (5,0), (7,0), (7,0), (22,0), (9,0), (6,0), (9,0), (6,0), (16,0), (8,0), (4,0), (8,0), (18,0), (6,0), (3,0), (3,0), (4,0), (6,0), (5,0), (2,0), (8,0), (4,0), (6,0), (6,0), (7,0), (3,0), (7,0), (8,0), (4,0), (5,0), (3,0), (4,0), (6,0), (5,0), (3,0), (4,0), (10,0), (8,0), (4,0), (6,0), (7,0), (21,0), (16,0), (9,0), (5,0), (4,0), (5,0), (8,0), (6,0), (5,0), (3,0), (4,0), (4,0), (8,0), (4,0), (4,0), (16,0), (9,0), (3,0), (7,0), (5,0), (24,0), (5,0), (11,0), (5,0), (3,0), (4,0), (6,0), (5,0), (3,0), (4,0), (4,0), (5,0), (7,0), (24,0), (9,0), (6,0), (15,0), (9,0), (0,3), (5,0), (3,0), (4,0), (5,0), (5,0), (18,0), (4,0), (6,0), (5,0), (5,0), (7,0), (2,0), (3,0), (7,0), (15,0), (24,0), (7,0), (8,0), (7,0), (5,0), (4,0), (8,0), (6,0), (5,0), (3,0), (4,0), (6,0), (20,0), (17,0), (8,0), (0,2), (14,0), (9,0), (7,0), (18,0), (0,3), (2,0), (4,0), (5,0), (5,0), (3,0), (4,0), (6,0), (5,0), (3,0), (10,0), (8,0), (4,0), (5,0), (11,0), (10,0), (4,0), (9,0), (6,0), (5,0), (16,0), (2,0), (6,0), (5,0), (3,0), (18,0), (6,0), (5,0), (4,0), (5,0), (7,0), (14,0), (16,0), (8,0), (9,0), (6,0), (0,3), (4,0), (11,0), (5,0), (9,0), (4,0), (6,0), (3,0), (3,0), (4,0), (5,0), (7,0), (5,0), (9,0), (6,0), (4,0), (6,0), (0,3), (9,0), (10,0), (4,0), (4,0), (5,0), (18,0), (4,0), (6,0), (5,0), (3,0), (2,0), (8,0), (8,0), (6,0), (24,0), (21,0), (0,2), (9,0), (6,0)] (by decide)

private lemma h_28_13 : KRProp 28 13 :=
  checkKR_sound 28 13 [(2,2), (3,3), (5,2), (17,1), (19,1), (23,1)] [(6,0), (4,0), (7,0), (3,0), (1,0), (15,0), (0,17), (3,0), (9,0), (6,0), (8,0), (3,0), (7,0), (7,0), (1,0), (9,0), (8,0), (3,0), (5,0), (7,0), (6,0), (5,0), (5,0), (6,0), (1,0), (7,0), (1,0), (19,0), (6,0), (4,0), (6,0), (7,0), (6,0), (6,0), (3,0), (8,0), (3,0), (1,0), (6,0), (9,0), (3,0), (10,0), (11,0), (9,0), (3,0), (3,0), (8,0), (3,0), (1,0), (4,0), (1,0), (6,0), (10,0), (7,0), (5,0), (10,0), (6,0), (6,0), (6,0), (9,0), (1,0), (6,0), (4,0), (4,0), (5,0), (7,0), (6,0), (4,0), (3,0), (3,0), (3,0), (1,0), (9,0), (1,0), (3,0), (7,0), (7,0), (8,0), (3,0), (6,0), (19,0), (3,0), (5,0), (3,0), (1,0), (16,0), (9,0), (5,0), (10,0), (7,0), (15,0), (4,0), (9,0), (5,0), (9,0), (1,0), (7,0), (1,0), (4,0), (5,0), (7,0), (6,0), (4,0), (5,0), (6,0), (3,0), (9,0), (5,0), (1,0), (3,0), (8,0), (4,0), (8,0), (3,0), (6,0), (22,0), (3,0), (8,0), (3,0), (1,0), (25,0), (1,0), (10,0), (7,0), (5,0), (4,0), (7,0), (3,0), (5,0), (6,0), (1,0), (7,0), (1,0), (4,0), (5,0), (5,0), (6,0), (4,0), (5,0), (8,0), (3,0), (5,0), (7,0), (1,0), (3,0), (3,0), (6,0), (25,0), (3,0), (5,0), (8,0), (3,0), (15,0), (3,0), (1,0), (7,0), (1,0), (10,0), (4,0), (8,0), (6,0), (6,0), (9,0), (2,0), (4,0), (5,0), (6,0), (1,0), (7,0), (5,0), (7,0), (6,0), (4,0), (4,0), (7,0), (3,0), (8,0), (3,0), (1,0), (3,0), (1,0), (23,0), (8,0), (3,0), (10,0), (7,0), (1,13), (5,0), (3,0), (5,0), (7,0), (1,0), (16,0), (6,0), (3,0), (6,0), (15,0), (9,0), (5,0), (3,0), (5,0), (6,0), (1,0), (4,0), (1,0), (7,0), (6,0), (4,0), (16,0), (6,0), (6,0), (2,0), (3,0), (5,0), (3,0), (1,0), (11,0), (5,0), (3,0), (7,0), (23,0), (4,0), (3,0), (3,0), (20,0), (3,0), (1,0), (7,0), (1,0), (25,0), (9,0), (9,0), (7,0), (7,0), (0,11), (5,0), (6,0), (6,0), (10,0), (1,0), (7,0), (4,0), (4,0), (5,0), (7,0), (6,0), (4,0), (3,0), (3,0), (3,0), (1,0), (7,0), (1,0), (3,0), (6,0), (10,0), (8,0), (3,0), (6,0), (5,0), (3,0), (8,0), (3,0), (1,0), (8,0), (9,0), (5,0), (9,0), (10,0), (7,0), (4,0)] (by decide)

private lemma h_28_14 : KRProp 28 14 :=
  checkKR_sound 28 14 [(2,2), (3,3), (5,2), (17,1), (19,1), (23,1)] [(7,0), (5,0), (8,0), (4,0), (2,0), (16,0), (1,17), (4,0), (10,0), (6,0), (2,0), (4,0), (6,0), (8,0), (2,0), (10,0), (9,0), (4,0), (6,0), (8,0), (7,0), (6,0), (6,0), (7,0), (2,0), (8,0), (2,0), (20,0), (2,0), (5,0), (7,0), (8,0), (7,0), (2,0), (4,0), (9,0), (4,0), (2,0), (7,0), (6,0), (4,0), (11,0), (2,0), (10,0), (4,0), (4,0), (9,0), (4,0), (2,0), (5,0), (2,0), (7,0), (0,11), (8,0), (6,0), (11,0), (7,0), (7,0), (7,0), (11,0), (2,0), (2,0), (5,0), (5,0), (6,0), (8,0), (7,0), (5,0), (4,0), (4,0), (4,0), (2,0), (10,0), (2,0), (4,0), (2,0), (8,0), (5,0), (4,0), (7,0), (2,0), (4,0), (6,0), (4,0), (2,0), (17,0), (10,0), (6,0), (6,0), (2,0), (16,0), (5,0), (8,0), (6,0), (10,0), (2,0), (3,0), (2,0), (5,0), (6,0), (8,0), (7,0), (5,0), (6,0), (7,0), (4,0), (10,0), (6,0), (2,0), (4,0), (9,0), (5,0), (9,0), (4,0), (7,0), (24,0), (4,0), (9,0), (4,0), (2,0), (5,0), (2,0), (11,0), (8,0), (2,0), (5,0), (8,0), (4,0), (2,0), (7,0), (2,0), (6,0), (2,0), (5,0), (6,0), (6,0), (7,0), (2,0), (6,0), (9,0), (4,0), (6,0), (2,0), (2,0), (4,0), (4,0), (7,0), (11,0), (4,0), (6,0), (9,0), (4,0), (6,0), (4,0), (2,0), (8,0), (2,0), (0,11), (5,0), (9,0), (7,0), (7,0), (10,0), (3,0), (5,0), (6,0), (7,0), (2,0), (6,0), (6,0), (8,0), (7,0), (5,0), (5,0), (8,0), (4,0), (16,0), (2,0), (2,0), (4,0), (2,0), (6,0), (9,0), (4,0), (11,0), (8,0), (2,0), (6,0), (4,0), (6,0), (8,0), (2,0), (17,0), (7,0), (4,0), (7,0), (16,0), (10,0), (6,0), (4,0), (6,0), (7,0), (2,0), (6,0), (2,0), (2,0), (7,0), (5,0), (17,0), (7,0), (6,0), (3,0), (4,0), (6,0), (4,0), (2,0), (12,0), (6,0), (4,0), (8,0), (24,0), (5,0), (4,0), (4,0), (21,0), (2,0), (2,0), (8,0), (2,0), (0,7), (10,0), (6,0), (8,0), (8,0), (2,0), (6,0), (7,0), (7,0), (11,0), (2,0), (2,0), (5,0), (5,0), (6,0), (8,0), (7,0), (5,0), (4,0), (4,0), (4,0), (2,0), (8,0), (2,0), (4,0), (2,0), (24,0), (9,0), (4,0), (7,0), (2,0), (4,0), (18,0), (4,0), (2,0), (9,0), (10,0), (6,0), (10,0), (2,0), (8,0), (5,0)] (by decide)

private lemma h_28_15 : KRProp 28 15 :=
  checkKR_sound 28 15 [(2,2), (3,2), (5,1), (13,1), (17,1), (19,1), (23,1)] [(3,0), (8,0), (3,0), (21,0), (5,0), (6,0), (1,0), (7,0), (3,0), (3,0), (6,0), (7,0), (7,0), (2,0), (1,0), (2,0), (3,0), (10,0), (3,0), (17,0), (6,0), (8,0), (1,0), (8,0), (3,0), (11,0), (3,0), (21,0), (3,0), (6,0), (1,0), (5,0), (1,0), (5,0), (3,0), (8,0), (7,0), (6,0), (12,0), (2,0), (1,0), (2,0), (3,0), (3,0), (3,0), (18,0), (9,0), (3,0), (1,0), (2,0), (1,0), (6,0), (3,0), (6,0), (10,0), (13,0), (6,0), (8,0), (1,0), (12,0), (3,0), (3,0), (3,0), (6,0), (7,0), (5,0), (1,0), (5,0), (3,0), (11,0), (3,0), (8,0), (3,0), (9,0), (1,0), (2,0), (1,0), (3,0), (3,0), (7,0), (9,0), (3,0), (6,0), (2,0), (1,0), (2,0), (3,0), (12,0), (3,0), (22,0), (6,0), (20,0), (9,0), (1,0), (11,0), (3,0), (4,0), (3,0), (6,0), (7,0), (9,0), (1,0), (5,0), (1,0), (7,0), (3,0), (9,0), (6,0), (5,0), (10,0), (2,0), (1,0), (2,0), (3,0), (6,0), (3,0), (3,0), (6,0), (7,0), (1,0), (2,0), (1,0), (9,0), (3,0), (5,0), (8,0), (0,3), (8,0), (1,0), (6,0), (3,0), (7,0), (3,0), (6,0), (7,0), (7,0), (1,0), (5,0), (1,0), (3,0), (3,0), (6,0), (5,0), (8,0), (6,0), (2,0), (1,0), (2,0), (3,0), (7,0), (3,0), (3,0), (6,0), (7,0), (1,0), (2,0), (1,0), (8,0), (3,0), (9,0), (0,3), (6,0), (8,0), (1,0), (6,0), (1,0), (8,0), (3,0), (7,0), (7,0), (9,0), (3,0), (5,0), (1,0), (3,0), (3,0), (6,0), (3,0), (7,0), (10,0), (11,0), (1,0), (2,0), (1,0), (22,0), (3,0), (3,0), (6,0), (7,0), (9,0), (2,0), (1,0), (2,0), (3,0), (8,0), (3,0), (10,0), (0,3), (6,0), (5,0), (1,0), (8,0), (3,0), (6,0), (3,0), (3,0), (3,0), (6,0), (1,0), (5,0), (1,0), (8,0), (3,0), (13,0), (7,0), (12,0), (9,0), (2,0), (1,0), (2,0), (3,0), (3,0), (3,0), (21,0), (9,0), (3,0), (1,0), (2,0), (1,0), (0,3), (3,0), (0,3), (0,3), (9,0), (0,3), (1,0), (8,0), (1,0), (12,0), (3,0), (3,0), (3,0), (6,0), (7,0), (5,0), (1,0), (5,0), (3,0), (9,0), (3,0), (6,0), (3,0), (0,3), (1,0), (2,0), (1,0), (3,0), (3,0), (7,0), (7,0), (3,0), (6,0), (2,0), (1,0), (2,0), (3,0), (0,3), (3,0), (8,0), (0,3), (9,0)] (by decide)

private lemma h_28_16 : KRProp 28 16 :=
  checkKR_sound 28 16 [(3,3), (5,1), (13,1), (17,1), (19,1), (23,1)] [(2,0), (0,13), (3,0), (7,0), (4,0), (3,0), (4,0), (6,0), (8,0), (4,0), (20,0), (9,0), (2,0), (6,0), (8,0), (4,0), (3,0), (4,0), (3,0), (7,0), (2,0), (7,0), (12,0), (13,0), (12,0), (4,0), (2,0), (6,0), (4,0), (9,0), (6,0), (2,0), (4,0), (10,0), (3,0), (3,0), (4,0), (0,17), (7,0), (12,0), (4,0), (7,0), (4,0), (2,0), (8,0), (7,0), (9,0), (3,0), (4,0), (4,0), (10,0), (2,0), (10,0), (9,0), (6,0), (4,0), (7,0), (4,0), (2,0), (4,0), (6,0), (12,0), (3,0), (4,0), (4,0), (10,0), (2,0), (9,0), (6,0), (8,0), (2,0), (9,0), (8,0), (7,0), (6,0), (4,0), (2,0), (0,13), (2,0), (3,0), (7,0), (4,0), (3,0), (4,0), (0,11), (1,5), (6,0), (4,0), (4,0), (13,0), (2,0), (9,0), (8,0), (6,0), (3,0), (4,0), (3,0), (7,0), (2,0), (0,41), (1,5), (7,0), (2,0), (12,0), (4,0), (2,0), (6,0), (4,0), (7,0), (11,0), (2,0), (4,0), (8,0), (3,0), (3,0), (4,0), (9,0), (6,0)] (by decide)

private lemma h_28_17 : KRProp 28 17 :=
  checkKR_sound 28 17 [(3,3), (5,1), (11,1), (13,1), (19,1), (23,1)] [(3,0), (1,13), (6,0), (6,0), (3,0), (3,0), (9,0), (6,0), (10,0), (4,0), (3,0), (5,0), (1,0), (5,0), (7,0), (9,0), (4,0), (4,0), (3,0), (5,0), (3,0), (1,23), (14,0), (11,0), (3,0), (5,0), (3,0), (7,0), (2,0), (10,0), (7,0), (1,0), (3,0), (5,0), (6,0), (3,0), (6,0), (3,0), (10,0), (3,0), (5,0), (11,0), (4,0), (1,0), (5,0), (1,17), (8,0), (3,0), (5,0), (6,0), (4,0), (3,0), (12,0), (11,0), (2,5), (5,0), (2,0), (5,0), (3,0), (5,0), (7,0), (13,0), (3,0), (19,0), (3,0), (3,0), (7,0), (2,0), (11,0), (11,0), (1,0), (3,0), (5,0), (11,0), (3,0), (10,0), (7,0), (9,0), (3,0), (3,0), (5,0), (6,0), (1,0), (5,0), (10,0), (14,0), (3,0), (5,0), (5,0), (11,0), (3,0), (10,0), (9,0), (7,0), (3,0), (5,0), (2,0), (9,0), (7,0), (5,0), (7,0), (0,13), (1,0), (5,0), (4,0), (3,0), (3,0), (0,79), (0,223), (8,0), (3,0), (6,0), (4,0), (3,0), (1,0), (5,0), (15,0), (11,0)] (by decide)

private lemma h_28_18 : KRProp 28 18 :=
  checkKR_sound 28 18 [(3,1), (5,2), (11,1), (13,1), (19,1), (23,1)] [(3,0), (7,0), (4,0), (3,0), (8,0), (4,0), (5,0), (2,0), (3,0), (4,0), (3,0), (5,0), (5,0), (4,0), (3,0), (2,0), (6,0), (2,0), (8,0), (3,0), (4,0), (3,0), (2,0), (4,0), (2,0), (3,0), (3,0), (6,0), (4,0), (6,0), (2,0), (5,0), (4,0), (3,0), (4,0), (6,0), (4,0), (3,0), (2,0), (6,0), (6,0), (4,0), (3,0), (8,0), (6,0), (4,0), (2,0), (8,0), (3,0), (4,0), (3,0), (2,0), (4,0), (4,0), (3,0), (5,0), (6,0), (4,0), (4,0), (2,0), (6,0), (4,0), (3,0), (4,0), (6,0), (4,0), (3,0), (2,0), (6,0), (4,0), (6,0), (8,0), (6,0), (4,0), (3,0), (2,0), (6,0), (4,0), (3,0), (5,0), (6,0), (4,0), (7,0), (2,0), (6,0), (4,0), (3,0)] (by decide)

private lemma h_28_19 : KRProp 28 19 :=
  checkKR_sound 28 19 [(3,3), (5,2), (11,1), (13,1), (23,1)] [(4,0), (3,0), (4,0), (1,0), (4,0), (8,0), (8,0), (5,0), (5,0), (4,0), (1,0), (12,0), (9,0), (5,0), (3,0), (10,0), (6,0), (1,0), (7,0), (3,0), (4,0), (9,0), (9,0), (5,0), (4,0), (1,0), (10,0), (3,0), (6,0), (5,0), (7,0), (5,0), (4,0), (1,0), (9,0), (3,0), (7,0), (9,0), (12,0), (7,0), (4,0), (7,0), (2,0), (4,0), (1,0), (9,0), (9,0), (7,0), (11,0), (10,0), (3,0), (3,0), (1,0), (5,0), (9,0), (4,0), (15,0), (9,0), (5,0), (4,0), (1,0), (7,0), (3,0), (5,0), (6,0), (13,0), (5,0), (4,0), (1,0), (11,0), (6,0), (6,0), (0,17), (13,0), (5,0), (5,0), (1,0), (3,0), (3,0), (7,0), (9,0), (16,0), (5,0), (4,0), (1,0), (9,0)] (by decide)

private lemma h_28_20 : KRProp 28 20 :=
  checkKR_sound 28 20 [(2,1), (3,3), (5,1), (11,1), (13,1), (23,1)] [(11,0), (2,0), (6,0), (2,0), (4,0), (13,0), (8,0), (5,0), (9,0), (2,0), (6,0), (12,0), (6,0), (4,0), (5,0), (4,0), (2,0), (11,0), (9,0), (6,0), (7,0), (4,0), (2,0), (7,0), (8,0), (6,0), (4,0), (6,0), (6,0), (5,0), (10,0), (2,0), (13,0), (13,0), (4,0), (3,0), (7,0), (4,0), (6,0), (2,0), (5,0), (6,0), (6,0), (7,0), (5,0), (8,0), (2,0), (14,0), (10,0), (8,0), (3,0), (2,0), (4,0), (5,0), (2,0), (6,0), (6,0), (3,0), (10,0), (5,0), (8,0), (2,0), (10,0), (16,0), (12,0), (4,0), (4,0), (4,0), (4,0), (2,0), (2,0), (6,0), (5,0), (10,0), (6,0), (5,0), (5,0), (16,0), (2,0), (2,0), (10,0), (4,0), (4,0), (6,0), (7,0), (7,0), (2,0), (14,0), (8,0), (6,0), (4,0), (5,0), (6,0), (2,0), (17,0), (12,0), (11,0), (6,0), (4,0), (6,0), (7,0), (2,0), (6,0), (4,0), (8,0), (4,0), (6,0), (8,0), (5,0), (13,0), (2,0), (18,0), (14,0)] (by decide)

private lemma h_28_21 : KRProp 28 21 :=
  checkKR_sound 28 21 [(2,1), (3,2), (5,1), (11,1), (13,1), (23,1)] [(3,0), (7,0), (6,0), (9,0), (6,0), (3,0), (5,0), (7,0), (5,0), (6,0), (5,0), (10,0), (12,0), (3,0), (5,0), (7,0), (3,0), (5,0), (7,0), (7,0), (6,0), (13,0), (6,0), (5,0), (1,0), (3,0), (5,0), (7,0), (3,0), (7,0), (8,0), (5,0), (12,0), (19,0), (15,0), (4,0), (6,0), (5,0), (6,0), (3,0), (1,0), (11,0), (6,0), (12,0), (11,0), (11,0), (7,0), (5,0), (3,0), (5,0), (7,0), (3,0), (11,0), (7,0), (6,0), (6,0), (15,0), (9,0), (5,0), (5,0), (7,0), (3,0), (8,0), (6,0), (7,0), (5,0), (6,0), (7,0), (0,3), (18,0), (7,0), (5,0), (7,0), (3,0), (9,0), (7,0), (5,0), (7,0), (15,0), (6,0), (14,0), (0,3)] (by decide)

private lemma h_28_22 : KRProp 28 22 :=
  checkKR_sound 28 22 [(2,1), (3,3), (5,1), (13,1), (23,1)] [(4,0), (4,0), (6,0), (4,0), (6,0), (15,0), (4,0), (1,0), (4,0), (4,0), (6,0), (8,0), (6,0), (5,0), (1,0), (7,0), (14,0), (4,0), (9,0), (6,0), (5,0), (1,0), (6,0), (7,0), (4,0), (8,0), (8,0), (2,0), (12,0), (7,0), (1,0), (4,0), (2,0), (7,0), (14,0), (6,0), (6,0), (1,0), (4,0), (9,0), (4,0), (16,0), (10,0), (8,0), (6,0), (7,0), (1,0), (4,0), (0,19), (14,0), (6,0)] (by decide)

private lemma h_28_23 : KRProp 28 23 :=
  checkKR_sound 28 23 [(2,1), (3,3), (5,2), (13,1)] [(5,0), (5,0), (7,0), (5,0), (3,0), (8,0), (13,0), (7,0), (2,0), (5,0), (17,0), (8,0), (11,0), (5,0), (2,0), (5,0), (5,0), (6,0), (9,0), (7,0), (3,0), (2,0), (8,0), (3,0), (5,0), (10,0), (3,0), (3,0), (10,0), (8,0), (2,0), (5,0), (11,0), (14,0), (5,0)] (by decide)

private lemma h_28_24 : KRProp 28 24 :=
  checkKR_sound 28 24 [(3,2), (5,2), (13,1)] [(4,0), (4,0), (4,0), (6,0), (10,0), (4,0), (3,0), (4,0), (4,0), (4,0), (4,0)] (by decide)

private lemma h_28_25 : KRProp 28 25 :=
  checkKR_sound 28 25 [(3,3), (13,1)] [(1,0), (7,0), (3,0)] (by decide)

private lemma h_28_26 : KRProp 28 26 :=
  checkKR_sound 28 26 [(3,3)] [] (by decide)

private lemma h_28_27 : KRProp 28 27 :=
  checkKR_sound 28 27 [] [] (by decide)

private lemma h_29_0 : KRProp 29 0 :=
  checkKR_sound 29 0 [] [] (by decide)

private lemma h_29_1 : KRProp 29 1 :=
  checkKR_sound 29 1 [(2,2), (7,1)] [] (by decide)

private lemma h_29_2 : KRProp 29 2 :=
  checkKR_sound 29 2 [(2,1), (3,3), (7,1)] [(8,0), (5,0), (23,0), (11,0), (9,0), (5,0)] (by decide)

private lemma h_29_3 : KRProp 29 3 :=
  checkKR_sound 29 3 [(2,2), (3,2), (7,1), (13,1)] [(7,0), (6,0), (8,0), (10,0), (12,0), (7,0), (6,0), (9,0), (10,0), (7,0), (6,0), (9,0), (9,0), (14,0), (16,0), (9,0), (10,0), (10,0), (16,0), (18,0), (10,0), (7,0)] (by decide)

private lemma h_29_4 : KRProp 29 4 :=
  checkKR_sound 29 4 [(3,2), (5,2), (7,1), (13,1)] [(13,0), (9,0), (12,0), (25,0), (5,0), (7,0), (9,0), (3,0), (10,0), (7,0), (8,0), (7,0), (8,0), (7,0), (7,0), (9,0), (9,0), (13,0), (15,0), (9,0), (19,0), (11,0), (13,0), (9,0), (9,0), (14,0), (10,0)] (by decide)

private lemma h_29_5 : KRProp 29 5 :=
  checkKR_sound 29 5 [(2,3), (3,3), (5,1), (7,1), (13,1)] [(9,0), (13,0), (7,0), (9,0), (4,0), (13,0), (11,0), (17,0), (9,0), (10,0), (8,0), (10,0), (14,0), (10,0), (9,0), (20,0), (8,0), (4,0), (8,0), (10,0), (12,0), (12,0), (7,0), (9,0), (9,0), (8,0), (7,0), (11,0), (13,0), (6,0), (7,0), (9,0), (7,0), (8,0), (11,0), (8,0), (8,0), (10,0), (10,0), (12,0), (11,0), (6,0), (7,0), (7,0), (9,0), (8,0), (6,0), (2,0), (13,0), (8,0), (8,0), (10,0), (6,0), (7,0), (9,0), (9,0), (8,0), (11,0), (13,0), (9,0), (13,0), (10,0), (13,0), (17,0), (7,0), (8,0), (11,0), (2,0), (10,0), (15,0), (14,0), (10,0), (15,0), (8,0), (10,0), (19,0), (13,0), (13,0), (12,0), (10,0), (12,0), (18,0), (11,0), (18,0), (12,0), (9,0), (10,0), (14,0), (11,0), (7,0), (9,0), (14,0), (7,0), (15,0), (9,0), (14,0), (8,0), (13,0), (12,0), (10,0), (15,0), (0,5), (7,0), (14,0), (10,0), (8,0), (11,0)] (by decide)

private lemma h_29_6 : KRProp 29 6 :=
  checkKR_sound 29 6 [(2,2), (3,2), (5,1), (7,1), (13,1), (23,1)] [(10,0), (21,0), (12,0), (9,0), (3,0), (11,0), (24,0), (10,0), (13,0), (12,0), (14,0), (7,0), (8,0), (7,0), (9,0), (12,0), (9,0), (12,0), (11,0), (3,0), (2,0), (3,0), (14,0), (9,0), (4,0), (7,0), (8,0), (10,0), (14,0), (19,0), (5,0), (11,0), (16,0), (3,0), (11,0), (15,0), (5,0), (14,0), (14,0), (3,0), (13,0), (19,0), (13,0), (13,0), (10,0), (13,0), (0,2), (19,0), (15,0), (9,0), (14,0), (11,0), (16,0), (12,0), (14,0), (9,0), (5,0), (4,0), (0,2), (3,0), (0,2), (8,0), (2,0), (7,0), (8,0), (3,0), (9,0), (12,0), (5,0), (9,0), (11,0), (13,0), (2,0), (7,0), (10,0), (5,0), (4,0), (7,0), (3,0), (10,0), (3,0), (13,0), (7,0), (21,0), (13,0), (9,0), (15,0), (12,0), (14,0), (7,0), (2,0), (5,0), (9,0), (10,0), (9,0), (5,0), (9,0), (11,0), (10,0), (16,0), (14,0), (3,0), (16,0), (12,0), (9,0), (15,0), (12,0), (7,0), (20,0), (19,0), (0,3), (13,0), (20,0), (9,0), (13,0), (13,0), (11,0), (7,0), (8,0), (13,0), (9,0), (21,0), (15,0), (0,2), (10,0)] (by decide)

private lemma h_29_7 : KRProp 29 7 :=
  checkKR_sound 29 7 [(2,3), (3,2), (5,1), (11,1), (13,1), (23,1)] [(11,0), (15,0), (12,0), (13,0), (13,0), (3,0), (10,0), (4,0), (12,0), (8,0), (9,0), (3,0), (12,0), (10,0), (13,0), (13,0), (8,0), (9,0), (11,0), (4,0), (3,0), (5,0), (3,0), (17,0), (4,0), (9,0), (11,0), (15,0), (10,0), (13,0), (6,0), (5,0), (3,0), (8,0), (4,0), (13,0), (10,0), (11,0), (5,0), (8,0), (4,0), (11,0), (2,0), (15,0), (17,0), (3,0), (19,0), (5,0), (17,0), (6,0), (10,0), (12,0), (16,0), (10,0), (20,0), (6,0), (5,0), (3,0), (18,0), (4,0), (10,0), (13,0), (10,0), (5,0), (16,0), (6,0), (6,0), (5,0), (3,0), (8,0), (10,0), (10,0), (12,0), (17,0), (13,0), (16,0), (14,0), (16,0), (15,0), (5,0), (8,0), (6,0), (4,0), (3,0), (10,0), (4,0), (8,0), (9,0), (11,0), (3,0), (8,0), (9,0), (14,0), (16,0), (10,0), (13,0), (19,0), (22,0), (5,0), (12,0), (4,0), (10,0), (2,0), (13,0), (5,0), (10,0), (4,0), (19,0), (10,0), (10,0), (13,0), (18,0), (3,0), (12,0), (3,0), (3,0), (12,0), (4,0), (13,0), (12,0), (15,0), (10,0), (11,0), (10,0), (17,0), (14,0), (3,0), (6,0), (3,0), (10,0), (11,0), (4,0), (15,0), (10,0), (5,0), (12,0), (17,0), (12,0), (17,0), (9,0), (5,0), (12,0), (9,0), (13,0), (11,0), (10,0), (10,0), (13,0), (15,0), (6,0), (5,0), (3,0), (5,0), (4,0), (8,0), (4,0), (11,0), (16,0), (10,0), (13,0), (19,0), (2,0), (15,0), (17,0), (3,0), (20,0), (5,0), (10,0), (13,0), (14,0), (22,0), (15,0), (18,0)] (by decide)

private lemma h_29_8 : KRProp 29 8 :=
  checkKR_sound 29 8 [(3,3), (5,1), (7,1), (11,1), (13,1), (23,1)] [(11,0), (7,0), (5,0), (14,0), (9,0), (11,0), (14,0), (9,0), (5,0), (9,0), (11,0), (4,0), (5,0), (11,0), (17,0), (5,0), (11,0), (5,0), (5,0), (13,0), (13,0), (13,0), (15,0), (5,0), (6,0), (17,0), (3,0), (11,0), (5,0), (13,0), (7,0), (5,0), (9,0), (7,0), (15,0), (11,0), (7,0), (17,0), (13,0), (17,0), (11,0), (5,0), (7,0), (5,0), (14,0), (13,0), (11,0), (5,0), (13,0), (11,0), (13,0), (7,0), (17,0), (15,0), (7,0), (5,0), (12,0), (4,0), (3,0), (19,0), (5,0), (15,0), (5,0), (9,0), (11,0), (5,0), (5,0), (11,0), (5,0), (11,0), (4,0), (11,0), (13,0), (13,0), (2,0), (11,0), (7,0), (4,0), (5,0), (11,0), (11,0), (15,0), (23,0), (13,0), (17,0), (3,0), (2,0), (7,0), (5,0), (13,0), (5,0), (23,0), (11,0), (15,0), (11,0), (11,0), (17,0), (13,0), (15,0), (13,0), (11,0), (13,0), (5,0), (13,0), (5,0), (3,0), (11,0), (5,0), (13,0), (15,0), (5,0), (11,0), (13,0), (15,0), (11,0), (15,0), (13,0)] (by decide)

private lemma h_29_9 : KRProp 29 9 :=
  checkKR_sound 29 9 [(2,2), (3,1), (5,2), (7,1), (11,1), (13,1), (23,1)] [(4,0), (13,0), (3,0), (4,0), (18,0), (3,0), (8,0), (3,0), (5,0), (10,0), (11,0), (10,0), (12,0), (13,0), (21,0), (2,0), (7,0), (5,0), (6,0), (3,0), (4,0), (5,0), (6,0), (12,0), (12,0), (5,0), (4,0), (5,0), (6,0), (3,0), (4,0), (4,0), (8,0), (4,0), (14,0), (6,0), (3,0), (6,0), (2,0), (10,0), (15,0), (7,0), (5,0), (2,0), (14,0), (2,0), (3,0), (3,0), (12,0), (12,0), (14,0), (13,0), (18,0), (15,0), (6,0), (12,0), (6,0), (3,0), (11,0), (4,0), (7,0), (13,0), (6,0), (14,0), (5,0), (10,0), (4,0), (13,0), (4,0), (3,0), (3,0), (2,0), (7,0), (5,0), (6,0), (3,0), (6,0), (4,0), (2,0), (4,0), (22,0), (13,0), (17,0), (2,0), (19,0), (2,0), (6,0), (3,0), (17,0), (14,0), (8,0), (7,0), (18,0), (6,0), (3,0), (14,0), (4,0), (5,0), (6,0), (3,0), (15,0), (4,0), (5,0), (15,0), (3,0), (4,0), (13,0), (13,0), (12,0), (5,0), (6,0), (15,0), (11,0), (2,0), (4,0), (14,0), (24,0), (3,0), (14,0), (10,0), (2,0), (4,0), (12,0), (13,0), (12,0), (11,0), (7,0), (8,0), (6,0), (5,0), (5,0), (4,0), (24,0), (4,0), (3,0), (3,0), (10,0), (4,0), (6,0), (12,0), (11,0), (19,0), (16,0), (5,0), (4,0), (6,0), (8,0), (7,0), (2,0), (3,0), (5,0), (10,0), (3,0), (12,0), (4,0), (5,0), (13,0), (3,0), (15,0), (21,0), (2,0), (4,0), (13,0), (5,0), (3,0), (13,0), (14,0), (5,0), (4,0), (3,0), (3,0), (13,0), (4,0), (16,0), (4,0), (20,0), (3,0), (15,0), (2,0), (7,0), (2,0), (6,0), (3,0), (16,0), (4,0), (5,0), (7,0), (0,2), (6,0), (3,0), (2,0), (4,0), (5,0), (6,0), (3,0), (5,0), (10,0), (5,0), (8,0), (3,0), (13,0), (6,0), (2,0), (4,0), (4,0), (6,0), (3,0), (11,0), (7,0), (11,0), (4,0), (6,0), (3,0), (4,0), (16,0), (2,0), (7,0), (0,2), (6,0), (8,0), (2,0), (4,0), (2,0), (12,0), (3,0), (24,0), (14,0), (5,0), (13,0), (0,2), (15,0), (21,0), (8,0), (7,0), (5,0), (6,0), (3,0), (6,0), (4,0), (17,0), (4,0), (22,0), (15,0), (5,0), (2,0), (4,0), (14,0), (4,0), (3,0), (3,0), (2,0), (13,0), (17,0), (6,0), (3,0), (13,0), (19,0), (2,0), (4,0), (14,0), (15,0), (11,0), (2,0), (17,0), (2,0), (6,0), (3,0), (24,0)] (by decide)

private lemma h_29_10 : KRProp 29 10 :=
  checkKR_sound 29 10 [(2,1), (3,1), (5,1), (7,1), (11,1), (13,1), (19,1), (23,1)] [(5,0), (7,0), (5,0), (12,0), (15,0), (3,0), (7,0), (0,2), (5,0), (5,0), (7,0), (4,0), (7,0), (3,0), (4,0), (13,0), (3,0), (15,0), (4,0), (24,0), (16,0), (4,0), (9,0), (18,0), (7,0), (22,0), (3,0), (8,0), (7,0), (4,0), (5,0), (3,0), (23,0), (14,0), (13,0), (9,0), (19,0), (6,0), (15,0), (5,0), (7,0), (13,0), (13,0), (13,0), (7,0), (24,0), (3,0), (5,0), (5,0), (15,0), (7,0), (13,0), (0,2), (5,0), (9,0), (7,0), (4,0), (3,0), (2,0), (9,0), (12,0), (3,0), (9,0), (13,0), (7,0), (11,0), (3,0), (13,0), (11,0), (3,0), (5,0), (5,0), (15,0), (5,0), (3,0), (9,0), (7,0), (3,0), (2,0), (7,0), (3,0), (5,0), (23,0), (7,0), (8,0), (5,0), (18,0), (5,0), (0,2), (3,0), (12,0), (8,0), (16,0), (5,0), (3,0), (5,0), (17,0), (8,0), (6,0), (4,0), (16,0), (8,0), (6,0), (21,0), (5,0), (5,0), (9,0), (13,0), (7,0), (3,0), (5,0), (7,0), (15,0), (14,0), (22,0), (7,0), (6,0), (2,0), (5,0), (13,0), (17,0), (9,0), (3,0), (7,0), (3,0), (0,2), (5,0), (5,0), (3,0), (5,0), (6,0), (22,0), (5,0), (6,0), (4,0), (4,0), (3,0), (14,0), (7,0), (4,0), (3,0), (9,0), (0,5), (7,0), (5,0), (6,0), (4,0), (14,0), (5,0), (5,0), (7,0), (13,0), (11,0), (3,0), (7,0), (7,0), (3,0), (20,0), (13,0), (16,0), (9,0), (8,0), (13,0), (4,0), (5,0), (21,0), (5,0), (15,0), (3,0), (14,0), (7,0), (13,0), (5,0), (3,0), (15,0), (0,2), (8,0), (6,0), (4,0), (0,2), (15,0), (2,0), (6,0), (7,0), (9,0), (17,0), (7,0), (4,0), (3,0), (17,0), (7,0), (19,0), (8,0), (5,0), (4,0), (8,0), (5,0), (11,0), (5,0), (15,0), (3,0), (17,0), (3,0), (21,0), (5,0), (15,0), (5,0), (5,0), (5,0), (14,0), (7,0), (4,0), (3,0), (5,0), (5,0), (4,0), (13,0), (3,0), (4,0), (23,0), (3,0), (14,0), (7,0), (0,2), (9,0), (8,0), (7,0), (4,0), (5,0), (21,0), (5,0), (0,2), (3,0), (21,0), (4,0), (13,0), (5,0), (3,0), (13,0), (0,2)] (by decide)

private lemma h_29_11 : KRProp 29 11 :=
  checkKR_sound 29 11 [(2,2), (3,3), (5,1), (7,1), (13,1), (19,1), (23,1)] [(5,0), (2,0), (8,0), (6,0), (15,0), (16,0), (8,0), (2,0), (6,0), (9,0), (5,0), (4,0), (3,0), (2,0), (5,0), (4,0), (18,0), (13,0), (4,0), (6,0), (16,0), (3,0), (16,0), (4,0), (23,0), (20,0), (16,0), (8,0), (12,0), (8,0), (13,0), (7,0), (8,0), (5,0), (5,0), (2,0), (12,0), (13,0), (5,0), (8,0), (7,0), (6,0), (8,0), (7,0), (8,0), (17,0), (5,0), (0,2), (5,0), (6,0), (2,0), (18,0), (16,0), (4,0), (4,0), (7,0), (8,0), (5,0), (4,0), (2,0), (13,0), (5,0), (4,0), (9,0), (7,0), (6,0), (4,0), (6,0), (14,0), (15,0), (13,0), (16,0), (9,0), (7,0), (6,0), (21,0), (14,0), (8,0), (5,0), (8,0), (5,0), (8,0), (2,0), (10,0), (2,0), (13,0), (5,0), (5,0), (6,0), (9,0), (6,0), (2,0), (5,0), (17,0), (12,0), (6,0), (13,0), (14,0), (9,0), (2,0), (7,0), (3,0), (4,0), (12,0), (5,0), (5,0), (2,0), (4,0), (10,0), (6,0), (4,0), (7,0), (4,0), (10,0), (3,0), (14,0), (8,0), (5,0), (18,0), (21,0), (6,0), (4,0), (7,0), (7,0), (14,0), (8,0), (7,0), (10,0), (5,0), (7,0), (2,0), (5,0), (20,0), (2,0), (9,0), (5,0), (6,0), (9,0), (7,0), (6,0), (8,0), (5,0), (24,0), (2,0), (8,0), (0,2), (5,0), (6,0), (4,0), (13,0), (15,0), (4,0), (5,0), (8,0), (2,0), (4,0), (7,0), (18,0), (5,0), (4,0), (6,0), (4,0), (6,0), (14,0), (13,0), (15,0), (10,0), (9,0), (7,0), (8,0), (18,0), (13,0), (13,0), (9,0), (14,0), (8,0), (5,0), (8,0), (5,0), (13,0), (2,0), (19,0), (7,0), (14,0), (3,0), (13,0), (6,0), (5,0), (5,0), (2,0), (2,0), (3,0), (5,0), (5,0), (6,0), (18,0), (4,0), (3,0), (4,0), (5,0), (4,0), (0,2), (8,0), (5,0), (4,0), (17,0), (18,0), (21,0), (5,0), (7,0), (20,0), (5,0), (15,0), (2,0), (9,0), (7,0), (8,0), (5,0), (25,0), (6,0), (13,0), (3,0), (5,0), (7,0), (5,0), (17,0), (10,0), (2,0), (10,0), (5,0), (5,0), (16,0), (6,0), (6,0), (2,0), (5,0), (13,0), (2,0), (6,0), (15,0), (20,0), (17,0), (2,0), (18,0), (4,0), (4,0), (8,0), (8,0), (5,0), (4,0), (17,0), (8,0), (20,0), (4,0), (7,0), (16,0), (13,0), (4,0), (14,0), (5,0), (17,0), (2,0), (9,0), (7,0), (8,0), (14,0), (21,0), (9,0), (7,0), (3,0), (5,0), (8,0), (5,0), (20,0), (2,0), (4,0), (22,0), (5,0), (3,0), (16,0), (6,0), (10,0), (20,0), (3,0), (8,0), (2,0), (21,0), (5,0), (0,2), (2,0), (13,0), (7,0), (9,0), (3,0), (4,0), (5,0), (7,0), (8,0), (4,0), (7,0), (18,0), (5,0), (4,0), (6,0), (21,0), (4,0), (0,2), (5,0), (3,0), (2,0), (25,0), (0,13), (6,0), (9,0), (4,0), (15,0), (5,0), (7,0), (2,0), (5,0), (5,0), (7,0), (13,0), (5,0), (14,0), (9,0), (2,0), (10,0), (6,0), (7,0), (8,0), (5,0), (6,0), (2,0), (21,0), (8,0), (26,0), (6,0), (15,0), (4,0), (4,0), (15,0), (5,0), (4,0), (7,0), (18,0), (5,0), (4,0), (0,2), (8,0), (5,0), (13,0), (15,0), (4,0), (26,0), (5,0), (17,0), (2,0), (13,0), (15,0), (14,0), (18,0), (0,127)] (by decide)

private lemma h_29_12 : KRProp 29 12 :=
  checkKR_sound 29 12 [(3,2), (5,1), (7,1), (13,1), (17,1), (19,1), (23,1)] [(6,0), (3,0), (7,0), (17,0), (3,0), (9,0), (3,0), (7,0), (9,0), (9,0), (5,0), (9,0), (3,0), (7,0), (5,0), (3,0), (6,0), (3,0), (7,0), (7,0), (6,0), (5,0), (5,0), (3,0), (3,0), (24,0), (3,0), (13,0), (3,0), (9,0), (11,0), (7,0), (3,0), (5,0), (6,0), (3,0), (5,0), (5,0), (3,0), (9,0), (3,0), (11,0), (3,0), (3,0), (5,0), (15,0), (5,0), (5,0), (7,0), (19,0), (5,0), (11,0), (3,0), (7,0), (9,0), (3,0), (5,0), (5,0), (16,0), (5,0), (7,0), (5,0), (4,0), (7,0), (3,0), (7,0), (13,0), (3,0), (5,0), (3,0), (5,0), (5,0), (6,0), (7,0), (4,0), (5,0), (3,0), (11,0), (9,0), (3,0), (9,0), (15,0), (5,0), (5,0), (7,0), (5,0), (11,0), (3,0), (8,0), (7,0), (3,0), (19,0), (5,0), (17,0), (5,0), (3,0), (5,0), (7,0), (6,0), (3,0), (5,0), (3,0), (3,0), (4,0), (9,0), (5,0), (5,0), (15,0), (13,0), (11,0), (9,0), (3,0), (7,0), (5,0), (3,0), (5,0), (21,0), (6,0), (5,0), (7,0), (5,0), (8,0), (8,0), (3,0), (7,0), (6,0), (3,0), (5,0), (9,0), (5,0), (7,0), (15,0), (21,0), (5,0), (6,0), (4,0), (17,0), (8,0), (15,0), (8,0), (5,0), (3,0), (5,0), (5,0), (3,0), (16,0), (3,0), (8,0), (5,0), (7,0), (3,0), (5,0), (5,0), (3,0), (5,0), (25,0), (3,0), (13,0), (15,0), (5,0), (7,0), (9,0), (3,0), (5,0), (0,3), (3,0), (5,0), (5,0), (3,0), (5,0), (6,0), (9,0), (7,0), (3,0), (13,0), (5,0), (5,0), (3,0), (7,0), (7,0), (3,0)] (by decide)

private lemma h_29_13 : KRProp 29 13 :=
  checkKR_sound 29 13 [(2,4), (3,2), (5,1), (7,1), (17,1), (19,1), (23,1)] [(5,0), (4,0), (11,0), (3,0), (3,0), (2,0), (8,0), (24,0), (9,0), (5,0), (7,0), (10,0), (4,0), (11,0), (5,0), (9,0), (6,0), (6,0), (5,0), (5,0), (7,0), (7,0), (7,0), (6,0), (4,0), (5,0), (2,0), (8,0), (5,0), (6,0), (8,0), (16,0), (6,0), (25,0), (8,0), (9,0), (7,0), (18,0), (6,0), (7,0), (8,0), (9,0), (5,0), (5,0), (5,0), (7,0), (7,0), (4,0), (5,0), (4,0), (4,0), (4,0), (7,0), (4,0), (4,0), (8,0), (3,0), (3,0), (5,0), (8,0), (23,0), (7,0), (5,0), (10,0), (5,0), (7,0), (16,0), (19,0), (4,0), (8,0), (6,0), (3,0), (11,0), (6,0), (5,0), (6,0), (10,0), (7,0), (7,0), (6,0), (19,0), (4,0), (4,0), (5,0), (6,0), (6,0), (8,0), (3,0), (6,0), (12,0), (25,0), (7,0), (9,0), (5,0), (8,0), (10,0), (7,0), (9,0), (0,11), (4,0), (5,0), (7,0), (11,0), (9,0), (10,0), (4,0), (10,0), (7,0), (6,0), (19,0), (12,0), (4,0), (5,0), (5,0), (8,0), (11,0), (8,0), (3,0), (23,0), (10,0), (7,0), (7,0), (8,0), (4,0), (4,0), (8,0), (3,0), (10,0), (7,0), (6,0), (5,0), (6,0), (14,0), (5,0), (0,2), (7,0), (4,0), (6,0), (16,0), (6,0), (4,0), (20,0), (7,0), (6,0), (6,0), (12,0), (5,0), (6,0), (5,0), (8,0), (10,0), (7,0), (0,227), (10,0), (20,0), (4,0), (8,0), (16,0), (6,0), (8,0), (15,0), (5,0), (4,0), (5,0), (8,0), (3,0), (7,0), (16,0), (4,0), (11,0), (4,0), (5,0), (7,0), (7,0), (9,0), (2,0), (18,0), (5,0), (9,0), (0,2), (7,0), (4,0), (7,0), (8,0), (7,0), (19,0), (4,0), (11,0), (5,0), (17,0), (3,0), (11,0), (5,0), (5,0), (4,0), (7,0), (6,0), (6,0), (5,0), (4,0), (10,0), (7,0), (5,0), (4,0), (6,0), (8,0), (5,0), (10,0), (7,0), (7,0), (7,0), (1,2), (4,0), (8,0), (8,0), (3,0), (6,0), (8,0), (8,0), (3,0), (8,0), (6,0), (5,0), (12,0), (11,0), (7,0), (5,0), (4,0), (21,0), (4,0), (15,0), (7,0), (4,0), (16,0), (5,0), (15,0), (8,0), (5,0), (8,0), (3,0), (15,0), (8,0), (10,0), (0,2), (4,0), (5,0), (5,0), (4,0), (7,0), (6,0), (5,0), (3,0), (6,0), (6,0), (7,0), (6,0), (9,0), (5,0), (4,0), (10,0), (7,0), (6,0), (4,0), (6,0), (7,0), (12,0), (5,0), (6,0), (4,0), (7,0), (16,0), (6,0), (10,0), (7,0), (11,0), (9,0), (5,0), (10,0), (3,0), (6,0), (9,0), (5,0), (9,0), (7,0), (7,0), (10,0), (7,0), (5,0), (4,0), (10,0), (4,0), (4,0), (4,0), (8,0), (3,0), (8,0), (3,0), (5,0), (6,0), (8,0), (16,0), (5,0), (5,0), (10,0), (10,0), (7,0), (8,0), (0,7), (6,0), (3,0), (6,0), (11,0), (6,0), (22,0), (6,0), (5,0), (5,0), (7,0), (7,0), (7,0), (6,0), (4,0), (5,0), (14,0), (6,0), (8,0), (8,0), (15,0), (16,0), (6,0), (9,0), (16,0), (8,0), (10,0), (7,0), (10,0), (7,0), (9,0), (2,0), (9,0), (5,0), (9,0), (5,0), (7,0), (19,0), (19,0), (4,0), (7,0), (5,0), (3,0), (6,0), (4,0), (4,0), (3,0), (5,0), (3,0), (8,0), (8,0), (9,0), (5,0), (7,0), (7,0), (5,0), (8,0), (23,0), (4,0), (8,0), (3,0), (2,0), (11,0), (5,0), (5,0), (14,0), (6,0), (4,0), (9,0), (7,0), (4,0), (4,0), (6,0), (4,0), (5,0), (7,0), (6,0), (3,0), (6,0), (5,0), (6,0), (8,0), (7,0), (5,0), (10,0), (7,0), (7,0), (1,3), (8,0), (4,0), (8,0), (8,0), (5,0), (7,0), (5,0), (3,0), (0,2), (4,0), (8,0), (5,0), (6,0), (6,0), (25,0), (4,0), (5,0), (5,0), (2,0), (3,0), (9,0), (5,0), (5,0), (8,0), (7,0), (10,0), (7,0), (4,0), (4,0), (4,0), (16,0), (5,0), (4,0), (6,0), (5,0), (6,0), (8,0), (5,0), (7,0), (7,0), (4,0), (6,0), (16,0), (6,0), (4,0), (7,0), (7,0), (6,0), (6,0), (6,0), (8,0), (9,0), (5,0), (18,0), (8,0), (7,0), (0,12577), (25,0), (0,2), (4,0), (8,0), (8,0), (6,0)] (by decide)

private lemma h_29_14 : KRProp 29 14 :=
  checkKR_sound 29 14 [(2,3), (3,3), (5,2), (17,1), (19,1), (23,1)] [(5,0), (2,0), (5,0), (11,0), (8,0), (4,0), (2,0), (4,0), (17,0), (8,0), (11,0), (5,0), (24,0), (5,0), (4,0), (9,0), (2,0), (8,0), (9,0), (3,0), (13,0), (8,0), (4,0), (10,0), (5,0), (2,0), (4,0), (6,0), (5,0), (8,0), (5,0), (3,0), (10,0), (6,0), (6,0), (13,0), (2,0), (8,0), (2,0), (5,0), (5,0), (6,0), (5,0), (5,0), (17,0), (2,0), (6,0), (4,0), (4,0), (4,0), (6,0), (9,0), (9,0), (2,0), (11,0), (5,0), (4,0), (20,0), (2,0), (5,0), (4,0), (9,0), (17,0), (9,0), (3,0), (6,0), (9,0), (4,0), (2,0), (4,0), (2,0), (10,0), (6,0), (5,0), (8,0), (5,0), (4,0), (5,0), (2,0), (6,0), (7,0), (6,0), (3,0), (2,0), (11,0), (8,0), (5,0), (0,2), (5,0), (10,0), (6,0), (6,0), (8,0), (2,0), (4,0), (16,0), (9,0), (4,0), (5,0), (8,0), (8,0), (9,0), (5,0), (2,0), (4,0), (20,0), (17,0), (9,0), (5,0), (6,0), (9,0), (4,0), (6,0), (6,0), (4,0), (8,0), (2,0), (4,0), (5,0), (24,0), (11,0), (5,0), (7,0), (2,0), (4,0), (19,0), (8,0), (23,0), (3,0), (5,0), (5,0), (2,0), (8,0), (17,0), (5,0), (5,0), (6,0), (2,0), (8,0), (5,0), (3,0), (5,0), (4,0), (3,0), (4,0), (6,0), (11,0), (2,0), (2,0), (8,0), (4,0), (20,0), (5,0), (12,0), (9,0), (4,0), (9,0), (2,0), (4,0), (4,0), (9,0), (4,0), (5,0), (11,0), (8,0), (2,0), (5,0), (2,0), (4,0), (4,0), (7,0), (18,0), (5,0), (8,0), (22,0), (9,0), (7,0), (5,0), (11,0), (8,0), (6,0), (5,0), (5,0), (2,0), (13,0), (5,0), (7,0), (5,0), (5,0), (19,0), (6,0), (4,0), (18,0), (2,0), (4,0), (20,0), (2,0), (5,0), (5,0), (6,0), (11,0), (4,0), (0,2), (2,0), (4,0), (9,0), (9,0), (4,0), (8,0), (17,0), (2,0), (5,0), (9,0), (4,0), (4,0), (0,2), (2,0), (9,0), (5,0), (11,0), (8,0), (4,0), (7,0), (10,0), (6,0), (8,0), (8,0), (2,0), (8,0), (5,0), (3,0), (5,0), (5,0), (7,0), (2,0), (11,0), (8,0), (3,0), (4,0), (9,0), (4,0), (7,0), (9,0), (17,0), (2,0), (4,0), (11,0), (2,0), (4,0), (3,0), (5,0), (9,0), (4,0), (19,0), (6,0), (4,0), (3,0), (2,0), (4,0), (4,0), (2,0), (5,0), (5,0), (10,0), (6,0), (4,0), (8,0), (2,0), (4,0), (3,0), (10,0), (6,0), (10,0), (8,0), (11,0), (8,0), (2,0), (6,0), (5,0), (7,0), (5,0), (5,0), (23,0), (2,0), (11,0), (4,0), (9,0), (4,0), (9,0), (9,0), (6,0), (8,0), (8,0), (5,0), (4,0), (5,0), (2,0), (4,0), (5,0), (24,0), (0,2), (3,0), (9,0), (6,0), (4,0), (8,0), (2,0), (4,0), (9,0), (8,0), (11,0), (5,0), (10,0), (5,0), (4,0), (8,0), (2,0), (9,0), (6,0), (8,0), (6,0), (11,0), (5,0), (2,0), (8,0), (5,0), (22,0), (2,0), (11,0), (5,0), (8,0), (8,0), (5,0), (3,0), (4,0), (9,0), (4,0), (9,0), (4,0), (8,0), (2,0), (5,0), (5,0), (4,0), (7,0), (4,0), (0,2), (2,0), (4,0), (7,0), (4,0), (4,0), (0,2), (17,0), (23,0), (6,0), (11,0), (5,0), (4,0), (0,2), (2,0), (5,0), (4,0), (20,0), (8,0)] (by decide)

private lemma h_29_15 : KRProp 29 15 :=
  checkKR_sound 29 15 [(2,4), (3,2), (5,1), (7,1), (17,1), (19,1), (23,1)] [(3,0), (6,0), (3,0), (5,0), (23,0), (4,0), (3,0), (5,0), (3,0), (3,0), (9,0), (12,0), (6,0), (3,0), (11,0), (19,0), (7,0), (8,0), (3,0), (7,0), (3,0), (6,0), (3,0), (8,0), (6,0), (7,0), (7,0), (5,0), (7,0), (5,0), (5,0), (5,0), (8,0), (7,0), (3,0), (11,0), (6,0), (5,0), (8,0), (9,0), (3,0), (11,0), (9,0), (4,0), (13,0), (9,0), (5,0), (3,0), (3,0), (6,0), (6,0), (6,0), (7,0), (6,0), (6,0), (2,0), (5,0), (5,0), (7,0), (5,0), (18,0), (5,0), (3,0), (12,0), (3,0), (9,0), (3,0), (7,0), (3,0), (5,0), (8,0), (5,0), (4,0), (8,0), (7,0), (8,0), (8,0), (9,0), (3,0), (8,0), (4,0), (6,0), (6,0), (7,0), (8,0), (6,0), (5,0), (5,0), (8,0), (5,0), (0,2), (22,0), (3,0), (7,0), (3,0), (6,0), (5,0), (3,0), (7,0), (6,0), (7,0), (5,0), (3,0), (4,0), (12,0), (3,0), (3,0), (9,0), (3,0), (4,0), (13,0), (6,0), (7,0), (7,0), (5,0), (5,0), (10,0), (5,0), (7,0), (6,0), (9,0), (3,0), (3,0), (6,0), (6,0), (3,0), (5,0), (9,0), (3,0), (8,0), (4,0), (8,0), (16,0), (3,0), (3,0), (17,0), (3,0), (7,0), (3,0), (8,0), (6,0), (22,0), (9,0), (8,0), (8,0), (5,0), (7,0), (5,0), (7,0), (10,0), (5,0), (9,0), (3,0), (0,3), (22,0), (6,0), (10,0), (5,0), (8,0), (9,0), (3,0), (4,0), (6,0), (7,0), (6,0), (5,0), (9,0), (3,0), (21,0), (6,0), (5,0), (7,0), (3,0), (9,0), (5,0), (4,0), (5,0), (7,0), (3,0), (3,0), (3,0), (3,0), (9,0), (3,0), (5,0), (5,0), (6,0), (13,0), (11,0), (22,0), (5,0), (3,0), (7,0), (7,0), (6,0), (9,0), (8,0), (3,0), (7,0), (6,0), (12,0), (9,0), (7,0), (6,0), (8,0), (21,0), (5,0), (16,0), (5,0), (9,0), (3,0), (3,0), (6,0), (3,0), (10,0), (5,0), (7,0), (10,0), (10,0), (5,0), (10,0), (5,0), (7,0), (6,0), (12,0), (4,0), (3,0), (6,0), (6,0), (6,0), (3,0), (4,0), (6,0), (2,0), (5,0), (5,0), (19,0), (5,0), (3,0), (5,0), (3,0), (3,0), (3,0), (6,0), (5,0), (7,0), (12,0), (6,0), (4,0), (8,0), (7,0), (5,0), (7,0), (8,0), (9,0), (8,0), (3,0), (7,0), (6,0), (12,0), (8,0), (3,0), (6,0), (5,0), (9,0), (3,0), (4,0), (5,0), (6,0), (5,0), (3,0), (8,0), (3,0), (9,0), (0,3), (11,0), (7,0), (7,0), (5,0), (8,0), (7,0), (7,0), (11,0), (9,0), (9,0), (3,0), (9,0), (3,0), (3,0), (4,0), (6,0), (6,0), (6,0), (4,0), (5,0), (10,0), (5,0), (5,0), (12,0), (10,0), (0,3), (3,0), (7,0), (5,0), (5,0), (3,0), (3,0), (9,0), (8,0), (5,0), (8,0), (4,0), (8,0), (9,0), (8,0), (3,0), (7,0), (3,0), (9,0), (3,0), (8,0), (6,0), (7,0), (10,0), (5,0), (10,0), (5,0), (5,0), (5,0), (5,0), (0,3), (3,0), (10,0), (24,0), (9,0), (10,0), (9,0), (3,0), (18,0), (11,0), (7,0), (4,0), (9,0), (9,0), (3,0), (9,0), (3,0), (9,0), (0,2), (5,0), (7,0), (6,0), (6,0), (2,0), (10,0), (5,0), (23,0), (5,0), (11,0), (5,0), (3,0), (9,0), (3,0), (3,0), (5,0), (6,0), (3,0), (5,0), (22,0), (7,0), (7,0), (7,0), (25,0), (8,0), (9,0), (3,0), (3,0), (6,0), (6,0), (8,0), (6,0), (7,0), (9,0), (5,0), (5,0), (5,0), (7,0), (5,0), (10,0), (12,0), (3,0), (8,0), (3,0), (6,0), (3,0), (10,0), (6,0), (10,0), (10,0), (7,0), (2,0), (3,0), (5,0), (18,0), (6,0), (3,0), (9,0), (3,0), (9,0), (9,0), (3,0), (7,0), (7,0), (10,0), (5,0), (11,0), (5,0), (7,0), (10,0), (5,0), (3,0), (3,0), (5,0), (6,0), (6,0), (5,0), (8,0), (6,0), (8,0), (7,0), (7,0), (10,0), (3,0), (3,0), (17,0), (3,0), (8,0), (3,0), (6,0), (6,0), (9,0), (9,0), (8,0), (8,0), (5,0), (8,0), (5,0), (7,0), (7,0), (10,0), (9,0), (3,0), (8,0), (6,0), (5,0), (7,0), (5,0), (8,0)] (by decide)

private lemma h_29_16 : KRProp 29 16 :=
  checkKR_sound 29 16 [(3,2), (5,1), (7,1), (13,1), (17,1), (19,1), (23,1)] [(12,0), (7,0), (5,0), (6,0), (7,0), (3,0), (9,0), (9,0), (3,0), (6,0), (3,0), (10,0), (3,0), (3,0), (0,199), (3,0), (10,0), (7,0), (3,0), (19,0), (6,0), (2,0), (7,0), (5,0), (7,0), (13,0), (7,0), (5,0), (3,0), (3,0), (3,0), (3,0), (21,0), (3,0), (5,0), (3,0), (3,0), (13,0), (3,0), (4,0), (5,0), (6,0), (9,0), (7,0), (9,0), (4,0), (4,0), (5,0), (21,0), (5,0), (3,0), (13,0), (3,0), (3,0), (11,0), (3,0), (3,0), (3,0), (5,0), (9,0), (3,0), (15,0), (10,0), (5,0), (4,0), (6,0), (4,0), (6,0), (2,0), (7,0), (7,0), (9,0), (10,0), (11,0), (3,0), (4,0), (3,0), (3,0), (9,0), (3,0), (5,0), (3,0), (9,0), (3,0), (3,0), (22,0), (7,0), (7,0), (3,0), (4,0), (7,0), (10,0), (9,0), (7,0), (6,0), (7,0), (10,0), (3,0), (3,0), (3,0), (3,0), (13,0), (3,0), (8,0), (3,0), (7,0), (3,0), (3,0), (17,0), (6,0), (10,0), (4,0), (5,0), (8,0), (6,0), (9,0), (7,0), (10,0), (11,0), (6,0), (10,0), (3,0), (5,0), (3,0), (3,0), (3,0), (3,0), (3,0), (3,0), (7,0), (2,0), (3,0), (10,0), (5,0), (10,0), (8,0), (3,0), (12,0), (4,0), (5,0), (9,0), (7,0), (6,0), (13,0), (7,0), (5,0), (3,0), (3,0), (3,0), (3,0), (7,0), (3,0), (0,5), (3,0), (3,0), (13,0), (3,0), (21,0), (4,0), (9,0), (5,0), (7,0), (7,0), (9,0), (4,0), (7,0), (9,0), (8,0), (7,0), (3,0), (3,0), (5,0), (5,0), (3,0), (3,0), (3,0), (4,0), (3,0), (2,0), (21,0), (3,0)] (by decide)

private lemma h_29_17 : KRProp 29 17 :=
  checkKR_sound 29 17 [(2,2), (3,3), (5,1), (7,1), (13,1), (19,1), (23,1)] [(8,0), (8,0), (13,0), (3,0), (8,0), (13,0), (9,0), (8,0), (12,0), (7,0), (11,0), (5,0), (5,0), (11,0), (5,0), (5,0), (8,0), (7,0), (10,0), (9,0), (7,0), (3,0), (7,0), (5,0), (3,0), (26,0), (7,0), (10,0), (5,0), (12,0), (8,0), (4,0), (14,0), (11,0), (5,0), (6,0), (8,0), (4,0), (4,0), (5,0), (8,0), (12,0), (4,0), (4,0), (2,0), (7,0), (11,0), (8,0), (4,0), (5,0), (8,0), (7,0), (9,0), (4,0), (3,0), (4,0), (4,0), (11,0), (5,0), (8,0), (4,0), (8,0), (10,0), (7,0), (4,0), (10,0), (4,0), (3,0), (0,2), (14,0), (11,0), (26,0), (7,0), (18,0), (12,0), (7,0), (20,0), (3,0), (10,0), (5,0), (5,0), (5,0), (6,0), (3,0), (8,0), (9,0), (9,0), (5,0), (3,0), (7,0), (5,0), (22,0), (11,0), (2,0), (7,0), (5,0), (7,0), (20,0), (23,0), (7,0), (4,0), (3,0), (5,0), (5,0), (9,0), (5,0), (10,0), (8,0), (3,0), (8,0), (5,0), (8,0), (6,0), (3,0), (3,0), (22,0), (5,0), (8,0), (6,0), (8,0), (12,0), (10,0), (3,0), (9,0), (4,0), (12,0), (4,0), (2,0), (5,0), (5,0), (4,0), (4,0), (5,0), (8,0), (4,0), (11,0), (6,0), (4,0), (15,0), (2,0), (23,0), (4,0), (2,0), (7,0), (13,0), (10,0), (4,0), (5,0), (4,0), (3,0), (4,0), (5,0), (11,0), (4,0), (0,2), (5,0), (7,0), (4,0), (11,0), (5,0), (10,0), (4,0), (3,0), (7,0), (7,0), (8,0), (20,0), (15,0), (7,0), (14,0), (7,0), (9,0), (25,0), (5,0), (2,0), (14,0), (6,0), (26,0), (8,0), (5,0), (8,0), (5,0), (8,0), (13,0), (7,0), (7,0), (5,0), (7,0), (5,0), (2,0), (7,0), (9,0), (11,0), (5,0), (5,0), (6,0), (10,0), (3,0), (10,0), (3,0), (5,0), (8,0), (8,0), (10,0), (10,0), (8,0), (15,0), (7,0), (3,0), (5,0), (8,0), (7,0), (5,0), (3,0), (0,47), (10,0), (10,0), (7,0), (5,0), (8,0), (4,0), (6,0), (2,0), (5,0), (4,0), (6,0), (5,0), (8,0), (4,0), (11,0), (4,0), (4,0), (3,0), (4,0), (7,0), (8,0), (5,0), (4,0), (5,0), (7,0), (12,0), (15,0), (8,0), (4,0), (4,0), (3,0), (0,2), (4,0), (11,0), (8,0), (8,0), (4,0), (10,0), (5,0), (8,0), (4,0), (3,0), (4,0), (11,0), (7,0), (5,0), (18,0), (0,19), (1,137), (0,2), (7,0), (10,0), (6,0), (8,0), (9,0), (11,0), (5,0), (11,0), (2,0), (7,0), (5,0), (8,0), (4,0), (5,0), (4,0), (12,0), (7,0), (0,2), (2,0), (5,0), (5,0), (8,0), (8,0), (2,0), (7,0), (7,0), (3,0), (4,0), (3,0), (10,0), (5,0), (5,0), (8,0), (5,0), (8,0), (3,0), (10,0), (5,0), (7,0), (3,0), (7,0), (14,0), (7,0), (5,0), (11,0), (5,0), (0,2887), (12,0), (7,0), (10,0), (6,0), (4,0), (5,0), (2,0), (6,0), (2,0), (4,0), (4,0), (11,0), (20,0), (8,0), (4,0), (4,0), (3,0), (4,0), (0,2), (4,0), (5,0), (8,0), (0,71), (23,0), (4,0), (5,0), (8,0), (9,0), (4,0), (3,0), (11,0), (5,0), (9,0), (4,0), (11,0), (5,0), (8,0), (4,0), (11,0), (4,0), (3,0), (4,0), (7,0), (8,0), (5,0), (20,0), (7,0), (7,0), (0,2), (0,59), (9,0)] (by decide)

private lemma h_29_18 : KRProp 29 18 :=
  checkKR_sound 29 18 [(2,1), (3,1), (5,1), (7,1), (11,1), (13,1), (19,1), (23,1)] [(6,0), (6,0), (10,0), (20,0), (3,0), (11,0), (3,0), (7,0), (13,0), (7,0), (6,0), (7,0), (7,0), (2,0), (7,0), (6,0), (3,0), (7,0), (12,0), (6,0), (5,0), (5,0), (13,0), (5,0), (3,0), (9,0), (5,0), (4,0), (5,0), (12,0), (5,0), (2,0), (3,0), (15,0), (5,0), (5,0), (3,0), (5,0), (5,0), (7,0), (7,0), (3,0), (4,0), (5,0), (5,0), (7,0), (5,0), (4,0), (5,0), (12,0), (10,0), (6,0), (6,0), (4,0), (8,0), (3,0), (12,0), (5,0), (10,0), (4,0), (20,0), (7,0), (4,0), (21,0), (8,0), (4,0), (2,0), (8,0), (9,0), (7,0), (7,0), (3,0), (10,0), (5,0), (7,0), (3,0), (15,0), (5,0), (7,0), (7,0), (8,0), (5,0), (13,0), (3,0), (6,0), (5,0), (5,0), (3,0), (8,0), (4,0), (4,0), (5,0), (4,0), (13,0), (5,0), (5,0), (9,0), (5,0), (5,0), (5,0), (6,0), (5,0), (7,0), (5,0), (6,0), (4,0), (5,0), (3,0), (4,0), (5,0), (4,0), (7,0), (0,2), (2,0), (3,0), (3,0), (5,0), (10,0), (6,0), (8,0), (12,0), (11,0), (11,0), (4,0), (8,0), (25,0), (9,0), (0,2), (5,0), (7,0), (7,0), (3,0), (4,0), (2,0), (12,0), (6,0), (5,0), (7,0), (6,0), (7,0), (7,0), (4,0), (3,0), (0,2), (4,0), (5,0), (3,0), (6,0), (5,0), (5,0), (8,0), (9,0), (5,0), (5,0), (4,0), (5,0), (5,0), (8,0), (5,0), (21,0), (5,0), (5,0), (5,0), (5,0), (7,0), (5,0), (3,0), (10,0), (5,0), (4,0), (4,0), (5,0), (5,0), (5,0), (3,0), (0,2), (3,0), (9,0), (12,0), (6,0), (5,0), (13,0), (0,3), (3,0), (4,0), (5,0), (3,0), (4,0), (8,0), (8,0), (3,0), (8,0), (2,0), (4,0), (7,0), (3,0), (7,0), (14,0), (3,0), (8,0), (4,0), (7,0), (6,0), (4,0), (7,0), (23,0), (9,0), (0,2), (7,0), (5,0), (5,0), (0,2), (5,0), (13,0), (5,0), (5,0), (5,0), (2,0), (3,0), (6,0), (5,0), (0,2), (8,0), (9,0), (5,0), (7,0), (3,0), (7,0), (5,0), (5,0), (3,0), (8,0), (5,0), (4,0), (5,0), (6,0), (7,0), (2,0), (5,0), (14,0)] (by decide)

private lemma h_29_19 : KRProp 29 19 :=
  checkKR_sound 29 19 [(2,2), (3,1), (5,2), (7,1), (11,1), (13,1), (23,1)] [(5,0), (4,0), (11,0), (3,0), (9,0), (4,0), (4,0), (5,0), (5,0), (20,0), (9,0), (5,0), (4,0), (5,0), (4,0), (11,0), (5,0), (9,0), (9,0), (4,0), (7,0), (5,0), (0,2), (8,0), (4,0), (4,0), (5,0), (3,0), (4,0), (4,0), (7,0), (2,0), (5,0), (4,0), (4,0), (3,0), (4,0), (8,0), (5,0), (5,0), (8,0), (7,0), (5,0), (4,0), (5,0), (3,0), (14,0), (4,0), (7,0), (8,0), (5,0), (5,0), (4,0), (24,0), (3,0), (6,0), (6,0), (6,0), (7,0), (14,0), (6,0), (6,0), (4,0), (4,0), (4,0), (6,0), (4,0), (3,0), (6,0), (4,0), (6,0), (6,0), (5,0), (5,0), (6,0), (5,0), (7,0), (6,0), (6,0), (5,0), (4,0), (5,0), (4,0), (6,0), (5,0), (3,0), (6,0), (4,0), (7,0), (6,0), (6,0), (7,0), (10,0), (6,0), (6,0), (6,0), (8,0), (6,0), (8,0), (4,0), (7,0), (6,0), (6,0), (4,0), (4,0), (11,0), (4,0), (5,0), (5,0), (5,0), (6,0), (8,0), (7,0), (6,0), (5,0), (6,0), (4,0), (4,0), (7,0), (8,0), (5,0), (5,0), (4,0), (9,0), (4,0), (9,0), (7,0), (4,0), (4,0), (8,0), (6,0), (4,0), (3,0), (0,2), (4,0), (7,0), (14,0), (9,0), (2,0), (4,0), (4,0), (4,0), (8,0), (5,0), (5,0), (12,0), (5,0), (4,0), (3,0), (5,0), (7,0), (4,0), (4,0), (7,0), (4,0), (5,0), (5,0), (4,0), (7,0), (4,0), (6,0), (5,0), (7,0), (8,0), (4,0), (7,0), (5,0), (4,0), (4,0), (4,0), (4,0), (4,0), (9,0), (8,0), (3,0), (4,0), (4,0), (4,0), (6,0), (5,0), (3,0), (7,0), (5,0), (7,0), (8,0), (5,0), (4,0), (4,0), (5,0), (4,0), (12,0), (5,0), (9,0), (5,0), (4,0), (7,0), (5,0), (6,0), (8,0), (6,0), (5,0), (6,0), (6,0), (5,0), (6,0), (9,0), (4,0), (4,0), (4,0), (3,0), (14,0), (4,0), (6,0), (4,0), (6,0), (5,0), (5,0), (5,0), (6,0), (7,0), (6,0), (5,0), (3,0), (6,0), (4,0), (7,0), (14,0), (5,0), (5,0), (4,0), (15,0), (4,0), (6,0), (6,0), (6,0), (6,0), (6,0), (6,0), (8,0), (6,0), (6,0), (4,0), (11,0), (4,0), (6,0), (4,0), (3,0), (6,0), (4,0), (6,0), (6,0), (5,0), (6,0), (5,0), (5,0), (7,0), (6,0), (6,0), (5,0), (4,0), (4,0), (4,0), (6,0), (5,0), (3,0), (12,0), (4,0), (7,0)] (by decide)

private lemma h_29_20 : KRProp 29 20 :=
  checkKR_sound 29 20 [(3,3), (5,1), (7,1), (11,1), (13,1), (23,1)] [(2,0), (5,0), (7,0), (6,0), (21,0), (5,0), (3,0), (5,0), (5,0), (5,0), (2,0), (3,0), (5,0), (5,0), (5,0), (9,0), (9,0), (6,0), (6,0), (5,0), (5,0), (5,0), (5,0), (17,0), (9,0), (7,0), (15,0), (5,0), (5,0), (5,0), (4,0), (7,0), (6,0), (13,0), (3,0), (5,0), (5,0), (5,0), (7,0), (5,0), (5,0), (9,0), (7,0), (5,0), (5,0), (5,0), (6,0), (5,0), (6,0), (7,0), (5,0), (5,0), (5,0), (5,0), (5,0), (11,0), (4,0), (7,0), (5,0), (5,0), (5,0), (9,0), (17,0), (6,0), (11,0), (4,0), (5,0), (5,0), (5,0), (7,0), (9,0), (8,0), (5,0), (6,0), (5,0), (2,0), (5,0), (3,0), (8,0), (6,0), (9,0), (9,0), (5,0), (5,0), (5,0), (6,0), (5,0), (2,0), (7,0), (7,0), (5,0), (5,0), (2,0), (7,0), (6,0), (13,0), (7,0), (7,0), (5,0), (5,0), (5,0), (7,0), (7,0), (4,0), (7,0), (5,0), (5,0), (5,0), (5,0), (7,0), (6,0), (7,0), (9,0), (3,0), (5,0), (5,0), (5,0)] (by decide)

private lemma h_29_21 : KRProp 29 21 :=
  checkKR_sound 29 21 [(2,3), (3,2), (5,1), (11,1), (13,1), (23,1)] [(7,0), (3,0), (5,0), (7,0), (6,0), (15,0), (3,0), (3,0), (12,0), (3,0), (7,0), (8,0), (3,0), (3,0), (6,0), (5,0), (6,0), (3,0), (10,0), (5,0), (17,0), (7,0), (5,0), (6,0), (6,0), (6,0), (9,0), (3,0), (6,0), (3,0), (6,0), (5,0), (8,0), (7,0), (8,0), (6,0), (9,0), (4,0), (10,0), (3,0), (8,0), (5,0), (16,0), (7,0), (8,0), (8,0), (6,0), (15,0), (3,0), (6,0), (6,0), (3,0), (8,0), (11,0), (8,0), (5,0), (4,0), (5,0), (6,0), (8,0), (8,0), (9,0), (6,0), (3,0), (3,0), (5,0), (8,0), (10,0), (8,0), (8,0), (6,0), (6,0), (12,0), (3,0), (6,0), (3,0), (8,0), (9,0), (3,0), (10,0), (2,0), (6,0), (6,0), (3,0), (9,0), (4,0), (3,0), (9,0), (5,0), (17,0), (6,0), (5,0), (13,0), (3,0), (6,0), (15,0), (6,0), (6,0), (3,0), (3,0), (5,0), (8,0), (5,0), (4,0), (7,0), (10,0), (6,0), (3,0), (3,0), (9,0), (3,0), (6,0), (5,0), (7,0), (5,0), (4,0), (5,0), (6,0), (9,0), (6,0), (10,0), (3,0), (3,0), (10,0), (3,0), (7,0), (8,0), (11,0), (5,0), (6,0), (7,0), (8,0), (5,0), (3,0), (3,0), (8,0), (3,0), (8,0), (7,0), (2,0), (9,0), (6,0), (3,0), (6,0), (5,0), (6,0), (3,0), (11,0), (8,0), (8,0), (8,0), (5,0), (4,0), (4,0), (8,0), (8,0), (5,0), (5,0), (3,0), (12,0), (5,0), (10,0), (8,0), (8,0), (8,0), (6,0), (13,0), (3,0), (6,0), (6,0), (3,0), (9,0), (11,0)] (by decide)

private lemma h_29_22 : KRProp 29 22 :=
  checkKR_sound 29 22 [(2,2), (3,2), (5,1), (7,1), (13,1), (23,1)] [(10,0), (10,0), (7,0), (4,0), (14,0), (13,0), (5,0), (8,0), (4,0), (10,0), (10,0), (17,0), (12,0), (11,0), (7,0), (7,0), (7,0), (5,0), (7,0), (6,0), (9,0), (9,0), (16,0), (10,0), (11,0), (4,0), (4,0), (21,0), (9,0), (2,0), (7,0), (16,0), (7,0), (7,0), (9,0), (9,0), (6,0), (8,0), (8,0), (8,0), (9,0), (10,0), (8,0), (4,0), (8,0), (5,0), (8,0), (8,0), (7,0), (0,2), (7,0), (7,0), (9,0), (7,0), (6,0), (2,0), (7,0), (7,0), (7,0), (5,0), (13,0), (4,0), (3,0), (23,0), (6,0), (4,0), (7,0), (0,2), (7,0), (12,0), (4,0), (11,0), (10,0), (8,0), (4,0), (8,0), (7,0), (8,0), (4,0), (13,0), (3,0), (2,0), (17,0), (7,0), (4,0), (12,0), (7,0), (7,0), (13,0), (8,0), (4,0), (11,0), (7,0), (7,0), (9,0), (4,0), (10,0), (9,0), (9,0), (2,0), (3,0), (7,0), (7,0), (14,0), (7,0), (10,0), (12,0), (9,0), (6,0), (8,0), (8,0), (4,0), (10,0), (15,0), (8,0), (4,0), (9,0), (18,0), (6,0), (7,0), (7,0), (17,0), (7,0), (9,0), (7,0)] (by decide)

private lemma h_29_23 : KRProp 29 23 :=
  checkKR_sound 29 23 [(2,3), (3,3), (5,1), (7,1), (13,1)] [(9,0), (5,0), (5,0), (5,0), (7,0), (10,0), (9,0), (13,0), (7,0), (5,0), (5,0), (5,0), (5,0), (14,0), (5,0), (5,0), (11,0), (7,0), (6,0), (2,0), (5,0), (2,0), (5,0), (11,0), (5,0), (2,0), (5,0), (3,0), (9,0), (12,0), (7,0), (9,0), (7,0), (2,0), (2,0), (8,0), (2,0), (2,0), (5,0), (5,0), (8,0), (2,0), (5,0), (13,0), (5,0), (10,0), (9,0), (10,0), (5,0), (11,0), (6,0), (14,0), (5,0), (5,0), (5,0), (10,0), (5,0), (6,0), (5,0), (18,0), (9,0), (3,0), (10,0), (8,0), (13,0), (5,0), (8,0), (13,0), (5,0), (5,0), (13,0), (10,0), (5,0), (7,0), (7,0), (7,0), (9,0), (4,0), (3,0), (2,0), (10,0), (2,0), (9,0), (2,0), (5,0), (9,0), (5,0), (2,0), (5,0), (5,0), (7,0), (6,0), (9,0), (9,0), (10,0), (2,0), (2,0), (7,0), (2,0), (2,0), (5,0), (5,0), (0,167), (2,0), (5,0), (0,11), (10,0)] (by decide)

private lemma h_29_24 : KRProp 29 24 :=
  checkKR_sound 29 24 [(3,2), (5,2), (7,1), (13,1)] [(3,0), (3,0), (4,0), (3,0), (4,0), (3,0), (3,0), (3,0), (3,0), (3,0), (3,0), (7,0), (5,0), (9,0), (9,0), (11,0), (3,0), (9,0), (8,0), (3,0), (3,0), (7,0), (3,0), (3,0), (10,0), (3,0), (3,0)] (by decide)

private lemma h_29_25 : KRProp 29 25 :=
  checkKR_sound 29 25 [(2,2), (3,2), (7,1), (13,1)] [(5,0), (8,0), (4,0), (7,0), (4,0), (7,0), (12,0), (6,0), (7,0), (4,0), (8,0), (7,0), (7,0), (4,0), (11,0), (6,0), (4,0), (4,0), (4,0), (11,0), (7,0), (4,0)] (by decide)

private lemma h_29_26 : KRProp 29 26 :=
  checkKR_sound 29 26 [(2,1), (3,3), (7,1)] [(8,0), (2,0), (5,0), (5,0), (5,0), (8,0)] (by decide)

private lemma h_29_27 : KRProp 29 27 :=
  checkKR_sound 29 27 [(2,2), (7,1)] [] (by decide)

private lemma h_29_28 : KRProp 29 28 :=
  checkKR_sound 29 28 [] [] (by decide)

private lemma h_30_0 : KRProp 30 0 :=
  checkKR_sound 30 0 [] [] (by decide)

private lemma h_30_1 : KRProp 30 1 :=
  checkKR_sound 30 1 [(29,1)] [] (by decide)

private lemma h_30_2 : KRProp 30 2 :=
  checkKR_sound 30 2 [(2,1), (7,1), (29,1)] [(6,0), (8,0), (14,0)] (by decide)

private lemma h_30_3 : KRProp 30 3 :=
  checkKR_sound 30 3 [(2,1), (3,2), (7,1), (29,1)] [(9,0), (7,0), (10,0), (15,0), (9,0), (9,0), (13,0), (11,0), (9,0), (15,0), (8,0), (15,0), (13,0), (7,0)] (by decide)

private lemma h_30_4 : KRProp 30 4 :=
  checkKR_sound 30 4 [(3,2), (7,1), (13,1), (29,1)] [(8,0), (22,0), (14,0), (8,0), (10,0), (10,0), (10,0), (22,0), (10,0), (9,0), (6,0), (9,0), (9,0), (19,0), (8,0), (14,0), (9,0)] (by decide)

private lemma h_30_5 : KRProp 30 5 :=
  checkKR_sound 30 5 [(3,2), (5,1), (7,1), (13,1), (29,1)] [(11,0), (9,0), (10,0), (9,0), (1,0), (23,0), (13,0), (8,0), (10,0), (10,0), (9,0), (7,0), (11,0), (11,0), (7,0), (11,0), (8,0), (9,0), (8,0), (14,0), (9,0), (11,0), (10,0), (7,0), (15,0), (14,0), (10,0), (10,0), (10,0), (20,0), (11,0), (7,0), (11,0), (8,0), (15,0), (10,0), (15,0), (17,0), (8,0)] (by decide)

private lemma h_30_6 : KRProp 30 6 :=
  checkKR_sound 30 6 [(2,2), (3,2), (5,1), (7,1), (13,1), (29,1)] [(15,0), (22,0), (8,0), (12,0), (9,0), (11,0), (12,0), (3,0), (10,0), (14,0), (9,0), (11,0), (13,0), (1,0), (10,0), (13,0), (9,0), (2,0), (27,0), (10,0), (12,0), (16,0), (21,0), (12,0), (14,0), (8,0), (10,0), (3,0), (11,0), (9,0), (11,0), (16,0), (3,0), (11,0), (8,0), (10,0), (10,0), (10,0), (18,0), (8,0), (1,0), (14,0), (12,0), (9,0), (18,0), (14,0), (18,0), (12,0), (8,0), (10,0), (14,0), (12,0), (10,0), (1,0), (18,0), (10,0), (9,0), (11,0), (15,0), (10,0), (16,0), (9,0), (9,0), (9,0), (11,0), (15,0), (24,0), (11,0), (10,0), (11,0), (10,0), (12,0), (9,0), (9,0), (11,0), (13,0), (12,0), (16,0), (8,0), (10,0), (18,0), (10,0), (9,0), (15,0), (17,0), (1,107), (11,0), (9,0), (20,0), (11,0), (9,0), (12,0), (11,0), (16,0), (15,0), (16,0), (9,0), (11,0), (12,0), (15,0), (11,0), (8,0), (10,0), (12,0), (12,0), (10,0), (24,0), (9,0), (14,0), (13,0), (16,0), (0,41), (8,0), (15,0), (9,0), (12,0), (21,0), (12,0), (18,0), (18,0), (11,0), (10,0), (9,0), (21,0), (13,0)] (by decide)

private lemma h_30_7 : KRProp 30 7 :=
  checkKR_sound 30 7 [(2,2), (3,2), (5,1), (13,1), (23,1), (29,1)] [(2,0), (23,0), (9,0), (13,0), (10,0), (11,0), (1,0), (17,0), (2,0), (13,0), (8,0), (9,0), (11,0), (4,0), (12,0), (2,0), (12,0), (17,0), (4,0), (12,0), (2,0), (11,0), (19,0), (2,0), (10,0), (16,0), (6,0), (11,0), (2,0), (4,0), (6,0), (4,0), (3,0), (4,0), (1,0), (2,0), (11,0), (15,0), (13,0), (13,0), (11,0), (12,0), (2,0), (3,0), (12,0), (1,0), (12,0), (12,0), (10,0), (2,0), (13,0), (17,0), (13,0), (10,0), (2,0), (5,0), (3,0), (13,0), (22,0), (4,0), (12,0), (8,0), (11,0), (11,0), (2,0), (10,0), (10,0), (12,0), (2,0), (25,0), (12,0), (11,0), (12,0), (17,0), (12,0), (10,0), (13,0), (12,0), (2,0), (16,0), (17,0), (10,0), (12,0), (13,0), (16,0), (2,0), (9,0), (11,0), (13,0), (13,0), (2,0), (25,0), (10,0), (13,0), (2,0), (10,0), (12,0), (4,0), (15,0), (2,0), (10,0), (13,0), (11,0), (13,0), (25,0), (19,0), (2,0), (12,0), (4,0), (13,0), (10,0), (13,0), (11,0), (2,0), (13,0), (17,0), (13,0), (10,0), (16,0), (12,0), (2,0), (4,0), (15,0), (13,0), (12,0), (2,0), (25,0), (16,0)] (by decide)

private lemma h_30_8 : KRProp 30 8 :=
  checkKR_sound 30 8 [(3,2), (5,1), (11,1), (13,1), (23,1), (29,1)] [(6,0), (10,0), (3,0), (5,0), (2,0), (10,0), (2,0), (9,0), (5,0), (13,0), (2,0), (6,0), (2,0), (13,0), (3,0), (13,0), (5,0), (6,0), (2,0), (0,7), (5,0), (12,0), (3,0), (13,0), (13,0), (11,0), (3,0), (14,0), (14,0), (3,0), (2,0), (2,0), (14,0), (3,0), (6,0), (2,0), (16,0), (5,0), (13,0), (2,0), (5,0), (12,0), (11,0), (3,0), (12,0), (2,0), (14,0), (3,0), (5,0), (2,0), (14,0), (6,0), (2,0), (18,0), (14,0), (10,0), (2,0), (11,0), (17,0), (12,0), (3,0), (14,0), (13,0), (11,0), (6,0), (2,0), (10,0), (14,0), (13,0), (3,0), (12,0), (6,0), (4,0), (3,0), (11,0), (10,0), (3,0), (17,0), (2,0), (16,0), (3,0), (6,0), (2,0), (12,0), (19,0), (13,0), (2,0)] (by decide)

private lemma h_30_9 : KRProp 30 9 :=
  checkKR_sound 30 9 [(3,1), (5,1), (7,1), (11,1), (13,1), (23,1), (29,1)] [(6,0), (14,0), (19,0), (3,0), (3,0), (15,0), (16,0), (3,0), (4,0), (3,0), (6,0), (1,0), (3,0), (11,0), (15,0), (11,0), (7,0), (3,0), (3,0), (14,0), (15,0), (16,0), (3,0), (2,0), (12,0), (3,0), (6,0), (13,0), (4,0), (2,0), (12,0), (1,0), (14,0), (12,0), (4,0), (3,0), (6,0), (4,0), (7,0), (11,0), (4,0), (3,0), (15,0), (14,0), (13,0), (3,0), (0,3), (3,0), (3,0), (6,0), (15,0), (3,0), (15,0), (15,0), (15,0), (6,0), (3,0), (4,0), (13,0), (17,0), (3,0), (15,0), (3,0), (15,0), (6,0), (3,0), (3,0), (12,0), (15,0), (11,0), (14,0), (3,0), (3,0), (11,0), (13,0), (15,0), (3,0), (21,0), (3,0), (18,0), (4,0), (15,0), (3,0), (19,0), (13,0), (0,3), (3,0), (18,0), (11,0), (15,0), (3,0), (7,0), (15,0), (12,0), (4,0), (4,0), (3,0), (4,0), (6,0), (15,0), (3,0), (16,0), (3,0), (4,0), (3,0), (19,0), (3,0), (11,0), (15,0), (14,0), (15,0), (3,0), (3,0), (0,3), (15,0), (12,0), (3,0), (13,0)] (by decide)

private lemma h_30_10 : KRProp 30 10 :=
  checkKR_sound 30 10 [(2,1), (3,1), (5,1), (7,1), (11,1), (13,1), (23,1), (29,1)] [(13,0), (16,0), (7,0), (4,0), (15,0), (5,0), (12,0), (12,0), (7,0), (4,0), (1,0), (4,0), (19,0), (7,0), (17,0), (8,0), (4,0), (18,0), (5,0), (7,0), (4,0), (1,0), (16,0), (4,0), (2,0), (6,0), (14,0), (13,0), (12,0), (5,0), (1,0), (19,0), (12,0), (7,0), (8,0), (4,0), (4,0), (4,0), (5,0), (15,0), (9,0), (8,0), (16,0), (11,0), (26,0), (8,0), (16,0), (15,0), (3,0), (25,0), (4,0), (0,2), (6,0), (4,0), (7,0), (7,0), (4,0), (4,0), (4,0), (5,0), (15,0), (3,0), (12,0), (13,0), (16,0), (2,0), (6,0), (4,0), (20,0), (16,0), (16,0), (5,0), (2,0), (4,0), (14,0), (7,0), (4,0), (5,0), (1,0), (21,0), (6,0), (12,0), (9,0), (5,0), (6,0), (4,0), (5,0), (19,0), (13,0), (15,0), (20,0), (14,0), (13,0), (4,0), (2,0), (0,2), (12,0), (13,0), (5,0), (4,0), (5,0), (12,0), (4,0), (16,0), (6,0), (7,0), (4,0), (1,0), (21,0), (24,0), (14,0), (16,0), (7,0), (16,0), (7,0), (4,0), (5,0), (9,0), (5,0), (6,0), (14,0), (22,0), (18,0), (7,0), (4,0), (5,0), (22,0), (21,0), (4,0), (5,0), (16,0), (9,0), (7,0), (4,0), (4,0), (5,0), (24,0), (13,0), (17,0), (0,5), (25,0), (7,0), (13,0), (16,0), (15,0), (4,0), (4,0), (5,0), (16,0), (4,0), (12,0), (6,0), (14,0), (18,0), (13,0), (11,0), (7,0), (16,0), (0,2), (15,0), (4,0), (16,0), (19,0), (4,0), (5,0), (4,0), (9,0), (8,0), (8,0), (15,0), (20,0), (21,0), (14,0), (13,0), (0,2), (19,0), (13,0), (4,0), (13,0), (6,0), (15,0), (20,0), (0,2), (4,0), (4,0), (14,0), (14,0), (6,0), (24,0), (4,0), (13,0), (13,0), (4,0), (15,0), (5,0), (18,0), (6,0), (16,0), (5,0), (12,0), (7,0), (4,0), (20,0), (5,0), (4,0), (6,0), (4,0), (24,0), (13,0), (12,0), (5,0), (16,0), (4,0), (5,0), (20,0), (16,0), (16,0), (16,0), (12,0), (14,0), (25,0), (22,0), (15,0), (0,89), (25,0), (4,0), (4,0), (5,0), (22,0), (4,0), (13,0), (6,0), (16,0), (12,0), (13,0), (15,0), (15,0), (16,0), (14,0), (0,307)] (by decide)

private lemma h_30_11 : KRProp 30 11 :=
  checkKR_sound 30 11 [(2,1), (3,1), (5,1), (7,1), (13,1), (19,1), (23,1), (29,1)] [(14,0), (13,0), (8,0), (5,0), (16,0), (6,0), (5,0), (2,0), (17,0), (5,0), (3,0), (15,0), (15,0), (14,0), (13,0), (6,0), (2,0), (20,0), (8,0), (8,0), (7,0), (5,0), (9,0), (5,0), (6,0), (6,0), (1,0), (5,0), (16,0), (4,0), (5,0), (6,0), (5,0), (5,0), (7,0), (15,0), (5,0), (16,0), (14,0), (8,0), (16,0), (15,0), (5,0), (14,0), (17,0), (7,0), (3,0), (13,0), (15,0), (17,0), (16,0), (5,0), (16,0), (4,0), (5,0), (8,0), (8,0), (5,0), (5,0), (5,0), (1,0), (16,0), (4,0), (13,0), (14,0), (8,0), (13,0), (10,0), (6,0), (7,0), (5,0), (6,0), (1,0), (14,0), (16,0), (21,0), (15,0), (14,0), (5,0), (3,0), (8,0), (13,0), (13,0), (15,0), (17,0), (5,0), (5,0), (2,0), (10,0), (9,0), (8,0), (4,0), (20,0), (8,0), (14,0), (6,0), (4,0), (20,0), (5,0), (5,0), (2,0), (17,0), (16,0), (17,0), (5,0), (6,0), (19,0), (13,0), (6,0), (1,0), (5,0), (4,0), (15,0), (19,0), (23,0), (8,0), (5,0), (6,0), (10,0), (6,0), (7,0), (4,0), (23,0), (19,0), (8,0), (5,0), (6,0), (23,0), (22,0), (21,0), (5,0), (5,0), (6,0), (17,0), (5,0), (8,0), (15,0), (15,0), (13,0), (14,0), (12,0), (8,0), (8,0), (1,2), (16,0), (5,0), (17,0), (6,0), (13,0), (5,0), (6,0), (16,0), (8,0), (8,0), (5,0), (1,2), (6,0), (5,0), (7,0), (5,0), (8,0), (26,0), (5,0), (14,0), (8,0), (16,0), (16,0), (20,0), (5,0), (13,0), (15,0), (9,0), (7,0), (21,0), (14,0), (8,0), (14,0), (14,0), (5,0), (14,0), (21,0), (16,0), (16,0), (17,0), (5,0), (5,0), (15,0), (15,0), (7,0), (25,0), (5,0), (14,0), (4,0), (23,0), (13,0), (6,0), (17,0), (5,0), (6,0), (8,0), (17,0), (18,0), (17,0), (13,0), (13,0), (26,0), (8,0), (16,0), (0,67), (8,0), (8,0), (0,13), (5,0), (6,0), (14,0), (8,0), (5,0), (5,0), (21,0), (25,0), (0,13), (4,0), (5,0), (0,17), (8,0), (5,0), (6,0), (21,0), (8,0), (16,0), (16,0), (5,0), (6,0), (1,2), (17,0), (13,0), (15,0), (21,0), (20,0), (8,0), (14,0)] (by decide)

private lemma h_30_12 : KRProp 30 12 :=
  checkKR_sound 30 12 [(3,2), (5,1), (7,1), (13,1), (19,1), (23,1), (29,1)] [(9,0), (10,0), (9,0), (0,17), (8,0), (6,0), (22,0), (2,0), (3,0), (6,0), (6,0), (14,0), (15,0), (3,0), (9,0), (18,0), (6,0), (7,0), (6,0), (7,0), (10,0), (6,0), (5,0), (19,0), (7,0), (6,0), (6,0), (2,0), (3,0), (2,0), (9,0), (2,0), (3,0), (6,0), (8,0), (0,29), (14,0), (10,0), (7,0), (3,0), (6,0), (4,0), (2,0), (3,0), (6,0), (2,0), (10,0), (5,0), (15,0), (7,0), (14,0), (10,0), (6,0), (6,0), (2,0), (14,0), (17,0), (16,0), (19,0), (6,0), (9,0), (5,0), (10,0), (2,0), (3,0), (6,0), (11,0), (2,0), (9,0), (21,0), (14,0), (6,0), (5,0), (4,0), (6,0), (3,0), (9,0), (6,0), (6,0), (16,0), (18,0), (7,0), (22,0), (6,0), (10,0), (22,0), (9,0), (2,0), (6,0), (10,0), (6,0), (5,0), (17,0), (9,0), (6,0), (24,0), (9,0), (17,0), (6,0), (0,19), (2,0), (3,0), (6,0), (16,0), (10,0), (22,0), (6,0), (2,2), (8,0), (6,0), (7,0), (10,0), (6,0), (22,0), (9,0), (9,0), (22,0), (8,0), (6,0), (6,0), (7,0), (2,0), (3,0), (6,0), (6,0), (2,0), (3,0), (14,0), (10,0), (19,0), (6,0), (9,0), (0,17), (2,0), (3,0), (6,0), (18,0), (2,0), (3,0), (6,0), (10,0), (6,0), (18,0), (15,0), (8,0), (6,0), (15,0), (18,0), (6,0), (9,0), (22,0), (6,0), (10,0), (15,0), (18,0), (22,0), (2,2), (4,0), (2,0), (3,0), (18,0), (9,0), (2,0), (6,0), (0,13), (10,0), (5,0), (17,0), (22,0), (6,0), (22,0), (0,7), (17,0), (6,0), (1,7), (6,0), (14,0), (19,0), (18,0), (9,0), (22,0)] (by decide)

private lemma h_30_13 : KRProp 30 13 :=
  checkKR_sound 30 13 [(3,2), (5,1), (7,1), (17,1), (19,1), (23,1), (29,1)] [(10,0), (16,0), (10,0), (4,0), (9,0), (3,0), (4,0), (7,0), (7,0), (3,0), (11,0), (11,0), (7,0), (7,0), (19,0), (3,0), (7,0), (8,0), (11,0), (7,0), (18,0), (1,0), (6,0), (4,0), (8,0), (7,0), (7,0), (17,0), (10,0), (3,0), (4,0), (10,0), (4,0), (16,0), (10,0), (4,0), (6,0), (18,0), (10,0), (4,0), (8,0), (5,0), (3,0), (4,0), (7,0), (3,0), (11,0), (6,0), (16,0), (8,0), (4,0), (15,0), (10,0), (3,0), (4,0), (5,0), (7,0), (6,0), (17,0), (10,0), (4,0), (8,0), (15,0), (3,0), (4,0), (4,0), (12,0), (3,0), (10,0), (22,0), (8,0), (7,0), (6,0), (5,0), (3,0), (4,0), (8,0), (8,0), (1,0), (4,0), (7,0), (10,0), (4,0), (8,0), (11,0), (7,0), (10,0), (3,0), (7,0), (11,0), (7,0), (6,0), (18,0), (10,0), (4,0), (7,0), (10,0), (7,0), (3,0), (4,0), (10,0), (5,0), (3,0), (7,0), (7,0), (7,0), (19,0), (17,0), (23,0), (7,0), (8,0), (8,0), (7,0), (23,0), (10,0), (10,0), (4,0), (9,0), (7,0), (7,0), (8,0), (7,0), (19,0), (3,0), (10,0), (4,0), (12,0), (7,0), (20,0), (22,0), (10,0), (7,0), (6,0), (3,0), (4,0), (23,0), (19,0), (3,0), (4,0), (7,0), (11,0), (7,0), (19,0), (8,0), (9,0), (8,0), (10,0), (4,0), (3,0), (4,0), (7,0), (6,0), (18,0), (15,0), (4,0), (23,0), (10,0), (5,0), (3,0), (4,0), (19,0), (10,0), (3,0), (7,0), (1,13), (23,0), (6,0), (18,0), (23,0), (3,0), (4,0), (11,0), (7,0), (3,0), (4,0), (8,0), (4,0), (23,0), (7,0), (7,0), (8,0)] (by decide)

private lemma h_30_14 : KRProp 30 14 :=
  checkKR_sound 30 14 [(2,3), (3,2), (5,1), (17,1), (19,1), (23,1), (29,1)] [(2,0), (4,0), (5,0), (1,11), (10,0), (2,0), (20,0), (5,0), (6,0), (6,0), (8,0), (8,0), (5,0), (4,0), (6,0), (2,0), (4,0), (5,0), (9,0), (5,0), (5,0), (2,0), (4,0), (6,0), (2,0), (8,0), (2,0), (19,0), (6,0), (4,0), (11,0), (2,0), (4,0), (10,0), (6,0), (9,0), (2,0), (4,0), (10,0), (2,0), (9,0), (4,0), (2,0), (6,0), (4,0), (2,0), (4,0), (20,0), (8,0), (4,0), (5,0), (3,0), (2,0), (4,0), (5,0), (2,0), (2,0), (4,0), (8,0), (2,0), (12,0), (5,0), (4,0), (4,0), (4,0), (28,0), (2,0), (4,0), (5,0), (20,0), (8,0), (6,0), (2,0), (4,0), (9,0), (2,0), (5,0), (5,0), (4,0), (4,0), (2,0), (2,0), (4,0), (4,0), (7,0), (6,0), (5,0), (9,0), (2,0), (4,0), (8,0), (6,0), (11,0), (8,0), (6,0), (4,0), (5,0), (2,0), (4,0), (5,0), (8,0), (6,0), (5,0), (5,0), (9,0), (4,0), (10,0), (16,0), (2,0), (4,0), (2,0), (11,0), (5,0), (5,0), (24,0), (4,0), (9,0), (2,0), (4,0), (5,0), (4,0), (6,0), (5,0), (6,0), (2,0), (4,0), (8,0), (16,0), (10,0), (22,0), (6,0), (4,0), (11,0), (2,0), (4,0), (5,0), (5,0), (6,0), (4,0), (2,0), (4,0), (4,0), (2,0), (20,0), (5,0), (10,0), (6,0), (4,0), (8,0), (2,0), (4,0), (4,0), (10,0), (2,0), (4,0), (5,0), (8,0), (6,0), (5,0), (9,0), (2,0), (4,0), (8,0), (4,0), (6,0), (24,0), (6,0), (2,0), (6,0), (2,0), (4,0), (5,0), (24,0), (5,0), (5,0), (4,0), (10,0), (2,0), (11,0), (5,0), (12,0), (6,0), (4,0), (9,0), (2,0), (4,0), (8,0), (4,0), (19,0), (10,0), (2,0), (4,0), (6,0), (2,0), (8,0), (5,0), (16,0), (5,0), (8,0), (6,0), (11,0), (6,0), (4,0), (20,0), (2,0), (4,0), (4,0), (9,0), (6,0), (5,0), (2,0), (4,0), (11,0), (2,0), (6,0), (5,0), (8,0), (6,0), (4,0), (5,0), (2,0), (4,0), (8,0), (8,0), (9,0), (5,0), (2,0), (4,0), (20,0), (2,0), (9,0), (5,0), (6,0), (6,0), (10,0), (2,0), (4,0), (8,0), (24,0), (11,0), (5,0), (9,0), (2,0), (4,0), (19,0), (2,0), (2,0), (4,0), (8,0), (2,0), (20,0), (5,0), (12,0), (6,0), (4,0), (9,0), (2,0), (4,0), (11,0), (8,0), (19,0), (9,0), (2,0), (4,0), (4,0), (2,0), (18,0), (5,0), (8,0), (6,0), (4,0), (16,0), (2,0), (4,0), (5,0), (6,0), (6,0), (5,0), (0,2), (2,0), (4,0), (9,0), (8,0), (5,0), (9,0), (4,0), (4,0), (0,11), (2,0), (4,0), (5,0), (11,0), (6,0), (5,0), (9,0), (8,0), (6,0), (6,0), (11,0), (2,0), (4,0), (0,467), (5,0), (9,0), (4,0), (20,0), (4,0), (4,0), (2,0), (4,0), (5,0), (10,0), (6,0), (5,0), (8,0), (2,0), (4,0), (5,0), (6,0), (8,0), (8,0), (6,0), (4,0), (5,0), (2,0), (4,0), (5,0), (16,0), (6,0), (5,0), (2,0), (4,0), (9,0), (2,0), (11,0), (5,0), (10,0), (6,0), (4,0), (8,0), (2,0), (4,0), (4,0), (8,0), (2,0), (4,0), (5,0), (4,0), (6,0), (5,0), (0,2), (2,0), (4,0), (11,0), (20,0), (6,0), (8,0), (6,0), (4,0), (0,7457), (2,0), (4,0), (4,0), (20,0), (6,0), (5,0)] (by decide)

private lemma h_30_15 : KRProp 30 15 :=
  checkKR_sound 30 15 [(2,3), (3,2), (5,1), (17,1), (19,1), (23,1), (29,1)] [(3,0), (5,0), (6,0), (2,11), (9,0), (3,0), (0,7), (6,0), (7,0), (12,0), (21,0), (3,0), (6,0), (5,0), (1,0), (3,0), (5,0), (5,0), (4,0), (6,0), (6,0), (3,0), (3,0), (7,0), (3,0), (9,0), (3,0), (20,0), (11,0), (5,0), (7,0), (1,0), (5,0), (3,0), (7,0), (3,0), (3,0), (5,0), (5,0), (3,0), (10,0), (5,0), (3,0), (5,0), (3,0), (3,0), (3,0), (9,0), (9,0), (5,0), (6,0), (4,0), (3,0), (5,0), (6,0), (3,0), (3,0), (5,0), (2,0), (3,0), (13,0), (5,0), (5,0), (5,0), (5,0), (9,0), (3,0), (5,0), (6,0), (3,0), (11,0), (1,0), (3,0), (5,0), (9,0), (3,0), (6,0), (6,0), (5,0), (5,0), (3,0), (3,0), (5,0), (5,0), (5,0), (1,0), (6,0), (9,0), (3,0), (5,0), (9,0), (14,0), (3,0), (9,0), (3,0), (5,0), (6,0), (3,0), (5,0), (6,0), (9,0), (12,0), (1,0), (6,0), (3,0), (5,0), (3,0), (5,0), (3,0), (5,0), (3,0), (12,0), (5,0), (6,0), (4,0), (5,0), (9,0), (3,0), (5,0), (6,0), (5,0), (17,0), (6,0), (7,0), (3,0), (5,0), (9,0), (3,0), (19,0), (3,0), (10,0), (5,0), (9,0), (3,0), (5,0), (4,0), (6,0), (9,0), (5,0), (3,0), (3,0), (5,0), (3,0), (0,7), (6,0), (11,0), (7,0), (5,0), (9,0), (3,0), (5,0), (5,0), (3,0), (3,0), (3,0), (1,0), (9,0), (5,0), (6,0), (2,0), (3,0), (5,0), (5,0), (5,0), (7,0), (3,0), (12,0), (3,0), (7,0), (3,0), (5,0), (6,0), (1,0), (6,0), (6,0), (5,0), (3,0), (3,0), (12,0), (6,0), (5,0), (11,0), (5,0), (9,0), (3,0), (5,0), (9,0), (3,0), (11,0), (3,0), (3,0), (5,0), (7,0), (3,0), (9,0), (6,0), (4,0), (6,0), (5,0), (3,0), (12,0), (3,0), (5,0), (5,0), (3,0), (5,0), (5,0), (10,0), (5,0), (6,0), (3,0), (5,0), (3,0), (3,0), (7,0), (6,0), (9,0), (9,0), (5,0), (6,0), (3,0), (5,0), (9,0), (9,0), (3,0), (5,0), (3,0), (5,0), (9,0), (3,0), (10,0), (5,0), (7,0), (12,0), (9,0), (3,0), (5,0), (3,0), (25,0), (12,0), (6,0), (10,0), (3,0), (5,0), (9,0), (3,0), (3,0), (3,0), (5,0), (3,0), (21,0), (6,0), (13,0), (5,0), (5,0), (9,0), (3,0), (5,0), (12,0), (9,0), (3,0), (4,0), (3,0), (5,0), (5,0), (3,0), (19,0), (6,0), (9,0), (7,0), (5,0), (3,0), (3,0), (3,0), (6,0), (7,0), (12,0), (5,0), (5,0), (3,0), (5,0), (9,0), (3,0), (6,0), (3,0), (5,0), (5,0), (9,0), (3,0), (5,0), (6,0), (12,0), (9,0), (6,0), (10,0), (5,0), (3,0), (7,0), (9,0), (3,0), (5,0), (9,0), (6,0), (10,0), (5,0), (5,0), (5,0), (3,0), (3,0), (3,0), (6,0), (11,0), (7,0), (6,0), (9,0), (3,0), (5,0), (6,0), (5,0), (3,0), (9,0), (3,0), (5,0), (5,0), (3,0), (5,0), (6,0), (25,0), (5,0), (6,0), (3,0), (5,0), (3,0), (3,0), (12,0), (6,0), (25,0), (0,7), (5,0), (9,0), (3,0), (5,0), (5,0), (9,0), (3,0), (5,0), (5,0), (5,0), (8,0), (6,0), (9,0), (3,0), (5,0), (9,0), (24,0), (3,0), (12,0), (3,0), (5,0), (9,0), (3,0), (5,0), (5,0), (21,0), (9,0), (6,0)] (by decide)

private lemma h_30_16 : KRProp 30 16 :=
  checkKR_sound 30 16 [(3,2), (5,1), (7,1), (17,1), (19,1), (23,1), (29,1)] [(6,0), (6,0), (8,0), (6,0), (12,0), (6,0), (4,0), (4,0), (7,0), (6,0), (11,0), (6,0), (10,0), (2,0), (6,0), (6,0), (4,0), (11,0), (4,0), (6,0), (1,0), (4,0), (9,0), (6,0), (6,0), (10,0), (6,0), (4,0), (6,0), (6,0), (7,0), (4,0), (7,0), (6,0), (4,0), (6,0), (6,0), (1,0), (6,0), (6,0), (10,0), (10,0), (6,0), (7,0), (6,0), (6,0), (6,0), (6,0), (4,0), (6,0), (1,0), (6,0), (19,0), (6,0), (6,0), (8,0), (6,0), (9,0), (6,0), (4,0), (7,0), (6,0), (4,0), (6,0), (5,0), (4,0), (19,0), (6,0), (1,0), (6,0), (4,0), (10,0), (6,0), (8,0), (6,0), (2,0), (3,0), (6,0), (4,0), (4,0), (6,0), (6,0), (7,0), (4,0), (6,0), (9,0), (19,0), (6,0), (6,0), (4,0), (6,0), (4,0), (6,0), (11,0), (7,0), (6,0), (21,0), (6,0), (4,0), (6,0), (4,0), (8,0), (6,0), (10,0), (6,0), (9,0), (6,0), (6,0), (4,0), (10,0), (4,0), (22,0), (10,0), (4,0), (4,0), (4,0), (7,0), (6,0), (6,0), (9,0), (6,0), (4,0), (6,0), (6,0), (19,0), (4,0), (20,0), (4,0), (6,0), (6,0), (6,0), (10,0), (6,0), (6,0), (6,0), (4,0), (4,0), (6,0), (18,0), (6,0), (1,5), (6,0), (4,0), (6,0), (6,0), (22,0), (6,0), (7,0), (6,0), (6,0), (10,0), (6,0), (10,0), (6,0), (6,0), (13,0), (6,0), (6,0), (6,0), (6,0), (4,0), (0,13), (6,0), (10,0), (4,0), (6,0), (9,0), (6,0), (18,0), (6,0), (6,0), (6,0), (6,0), (4,0), (6,0), (22,0), (6,0), (6,0), (10,0), (6,0), (11,0)] (by decide)

private lemma h_30_17 : KRProp 30 17 :=
  checkKR_sound 30 17 [(3,2), (5,1), (7,1), (13,1), (19,1), (23,1), (29,1)] [(2,0), (7,0), (9,0), (7,0), (13,0), (4,0), (7,0), (7,0), (9,0), (4,0), (8,0), (7,0), (24,0), (5,0), (7,0), (8,0), (5,0), (2,0), (5,0), (7,0), (2,0), (5,0), (8,0), (7,0), (7,0), (11,0), (7,0), (3,0), (4,0), (4,0), (2,0), (7,0), (13,0), (7,0), (9,0), (5,0), (5,0), (26,0), (7,0), (7,0), (11,0), (2,0), (7,0), (8,0), (7,0), (7,0), (7,0), (7,0), (5,0), (7,0), (23,0), (5,0), (2,0), (4,0), (7,0), (5,0), (5,0), (3,0), (4,0), (7,0), (5,0), (7,0), (2,0), (22,0), (6,0), (5,0), (2,0), (7,0), (2,0), (1,0), (5,0), (11,0), (7,0), (9,0), (4,0), (7,0), (5,0), (2,0), (1,0), (7,0), (5,0), (7,0), (2,0), (11,0), (7,0), (0,11), (2,0), (7,0), (7,0), (5,0), (2,0), (5,0), (7,0), (12,0), (8,0), (7,0), (11,0), (7,0), (4,0), (7,0), (7,0), (19,0), (4,0), (14,0), (7,0), (7,0), (10,0), (7,0), (13,0), (11,0), (5,0), (2,0), (11,0), (5,0), (5,0), (5,0), (8,0), (7,0), (7,0), (10,0), (7,0), (7,0), (7,0), (4,0), (2,0), (7,0), (0,11), (7,0), (7,0), (7,0), (7,0), (7,0), (7,0), (7,0), (7,0), (5,0), (2,0), (7,0), (22,0), (7,0), (0,47), (7,0), (5,0), (7,0), (7,0), (8,0), (5,0), (2,0), (4,0), (7,0), (5,0), (7,0), (0,19), (7,0), (5,0), (0,41), (7,0), (2,0), (8,0), (7,0), (5,0), (2,0), (7,0), (11,0), (5,0), (7,0), (10,0), (7,0), (19,0), (4,0), (27,0), (5,0), (7,0), (4,0), (7,0), (7,0), (7,0), (0,59), (5,0), (7,0), (8,0)] (by decide)

private lemma h_30_18 : KRProp 30 18 :=
  checkKR_sound 30 18 [(2,1), (3,1), (5,1), (7,1), (13,1), (19,1), (23,1), (29,1)] [(8,0), (2,0), (10,0), (3,0), (9,0), (16,0), (5,0), (6,0), (21,0), (5,0), (9,0), (2,0), (3,0), (6,0), (8,0), (8,0), (6,0), (3,0), (15,0), (15,0), (3,0), (6,0), (6,0), (6,0), (3,0), (12,0), (3,0), (3,0), (6,0), (9,0), (4,0), (16,0), (3,0), (12,0), (6,0), (3,0), (5,0), (5,0), (21,0), (3,0), (3,0), (9,0), (4,0), (3,0), (6,0), (10,0), (10,0), (6,0), (3,0), (27,0), (7,0), (3,0), (8,0), (8,0), (3,0), (6,0), (13,0), (9,0), (8,0), (3,0), (8,0), (8,0), (3,0), (4,0), (6,0), (0,3), (24,0), (3,0), (6,0), (14,0), (3,0), (6,0), (8,0), (3,0), (6,0), (3,0), (4,0), (8,0), (3,0), (6,0), (6,0), (16,0), (3,0), (3,0), (23,0), (12,0), (3,0), (6,0), (3,0), (9,0), (3,0), (3,0), (2,0), (10,0), (3,0), (6,0), (11,0), (3,0), (5,0), (3,0), (8,0), (3,0), (3,0), (6,0), (2,0), (6,0), (6,0), (3,0), (13,0), (8,0), (3,0), (6,0), (16,0), (14,0), (3,0), (3,0), (9,0), (3,0), (3,0), (6,0), (12,0), (6,0), (3,0), (13,0), (8,0), (3,0), (6,0), (4,0), (8,0), (9,0), (3,0), (5,0), (6,0), (3,0), (5,0), (9,0), (15,0), (15,0), (3,0), (0,2), (0,3), (3,0), (6,0), (8,0), (9,0), (12,0), (3,0), (6,0), (8,0), (3,0), (6,0), (6,0), (3,0), (6,0), (3,0), (9,0), (15,0), (3,0), (6,0), (12,0), (6,0), (8,0), (3,0), (9,0), (8,0), (3,0), (6,0), (10,0), (5,0), (9,0), (3,0), (8,0), (8,0), (3,0), (6,0), (8,0), (21,0), (3,0), (6,0), (9,0), (10,0), (3,0), (3,0), (16,0), (12,0), (3,0), (6,0), (0,2), (11,0), (6,0), (3,0), (8,0), (8,0), (3,0), (3,0), (6,0), (8,0), (5,0), (3,0), (14,0), (3,0), (3,0), (6,0), (0,2), (0,3), (6,0), (3,0), (8,0), (9,0), (3,0), (6,0), (9,0), (8,0), (6,0), (3,0), (3,0), (9,0), (3,0), (6,0), (6,0), (0,3), (11,0), (3,0), (23,0), (13,0), (3,0), (6,0), (0,2), (3,0), (21,0), (3,0), (5,0), (6,0), (3,0), (6,0), (0,2), (8,0), (6,0), (3,0), (0,2), (0,3)] (by decide)

private lemma h_30_19 : KRProp 30 19 :=
  checkKR_sound 30 19 [(2,1), (3,1), (5,1), (7,1), (11,1), (13,1), (23,1), (29,1)] [(23,0), (3,0), (11,0), (4,0), (10,0), (11,0), (8,0), (4,0), (4,0), (4,0), (10,0), (1,0), (7,0), (4,0), (7,0), (8,0), (4,0), (5,0), (8,0), (9,0), (6,0), (9,0), (9,0), (6,0), (10,0), (3,0), (4,0), (7,0), (9,0), (9,0), (7,0), (1,0), (16,0), (13,0), (4,0), (4,0), (9,0), (6,0), (4,0), (7,0), (4,0), (10,0), (5,0), (4,0), (6,0), (16,0), (4,0), (7,0), (12,0), (5,0), (4,0), (1,0), (9,0), (4,0), (7,0), (9,0), (10,0), (9,0), (4,0), (9,0), (9,0), (4,0), (5,0), (7,0), (0,313), (4,0), (3,0), (4,0), (7,0), (7,0), (4,0), (15,0), (9,0), (4,0), (4,0), (9,0), (15,0), (11,0), (4,0), (4,0), (16,0), (13,0), (4,0), (17,0), (9,0), (4,0), (7,0), (9,0), (4,0), (7,0), (4,0), (5,0), (9,0), (4,0), (7,0), (7,0), (24,0), (4,0), (7,0), (6,0), (4,0), (9,0), (4,0), (10,0), (14,0), (4,0), (7,0), (10,0), (1,0), (4,0), (4,0), (3,0), (14,0), (9,0), (4,0), (10,0), (4,0), (4,0), (4,0), (9,0), (7,0), (4,0), (11,0), (9,0), (4,0), (7,0), (5,0), (4,0), (4,0), (7,0), (16,0), (4,0), (14,0), (4,0), (10,0), (10,0), (4,0), (7,0), (9,0), (9,0), (7,0), (4,0), (8,0), (10,0), (10,0), (4,0), (6,0), (9,0), (4,0), (6,0), (10,0), (16,0), (16,0), (4,0), (0,173), (0,53), (4,0), (7,0), (9,0), (10,0), (4,0), (7,0), (9,0), (6,0), (11,0), (4,0), (4,0), (10,0), (4,0), (7,0), (13,0), (7,0), (9,0), (4,0), (12,0), (17,0), (4,0), (7,0), (10,0), (11,0), (4,0), (4,0), (9,0), (13,0), (4,0), (7,0), (4,0), (12,0), (7,0), (4,0), (9,0), (9,0), (13,0), (4,0), (4,0), (9,0), (4,0), (4,0), (7,0), (8,0), (7,0), (4,0), (10,0), (0,41), (4,0), (7,0), (0,13), (7,0), (4,0), (4,0), (9,0), (9,0), (6,0), (4,0), (15,0), (4,0), (4,0), (7,0), (0,97), (0,47), (7,0), (4,0), (9,0), (10,0), (11,0), (4,0), (6,0), (0,7), (4,0), (6,0), (10,0), (1,3), (25,0), (4,0), (13,0), (0,653), (4,0), (7,0), (15,0), (11,0)] (by decide)

private lemma h_30_20 : KRProp 30 20 :=
  checkKR_sound 30 20 [(3,1), (5,1), (7,1), (11,1), (13,1), (23,1), (29,1)] [(6,0), (11,0), (2,0), (5,0), (17,0), (5,0), (6,0), (5,0), (6,0), (12,0), (10,0), (11,0), (5,0), (10,0), (6,0), (7,0), (5,0), (10,0), (5,0), (5,0), (6,0), (6,0), (5,0), (6,0), (2,0), (5,0), (8,0), (10,0), (6,0), (5,0), (6,0), (5,0), (5,0), (2,0), (14,0), (5,0), (10,0), (6,0), (5,0), (2,0), (5,0), (5,0), (2,0), (8,0), (6,0), (5,0), (6,0), (5,0), (5,0), (10,0), (11,0), (5,0), (11,0), (5,0), (4,0), (5,0), (2,0), (5,0), (6,0), (8,0), (5,0), (6,0), (5,0), (2,0), (4,0), (11,0), (5,0), (6,0), (8,0), (6,0), (5,0), (14,0), (5,0), (11,0), (6,0), (5,0), (5,0), (10,0), (5,0), (10,0), (12,0), (5,0), (5,0), (5,0), (10,0), (6,0), (5,0), (11,0), (5,0), (10,0), (5,0), (5,0), (8,0), (6,0), (5,0), (5,0), (2,0), (8,0), (6,0), (5,0), (5,0), (0,761), (2,0), (10,0), (8,0), (2,0), (5,0), (6,0), (8,0), (6,0), (12,0), (10,0), (5,0), (11,0), (5,0), (14,0), (5,0), (16,0)] (by decide)

private lemma h_30_21 : KRProp 30 21 :=
  checkKR_sound 30 21 [(3,2), (5,1), (11,1), (13,1), (23,1), (29,1)] [(3,0), (3,0), (3,0), (6,0), (3,0), (3,0), (3,0), (3,0), (11,0), (3,0), (3,0), (6,0), (3,0), (3,0), (6,0), (3,0), (3,0), (3,0), (3,0), (6,0), (3,0), (3,0), (6,0), (3,0), (3,0), (3,0), (3,0), (3,0), (1,0), (3,0), (3,0), (6,0), (3,0), (3,0), (6,0), (3,0), (3,0), (11,0), (3,0), (3,0), (3,0), (3,0), (3,0), (3,0), (3,0), (6,0), (3,0), (3,0), (5,0), (3,0), (3,0), (6,0), (3,0), (3,0), (6,0), (3,0), (3,0), (6,0), (3,0), (3,0), (9,0), (3,0), (3,0), (6,0), (3,0), (3,0), (6,0), (3,0), (3,0), (6,0), (3,0), (3,0), (3,0), (3,0), (3,0), (3,0), (3,0), (3,0), (9,0), (3,0), (3,0), (13,0), (3,0), (3,0), (6,0), (3,0), (3,0)] (by decide)

private lemma h_30_22 : KRProp 30 22 :=
  checkKR_sound 30 22 [(2,2), (3,2), (5,1), (13,1), (23,1), (29,1)] [(14,0), (4,0), (2,0), (7,0), (8,0), (4,0), (7,0), (2,0), (10,0), (4,0), (4,0), (12,0), (6,0), (12,0), (2,0), (10,0), (7,0), (4,0), (8,0), (2,0), (3,0), (9,0), (2,0), (7,0), (4,0), (4,0), (18,0), (2,0), (1,0), (6,0), (7,0), (6,0), (4,0), (4,0), (2,0), (4,0), (19,0), (4,0), (7,0), (2,0), (7,0), (6,0), (7,0), (4,0), (2,0), (16,0), (7,0), (4,0), (2,0), (10,0), (7,0), (4,0), (2,0), (4,0), (10,0), (10,0), (2,0), (12,0), (2,0), (7,0), (4,0), (4,0), (9,0), (2,0), (10,0), (4,0), (10,0), (6,0), (4,0), (5,0), (2,0), (13,0), (7,0), (4,0), (7,0), (4,0), (10,0), (2,0), (4,0), (12,0), (4,0), (17,0), (6,0), (7,0), (2,0), (7,0), (4,0), (4,0), (4,0), (2,0), (10,0), (12,0), (7,0), (2,0), (7,0), (4,0), (4,0), (4,0), (2,0), (10,0), (7,0), (18,0), (7,0), (4,0), (12,0), (2,0), (7,0), (13,0), (4,0), (0,7), (4,0), (7,0), (6,0), (4,0), (12,0), (2,0), (12,0), (12,0), (4,0), (2,0), (7,0), (10,0), (4,0), (4,0), (6,0), (10,0), (12,0), (2,0)] (by decide)

private lemma h_30_23 : KRProp 30 23 :=
  checkKR_sound 30 23 [(2,2), (3,2), (5,1), (7,1), (13,1), (29,1)] [(1,0), (5,0), (3,0), (8,0), (9,0), (5,0), (7,0), (5,0), (13,0), (7,0), (8,0), (15,0), (7,0), (11,0), (0,19), (1,0), (8,0), (9,0), (8,0), (7,0), (8,0), (3,0), (11,0), (5,0), (5,0), (13,0), (10,0), (1,0), (3,0), (11,0), (8,0), (5,0), (9,0), (3,0), (4,0), (10,0), (8,0), (2,0), (8,0), (5,0), (15,0), (5,0), (1,0), (8,0), (16,0), (11,0), (5,0), (8,0), (9,0), (5,0), (2,0), (7,0), (14,0), (9,0), (13,0), (3,0), (8,0), (5,0), (5,0), (10,0), (3,0), (11,0), (5,0), (11,0), (8,0), (5,0), (6,0), (3,0), (14,0), (8,0), (5,0), (8,0), (8,0), (8,0), (8,0), (5,0), (8,0), (8,0), (13,0), (5,0), (8,0), (5,0), (8,0), (5,0), (8,0), (5,0), (8,0), (11,0), (11,0), (8,0), (5,0), (11,0), (3,0), (5,0), (13,0), (5,0), (7,0), (8,0), (8,0), (3,0), (8,0), (5,0), (5,0), (5,0), (3,0), (11,0), (11,0), (1,2), (8,0), (11,0), (8,0), (5,0), (13,0), (13,0), (8,0), (10,0), (8,0), (9,0), (8,0), (5,0), (0,401), (5,0), (19,0), (15,0), (7,0)] (by decide)

private lemma h_30_24 : KRProp 30 24 :=
  checkKR_sound 30 24 [(3,2), (5,1), (7,1), (13,1), (29,1)] [(6,0), (6,0), (3,0), (6,0), (6,0), (4,0), (6,0), (2,0), (6,0), (4,0), (9,0), (6,0), (2,0), (3,0), (6,0), (6,0), (6,0), (6,0), (6,0), (6,0), (6,0), (3,0), (6,0), (6,0), (9,0), (6,0), (6,0), (9,0), (4,0), (6,0), (9,0), (6,0), (4,0), (3,0), (6,0), (6,0), (9,0), (6,0), (6,0)] (by decide)

private lemma h_30_25 : KRProp 30 25 :=
  checkKR_sound 30 25 [(3,2), (7,1), (13,1), (29,1)] [(1,0), (5,0), (7,0), (5,0), (7,0), (3,0), (7,0), (5,0), (4,0), (4,0), (7,0), (10,0), (5,0), (7,0), (4,0), (7,0), (5,0)] (by decide)

private lemma h_30_26 : KRProp 30 26 :=
  checkKR_sound 30 26 [(2,1), (3,2), (7,1), (29,1)] [(6,0), (2,0), (6,0), (2,0), (11,0), (6,0), (2,0), (6,0), (5,0), (6,0), (5,0), (6,0), (11,0), (6,0)] (by decide)

private lemma h_30_27 : KRProp 30 27 :=
  checkKR_sound 30 27 [(2,1), (7,1), (29,1)] [(3,0), (6,0), (3,0)] (by decide)

private lemma h_30_28 : KRProp 30 28 :=
  checkKR_sound 30 28 [(29,1)] [] (by decide)

private lemma h_30_29 : KRProp 30 29 :=
  checkKR_sound 30 29 [] [] (by decide)

private lemma h_31_0 : KRProp 31 0 :=
  checkKR_sound 31 0 [] [] (by decide)

private lemma h_31_1 : KRProp 31 1 :=
  checkKR_sound 31 1 [(2,1), (3,1), (5,1)] [] (by decide)

private lemma h_31_2 : KRProp 31 2 :=
  checkKR_sound 31 2 [(3,1), (5,1), (29,1)] [(4,0), (9,0), (5,0)] (by decide)

private lemma h_31_3 : KRProp 31 3 :=
  checkKR_sound 31 3 [(2,2), (5,1), (7,1), (29,1)] [(8,0), (11,0), (17,0), (7,0), (24,0), (10,0), (5,0), (19,0), (17,0), (7,0), (7,0), (8,0), (8,0), (7,0)] (by decide)

private lemma h_31_4 : KRProp 31 4 :=
  checkKR_sound 31 4 [(3,3), (5,1), (7,1), (29,1)] [(7,0), (9,0), (10,0), (5,0), (0,3), (9,0), (17,0), (9,0), (6,0), (10,0), (12,0), (5,0), (11,0), (9,0), (16,0), (0,3), (7,0), (11,0), (17,0), (9,0), (7,0), (10,0), (9,0)] (by decide)

private lemma h_31_5 : KRProp 31 5 :=
  checkKR_sound 31 5 [(2,1), (3,3), (7,1), (13,1), (29,1)] [(14,0), (2,0), (8,0), (16,0), (12,0), (7,0), (14,0), (8,0), (7,0), (9,0), (11,0), (7,0), (18,0), (7,0), (8,0), (11,0), (14,0), (8,0), (12,0), (2,0), (17,0), (0,2), (9,0), (11,0), (17,0), (13,0), (6,0), (0,2), (7,0), (8,0), (8,0), (12,0), (14,0), (6,0), (7,0), (10,0), (6,0), (11,0), (7,0), (13,0), (11,0), (14,0), (11,0), (4,0), (9,0), (12,0), (9,0), (11,0), (7,0), (18,0), (11,0)] (by decide)

private lemma h_31_6 : KRProp 31 6 :=
  checkKR_sound 31 6 [(3,2), (5,2), (7,1), (13,1), (29,1)] [(9,0), (11,0), (12,0), (15,0), (11,0), (11,0), (15,0), (10,0), (12,0), (15,0), (15,0), (8,0), (5,0), (16,0), (11,0), (19,0), (9,0), (13,0), (7,0), (14,0), (15,0), (11,0), (21,0), (12,0), (3,0), (16,0), (9,0), (12,0), (12,0), (16,0), (13,0), (11,0), (11,0), (18,0), (15,0), (7,0), (9,0), (13,0), (7,0), (9,0), (12,0), (5,0), (21,0), (13,0), (3,0), (12,0), (19,0), (13,0), (11,0), (11,0), (21,0), (19,0), (9,0), (5,0), (13,0), (7,0), (13,0), (0,3), (11,0), (11,0), (17,0), (15,0)] (by decide)

private lemma h_31_7 : KRProp 31 7 :=
  checkKR_sound 31 7 [(2,3), (3,3), (5,2), (13,1), (29,1)] [(3,0), (6,0), (15,0), (0,5), (4,0), (5,0), (11,0), (9,0), (10,0), (13,0), (10,0), (2,0), (6,0), (5,0), (17,0), (12,0), (10,0), (11,0), (6,0), (12,0), (11,0), (12,0), (22,0), (13,0), (8,0), (9,0), (9,0), (10,0), (10,0), (10,0), (13,0), (9,0), (6,0), (16,0), (20,0), (15,0), (4,0), (9,0), (11,0), (15,0), (20,0), (3,0), (11,0), (15,0), (10,0), (6,0), (5,0), (5,0), (3,0), (4,0), (4,0), (20,0), (12,0), (12,0), (10,0), (13,0), (12,0), (17,0), (9,0), (11,0), (10,0), (8,0), (2,0), (11,0), (15,0), (10,0), (12,0), (10,0), (5,0), (16,0), (20,0), (4,0), (10,0), (12,0), (15,0), (13,0), (12,0), (20,0), (12,0), (10,0), (4,0), (6,0), (0,5), (9,0), (13,0), (19,0), (10,0), (13,0), (15,0), (10,0), (16,0), (10,0), (14,0), (21,0), (5,0), (9,0), (10,0), (13,0), (10,0), (10,0), (19,0), (15,0), (22,0), (12,0), (20,0), (12,0), (15,0), (13,0), (5,0), (15,0), (6,0), (5,0), (19,0), (8,0), (4,0), (11,0), (16,0), (10,0), (12,0), (15,0), (0,2), (13,0), (12,0), (10,0), (4,0), (13,0), (15,0), (8,0), (13,0), (10,0), (6,0), (10,0), (20,0), (15,0), (4,0), (16,0), (10,0), (13,0), (9,0), (9,0), (17,0), (12,0), (14,0), (9,0), (18,0), (17,0), (10,0), (4,0), (12,0), (16,0), (13,0), (12,0), (16,0), (12,0), (17,0), (17,0), (0,2), (11,0), (17,0), (9,0), (13,0), (12,0), (10,0), (13,0), (10,0), (0,23), (16,0), (16,0), (12,0), (9,0), (10,0), (12,0)] (by decide)

private lemma h_31_8 : KRProp 31 8 :=
  checkKR_sound 31 8 [(3,3), (5,2), (13,1), (23,1), (29,1)] [(3,0), (13,0), (13,0), (11,0), (3,0), (17,0), (10,0), (4,0), (7,0), (5,0), (13,0), (9,0), (3,0), (11,0), (5,0), (13,0), (5,0), (16,0), (3,0), (3,0), (2,0), (5,0), (11,0), (4,0), (3,0), (5,0), (5,0), (7,0), (4,0), (17,0), (11,0), (11,0), (11,0), (11,0), (2,0), (19,0), (13,0), (17,0), (7,0), (5,0), (0,7), (5,0), (15,0), (11,0), (3,0), (5,0), (6,0), (20,0), (11,0), (3,0), (11,0), (14,0), (11,0), (7,0), (15,0), (5,0), (13,0), (0,17), (3,0), (5,0), (5,0), (9,0), (13,0), (5,0), (6,0), (7,0), (3,0), (13,0), (5,0), (13,0), (18,0), (3,0), (17,0), (5,0), (9,0), (11,0), (15,0), (15,0), (7,0), (5,0), (11,0), (3,0), (18,0), (11,0), (17,0), (11,0)] (by decide)

private lemma h_31_9 : KRProp 31 9 :=
  checkKR_sound 31 9 [(2,1), (3,1), (5,2), (11,1), (13,1), (23,1), (29,1)] [(5,0), (14,0), (4,0), (18,0), (20,0), (4,0), (15,0), (18,0), (15,0), (8,0), (4,0), (6,0), (3,0), (18,0), (15,0), (23,0), (7,0), (6,0), (6,0), (4,0), (4,0), (12,0), (15,0), (5,0), (10,0), (14,0), (7,0), (19,0), (5,0), (4,0), (5,0), (17,0), (4,0), (15,0), (15,0), (0,5), (6,0), (7,0), (4,0), (5,0), (18,0), (15,0), (5,0), (15,0), (4,0), (7,0), (12,0), (15,0), (8,0), (6,0), (20,0), (4,0), (14,0), (12,0), (19,0), (5,0), (10,0), (4,0), (3,0), (7,0), (5,0), (23,0), (4,0), (5,0), (18,0), (4,0), (20,0), (4,0), (12,0), (12,0), (4,0), (7,0), (0,2), (8,0), (20,0), (7,0), (6,0), (4,0), (4,0), (20,0), (0,2), (13,0), (13,0), (6,0), (8,0), (4,0), (4,0), (19,0), (15,0), (20,0), (4,0), (21,0), (4,0), (8,0), (5,0), (10,0), (11,0), (20,0), (7,0), (24,0), (6,0), (4,0), (14,0), (20,0), (7,0), (6,0), (3,0), (15,0), (6,0), (19,0), (14,0), (0,2), (12,0), (4,0), (7,0), (14,0), (22,0), (11,0), (11,0), (18,0), (6,0), (5,0), (17,0), (4,0), (14,0), (16,0), (4,0), (19,0), (14,0), (14,0), (8,0), (20,0), (6,0), (4,0), (4,0), (24,0), (11,0), (19,0), (8,0), (4,0), (6,0), (8,0), (7,0), (6,0), (6,0), (4,0), (4,0), (19,0), (15,0), (20,0), (4,0), (12,0), (4,0), (10,0), (11,0), (12,0), (15,0), (14,0), (7,0), (15,0), (4,0), (4,0), (17,0), (21,0), (12,0), (20,0), (10,0), (22,0), (15,0), (14,0), (14,0), (18,0), (15,0), (4,0), (7,0), (16,0), (0,3)] (by decide)

private lemma h_31_10 : KRProp 31 10 :=
  checkKR_sound 31 10 [(3,2), (5,1), (7,1), (11,1), (13,1), (23,1), (29,1)] [(13,0), (3,0), (12,0), (16,0), (15,0), (7,0), (5,0), (13,0), (19,0), (14,0), (17,0), (7,0), (3,0), (8,0), (13,0), (9,0), (4,0), (12,0), (24,0), (7,0), (20,0), (11,0), (3,0), (15,0), (15,0), (0,5), (16,0), (6,0), (9,0), (3,0), (15,0), (12,0), (4,0), (11,0), (3,0), (19,0), (15,0), (13,0), (0,5), (3,0), (7,0), (5,0), (4,0), (11,0), (6,0), (3,0), (13,0), (5,0), (15,0), (0,5), (13,0), (4,0), (7,0), (17,0), (7,0), (15,0), (11,0), (3,0), (14,0), (7,0), (25,0), (16,0), (4,0), (6,0), (19,0), (13,0), (4,0), (13,0), (3,0), (7,0), (7,0), (2,0), (13,0), (15,0), (5,0), (7,0), (11,0), (21,0), (7,0), (17,0), (3,0), (4,0), (7,0), (9,0), (7,0), (15,0), (12,0), (1,2), (11,0), (13,0), (19,0), (3,0), (24,0), (7,0), (11,0), (13,0), (19,0), (9,0), (4,0), (6,0), (15,0), (7,0), (11,0), (3,0), (4,0), (16,0), (21,0), (7,0), (16,0), (12,0), (7,0), (14,0), (17,0), (9,0), (0,5), (15,0), (7,0), (15,0), (5,0), (0,5), (13,0), (5,0), (13,0), (8,0), (6,0), (17,0), (19,0), (9,0), (7,0), (19,0), (15,0), (7,0), (9,0), (5,0), (16,0), (8,0), (6,0), (20,0), (19,0), (17,0), (7,0), (11,0), (15,0), (7,0), (0,5), (7,0), (7,0), (0,619), (5,0), (13,0), (15,0), (15,0), (7,0), (17,0), (11,0), (13,0), (7,0), (11,0), (13,0), (19,0), (12,0), (7,0), (13,0), (17,0), (15,0), (3,0), (9,0), (7,0), (0,5), (6,0), (7,0), (4,0), (13,0), (15,0), (0,5), (7,0), (7,0), (3,0), (17,0), (16,0), (19,0)] (by decide)

private lemma h_31_11 : KRProp 31 11 :=
  checkKR_sound 31 11 [(2,2), (3,2), (5,2), (7,1), (13,1), (23,1), (29,1)] [(7,0), (8,0), (6,0), (6,0), (5,0), (10,0), (6,0), (5,0), (6,0), (2,0), (5,0), (12,0), (13,0), (13,0), (5,0), (4,0), (2,0), (14,0), (13,0), (15,0), (4,0), (17,0), (8,0), (5,0), (0,2), (14,0), (6,0), (0,2), (6,0), (13,0), (17,0), (14,0), (6,0), (8,0), (5,0), (15,0), (23,0), (2,0), (9,0), (7,0), (13,0), (15,0), (19,0), (10,0), (13,0), (7,0), (14,0), (5,0), (5,0), (21,0), (2,0), (9,0), (6,0), (6,0), (12,0), (14,0), (17,0), (5,0), (20,0), (5,0), (6,0), (24,0), (10,0), (9,0), (4,0), (9,0), (5,0), (8,0), (4,0), (7,0), (4,0), (4,0), (19,0), (20,0), (15,0), (14,0), (17,0), (6,0), (16,0), (18,0), (4,0), (6,0), (2,0), (14,0), (4,0), (0,2), (14,0), (17,0), (7,0), (19,0), (5,0), (5,0), (7,0), (19,0), (20,0), (14,0), (6,0), (7,0), (3,0), (5,0), (15,0), (8,0), (20,0), (5,0), (6,0), (16,0), (10,0), (6,0), (6,0), (9,0), (5,0), (8,0), (5,0), (5,0), (7,0), (9,0), (4,0), (4,0), (5,0), (8,0), (14,0), (4,0), (3,0), (6,0), (16,0), (6,0), (16,0), (14,0), (16,0), (5,0), (20,0), (14,0), (13,0), (15,0), (7,0), (4,0), (5,0), (16,0), (20,0), (27,0), (8,0), (10,0), (18,0), (7,0), (8,0), (3,0), (13,0), (20,0), (14,0), (5,0), (6,0), (17,0), (15,0), (5,0), (6,0), (5,0), (0,2), (7,0), (3,0), (10,0), (6,0), (6,0), (14,0), (14,0), (10,0), (26,0), (6,0), (0,29), (4,0), (2,0), (18,0), (0,2), (4,0), (7,0), (8,0), (13,0), (4,0), (15,0), (4,0), (6,0), (16,0), (17,0), (2,0), (16,0), (15,0), (13,0), (16,0), (18,0), (4,0), (26,0), (3,0), (17,0), (17,0), (14,0), (16,0), (9,0), (7,0), (8,0), (5,0), (5,0), (17,0), (8,0), (5,0), (6,0), (6,0), (12,0), (21,0), (6,0), (5,0), (6,0), (21,0), (5,0), (22,0), (6,0), (10,0), (5,0), (6,0), (13,0), (6,0), (13,0), (15,0), (4,0), (0,3), (18,0), (0,2), (4,0), (7,0), (18,0), (10,0), (4,0), (12,0), (4,0), (6,0), (14,0), (16,0), (6,0), (20,0), (23,0), (0,443), (10,0), (9,0), (4,0), (8,0), (5,0), (14,0), (18,0), (6,0), (20,0), (13,0), (10,0), (4,0), (17,0), (8,0), (10,0), (15,0), (19,0), (23,0), (21,0), (16,0), (13,0), (20,0), (5,0), (6,0), (8,0), (21,0), (17,0), (6,0), (16,0), (7,0), (16,0), (5,0), (14,0), (0,2), (5,0), (6,0), (10,0), (4,0), (7,0), (8,0), (5,0), (4,0), (17,0), (16,0), (8,0), (6,0), (18,0), (15,0), (0,2), (13,0), (5,0), (14,0), (15,0), (19,0), (4,0), (6,0), (18,0), (16,0), (23,0), (9,0), (14,0), (8,0), (14,0), (3,0), (10,0), (12,0), (17,0), (5,0), (5,0), (9,0), (7,0), (3,0), (6,0), (6,0), (16,0), (10,0), (20,0), (26,0), (0,2), (5,0), (6,0), (0,2), (10,0), (6,0), (6,0), (8,0), (5,0), (14,0), (0,17), (6,0), (21,0), (4,0), (7,0), (14,0), (17,0), (4,0), (20,0), (13,0), (7,0), (16,0), (21,0), (4,0), (5,0), (16,0), (17,0), (6,0), (16,0), (0,2027), (12,0), (13,0), (15,0), (14,0), (17,0), (8,0), (25,0), (21,0), (20,0), (12,0), (10,0), (9,0), (14,0), (17,0), (23,0), (20,0), (24,0), (5,0), (13,0), (15,0), (7,0), (17,0), (5,0), (16,0), (0,2), (10,0), (15,0), (6,0), (12,0), (6,0), (0,2), (14,0), (5,0), (16,0), (6,0), (14,0), (18,0), (10,0), (4,0), (0,2), (8,0), (5,0), (4,0), (12,0), (13,0), (4,0), (6,0), (16,0), (26,0), (21,0), (21,0), (0,2), (16,0), (21,0), (24,0), (4,0), (6,0), (0,2), (13,0), (15,0), (14,0), (17,0), (15,0)] (by decide)

private lemma h_31_12 : KRProp 31 12 :=
  checkKR_sound 31 12 [(3,1), (5,2), (7,1), (13,1), (19,1), (23,1), (29,1)] [(6,0), (5,0), (17,0), (9,0), (7,0), (3,0), (11,0), (7,0), (7,0), (9,0), (19,0), (7,0), (5,0), (7,0), (9,0), (3,0), (11,0), (7,0), (2,0), (5,0), (15,0), (10,0), (5,0), (5,0), (7,0), (7,0), (6,0), (4,0), (15,0), (17,0), (15,0), (7,0), (7,0), (7,0), (4,0), (5,0), (9,0), (7,0), (9,0), (5,0), (10,0), (6,0), (2,0), (7,0), (5,0), (9,0), (7,0), (17,0), (5,0), (5,0), (6,0), (19,0), (7,0), (6,0), (13,0), (9,0), (5,0), (11,0), (4,0), (7,0), (5,0), (0,3), (5,0), (18,0), (3,0), (17,0), (7,0), (9,0), (5,0), (7,0), (7,0), (7,0), (5,0), (24,0), (3,0), (20,0), (7,0), (9,0), (5,0), (21,0), (5,0), (18,0), (5,0), (15,0), (5,0), (7,0), (9,0), (7,0), (19,0), (7,0), (6,0), (5,0), (26,0), (13,0), (7,0), (5,0), (9,0), (14,0), (3,0), (7,0), (11,0), (11,0), (25,0), (5,0), (15,0), (7,0), (9,0), (5,0), (7,0), (11,0), (9,0), (7,0), (6,0), (5,0), (7,0), (5,0), (13,0), (7,0), (17,0), (5,0), (7,0), (11,0), (21,0), (21,0), (7,0), (11,0), (9,0), (5,0), (13,0), (7,0), (17,0), (5,0), (14,0), (4,0), (7,0), (8,0), (7,0), (22,0), (15,0), (19,0), (15,0), (5,0), (6,0), (7,0), (15,0), (13,0), (15,0), (14,0), (18,0), (7,0), (7,0), (7,0), (0,3), (5,0), (9,0), (7,0), (13,0), (7,0), (6,0), (7,0), (7,0), (7,0), (0,3), (7,0), (10,0), (5,0), (0,3), (19,0), (7,0), (10,0), (6,0), (7,0), (17,0), (7,0), (9,0), (7,0), (6,0), (5,0), (7,0), (16,0), (15,0)] (by decide)

private lemma h_31_13 : KRProp 31 13 :=
  checkKR_sound 31 13 [(2,1), (3,3), (5,2), (7,1), (19,1), (23,1), (29,1)] [(5,0), (16,0), (3,0), (12,0), (4,0), (15,0), (18,0), (10,0), (7,0), (17,0), (8,0), (3,0), (19,0), (6,0), (6,0), (9,0), (6,0), (6,0), (17,0), (18,0), (7,0), (10,0), (16,0), (6,0), (22,0), (15,0), (8,0), (19,0), (11,0), (9,0), (7,0), (16,0), (5,0), (18,0), (9,0), (7,0), (4,0), (7,0), (10,0), (4,0), (18,0), (8,0), (3,0), (7,0), (22,0), (8,0), (7,0), (3,0), (3,0), (15,0), (18,0), (19,0), (8,0), (3,0), (10,0), (5,0), (6,0), (6,0), (6,0), (6,0), (20,0), (7,0), (4,0), (15,0), (9,0), (5,0), (0,2), (7,0), (6,0), (11,0), (10,0), (7,0), (11,0), (9,0), (7,0), (9,0), (7,0), (22,0), (24,0), (6,0), (4,0), (7,0), (7,0), (4,0), (7,0), (4,0), (3,0), (11,0), (3,0), (7,0), (18,0), (3,0), (23,0), (4,0), (15,0), (3,0), (5,0), (19,0), (3,0), (5,0), (4,0), (3,0), (0,7), (12,0), (5,0), (6,0), (7,0), (7,0), (6,0), (7,0), (7,0), (8,0), (23,0), (18,0), (16,0), (3,0), (22,0), (8,0), (11,0), (15,0), (11,0), (6,0), (6,0), (9,0), (18,0), (8,0), (3,0), (15,0), (7,0), (9,0), (7,0), (22,0), (4,0), (4,0), (26,0), (5,0), (15,0), (0,2), (3,0), (19,0), (4,0), (3,0), (10,0), (9,0), (11,0), (10,0), (4,0), (10,0), (3,0), (12,0), (4,0), (7,0), (6,0), (10,0), (7,0), (4,0), (10,0), (6,0), (4,0), (8,0), (3,0), (27,0), (19,0), (0,2), (6,0), (22,0), (4,0), (6,0), (11,0), (18,0), (7,0), (20,0), (23,0), (6,0), (25,0), (5,0), (10,0), (12,0), (4,0), (4,0), (21,0), (4,0), (8,0), (7,0), (0,2), (8,0), (10,0), (3,0), (10,0), (4,0), (11,0), (8,0), (7,0), (7,0), (8,0), (15,0), (16,0), (3,0), (6,0), (17,0), (27,0), (6,0), (20,0), (7,0), (4,0), (10,0), (5,0), (6,0), (16,0), (10,0), (6,0), (8,0), (18,0), (10,0), (12,0), (5,0), (10,0), (7,0), (0,2), (8,0), (10,0), (10,0), (12,0), (11,0), (10,0), (7,0), (10,0), (10,0), (12,0), (4,0), (8,0), (23,0), (8,0), (19,0), (7,0), (19,0), (8,0), (3,0), (3,0), (8,0), (11,0), (7,0), (22,0), (15,0), (16,0), (19,0), (6,0), (12,0), (14,0), (7,0), (6,0), (4,0), (6,0), (6,0), (9,0), (6,0), (25,0), (11,0), (10,0), (7,0), (20,0), (8,0), (20,0), (19,0), (8,0), (7,0), (20,0), (21,0), (7,0), (23,0), (10,0), (7,0), (19,0), (10,0), (4,0), (4,0), (7,0), (17,0), (9,0), (3,0), (12,0), (7,0), (3,0), (19,0), (4,0), (18,0), (23,0), (12,0), (18,0), (3,0), (16,0), (4,0), (3,0), (18,0), (14,0), (6,0), (16,0), (7,0), (4,0), (11,0), (6,0), (4,0), (24,0), (23,0), (7,0), (7,0), (8,0), (23,0), (0,2), (22,0), (14,0), (6,0), (16,0), (18,0), (0,2), (1,11), (0,2), (6,0), (26,0), (6,0), (7,0), (11,0), (10,0), (7,0), (4,0), (15,0), (0,2), (5,0), (19,0), (3,0), (5,0), (4,0), (3,0), (23,0), (23,0), (7,0), (0,2), (8,0), (25,0), (3,0), (10,0), (4,0), (8,0), (6,0), (6,0), (9,0), (7,0), (6,0), (16,0), (7,0), (9,0), (5,0), (0,2), (6,0), (10,0), (18,0), (0,2), (2,13), (5,0), (15,0), (0,2), (19,0), (6,0), (23,0), (18,0), (10,0)] (by decide)

private lemma h_31_14 : KRProp 31 14 :=
  checkKR_sound 31 14 [(3,3), (5,2), (17,1), (19,1), (23,1), (29,1)] [(5,0), (13,0), (17,0), (8,0), (9,0), (8,0), (5,0), (5,0), (9,0), (2,0), (7,0), (4,0), (4,0), (11,0), (5,0), (7,0), (17,0), (8,0), (5,0), (7,0), (4,0), (5,0), (8,0), (4,0), (5,0), (9,0), (10,0), (7,0), (9,0), (5,0), (11,0), (15,0), (9,0), (19,0), (13,0), (4,0), (5,0), (5,0), (9,0), (7,0), (5,0), (9,0), (12,0), (8,0), (4,0), (5,0), (4,0), (13,0), (5,0), (4,0), (6,0), (5,0), (5,0), (6,0), (4,0), (4,0), (5,0), (24,0), (9,0), (15,0), (4,0), (5,0), (7,0), (10,0), (5,0), (5,0), (5,0), (17,0), (9,0), (3,0), (10,0), (11,0), (5,0), (17,0), (13,0), (11,0), (5,0), (5,0), (4,0), (9,0), (4,0), (5,0), (3,0), (0,41), (2,0), (4,0), (7,0), (5,0), (7,0), (9,0), (5,0), (19,0), (8,0), (12,0), (8,0), (5,0), (17,0), (9,0), (8,0), (8,0), (5,0), (10,0), (9,0), (5,0), (4,0), (6,0), (11,0), (20,0), (6,0), (15,0), (7,0), (5,0), (6,0), (9,0), (9,0), (8,0), (9,0), (4,0), (5,0), (5,0), (17,0), (6,0), (17,0), (7,0), (11,0), (7,0), (10,0), (5,0), (8,0), (5,0), (0,13), (9,0), (5,0), (6,0), (11,0), (5,0), (8,0), (7,0), (13,0), (4,0), (5,0), (7,0), (9,0), (23,0), (4,0), (18,0), (5,0), (5,0), (7,0), (9,0), (4,0), (5,0), (11,0), (4,0), (8,0), (4,0), (5,0), (0,3), (8,0), (11,0), (5,0), (24,0), (7,0), (5,0), (4,0), (24,0), (5,0), (23,0), (11,0), (10,0), (11,0), (5,0), (11,0), (9,0), (1,4441), (4,0), (5,0), (4,0), (11,0), (5,0), (4,0)] (by decide)

private lemma h_31_15 : KRProp 31 15 :=
  checkKR_sound 31 15 [(2,4), (3,2), (5,1), (17,1), (19,1), (23,1), (29,1)] [(21,0), (6,0), (7,0), (6,0), (7,0), (10,0), (12,0), (9,0), (6,0), (6,0), (10,0), (18,0), (20,0), (5,0), (11,0), (8,0), (6,0), (5,0), (9,0), (9,0), (4,0), (13,0), (6,0), (0,2), (6,0), (7,0), (12,0), (9,0), (4,0), (7,0), (7,0), (11,0), (9,0), (3,0), (17,0), (6,0), (6,0), (5,0), (18,0), (6,0), (0,3), (17,0), (6,0), (3,0), (5,0), (7,0), (7,0), (11,0), (11,0), (7,0), (7,0), (7,0), (6,0), (3,0), (13,0), (3,0), (19,0), (2,0), (10,0), (14,0), (6,0), (8,0), (10,0), (10,0), (21,0), (9,0), (10,0), (10,0), (10,0), (6,0), (7,0), (9,0), (5,0), (7,0), (17,0), (4,0), (5,0), (10,0), (5,0), (12,0), (7,0), (19,0), (9,0), (6,0), (6,0), (6,0), (6,0), (0,2), (8,0), (7,0), (5,0), (10,0), (20,0), (23,0), (12,0), (9,0), (7,0), (10,0), (10,0), (5,0), (10,0), (0,3), (6,0), (5,0), (4,0), (11,0), (19,0), (18,0), (16,0), (6,0), (19,0), (6,0), (4,0), (8,0), (6,0), (7,0), (10,0), (5,0), (7,0), (10,0), (11,0), (9,0), (3,0), (12,0), (9,0), (6,0), (26,0), (0,3), (6,0), (10,0), (17,0), (7,0), (7,0), (7,0), (5,0), (10,0), (12,0), (6,0), (3,0), (18,0), (8,0), (6,0), (3,0), (6,0), (7,0), (7,0), (10,0), (5,0), (11,0), (4,0), (17,0), (12,0), (9,0), (10,0), (11,0), (6,0), (6,0), (10,0), (9,0), (3,0), (10,0), (10,0), (9,0), (2,0), (10,0), (5,0), (6,0), (21,0), (4,0), (18,0), (6,0), (24,0), (6,0), (7,0), (9,0), (11,0), (7,0), (20,0), (10,0), (5,0), (16,0), (10,0), (6,0), (10,0), (9,0), (18,0), (10,0), (6,0), (10,0), (5,0), (6,0), (4,0), (6,0), (7,0), (7,0), (13,0), (12,0), (9,0), (3,0), (7,0), (2,0), (6,0), (9,0), (24,0), (6,0), (5,0), (10,0), (13,0), (11,0), (7,0), (3,0), (10,0), (18,0), (6,0), (0,3), (9,0), (0,2), (10,0), (7,0), (12,0), (9,0), (13,0), (6,0), (7,0), (8,0), (12,0), (9,0), (0,3), (9,0), (7,0), (6,0), (6,0), (4,0), (18,0), (6,0), (10,0), (10,0), (9,0), (11,0), (7,0), (6,0), (10,0), (14,0), (13,0), (10,0), (10,0), (9,0), (11,0), (7,0), (12,0), (3,0), (5,0), (7,0), (11,0), (13,0), (0,2), (12,0), (7,0), (7,0), (9,0), (9,0), (9,0), (3,0), (6,0), (7,0), (11,0), (10,0), (6,0), (10,0), (5,0), (9,0), (21,0), (17,0), (10,0), (10,0), (24,0), (6,0), (9,0), (9,0), (6,0), (0,2), (17,0), (5,0), (7,0), (11,0), (9,0), (9,0), (11,0), (4,0), (6,0), (6,0), (9,0), (6,0), (7,0), (13,0), (10,0), (5,0), (16,0), (11,0), (7,0), (10,0), (10,0), (7,0), (12,0), (9,0), (9,0), (0,3), (6,0), (6,0), (10,0), (7,0), (19,0), (13,0), (5,0), (7,0), (21,0), (9,0), (6,0), (3,0), (5,0), (18,0), (6,0), (12,0), (9,0), (6,0), (8,0), (10,0), (5,0), (10,0), (7,0), (20,0), (12,0), (9,0), (0,3), (12,0), (10,0), (6,0), (10,0), (10,0), (10,0), (22,0), (5,0), (4,0), (6,0), (7,0), (21,0), (18,0), (18,0), (9,0), (11,0), (6,0), (6,0), (7,0), (6,0), (9,0), (10,0), (7,0), (10,0), (10,0), (5,0), (0,2), (13,0), (6,0), (10,0), (10,0), (5,0), (9,0), (10,0), (0,3), (11,0), (19,0), (7,0), (10,0), (5,0), (5,0), (21,0), (4,0), (23,0), (6,0), (7,0), (6,0), (10,0), (9,0), (13,0), (6,0), (25,0), (20,0), (7,0), (10,0), (6,0), (6,0), (10,0), (10,0), (12,0), (0,3), (6,0), (0,3), (9,0), (6,0), (12,0), (3,0), (5,0), (7,0), (10,0), (7,0), (9,0), (13,0), (11,0), (7,0), (0,3), (12,0), (24,0), (3,0), (6,0), (7,0), (14,0), (10,0), (5,0), (4,0), (8,0), (10,0), (10,0), (0,3), (10,0), (7,0), (20,0), (6,0), (9,0), (10,0), (6,0), (11,0), (7,0), (4,0), (7,0), (6,0), (12,0), (9,0), (17,0), (19,0), (6,0), (6,0), (18,0), (6,0), (6,0), (4,0), (10,0), (5,0), (7,0), (10,0), (10,0), (0,2), (20,0), (7,0), (12,0), (9,0), (9,0), (0,3), (10,0), (6,0), (10,0)] (by decide)

private lemma h_31_16 : KRProp 31 16 :=
  checkKR_sound 31 16 [(3,3), (5,2), (17,1), (19,1), (23,1), (29,1)] [(11,0), (10,0), (10,0), (7,0), (3,0), (2,0), (3,0), (10,0), (5,0), (4,0), (6,0), (6,0), (6,0), (13,0), (7,0), (22,0), (12,0), (7,0), (7,0), (3,0), (6,0), (7,0), (7,0), (6,0), (19,0), (6,0), (7,0), (6,0), (4,0), (7,0), (6,0), (5,0), (11,0), (8,0), (7,0), (6,0), (7,0), (7,0), (7,0), (9,0), (7,0), (7,0), (6,0), (10,0), (6,0), (6,0), (5,0), (4,0), (7,0), (6,0), (8,0), (13,0), (7,0), (7,0), (6,0), (6,0), (7,0), (7,0), (11,0), (17,0), (6,0), (7,0), (13,0), (7,0), (7,0), (0,5), (5,0), (11,0), (7,0), (5,0), (0,3), (19,0), (7,0), (19,0), (5,0), (13,0), (7,0), (7,0), (6,0), (11,0), (6,0), (3,0), (5,0), (10,0), (4,0), (6,0), (4,0), (7,0), (13,0), (11,0), (7,0), (7,0), (10,0), (0,3), (10,0), (7,0), (9,0), (4,0), (10,0), (7,0), (7,0), (6,0), (4,0), (7,0), (6,0), (8,0), (5,0), (7,0), (10,0), (17,0), (4,0), (7,0), (7,0), (11,0), (10,0), (10,0), (7,0), (6,0), (6,0), (7,0), (7,0), (5,0), (7,0), (9,0), (7,0), (9,0), (19,0), (7,0), (7,0), (5,0), (10,0), (19,0), (7,0), (23,0), (7,0), (9,0), (7,0), (11,0), (15,0), (6,0), (7,0), (5,0), (11,0), (25,0), (6,0), (9,0), (13,0), (7,0), (5,0), (11,0), (6,0), (21,0), (7,0), (6,0), (10,0), (6,0), (7,0), (4,0), (10,0), (7,0), (7,0), (5,0), (4,0), (7,0), (6,0), (10,0), (7,0), (7,0), (0,13), (7,0), (4,0), (7,0), (3,0), (11,0), (0,10009), (6,0), (11,0), (6,0), (4,0), (7,0), (6,0)] (by decide)

private lemma h_31_17 : KRProp 31 17 :=
  checkKR_sound 31 17 [(2,1), (3,3), (5,2), (7,1), (19,1), (23,1), (29,1)] [(9,0), (8,0), (7,0), (26,0), (15,0), (13,0), (11,0), (5,0), (11,0), (5,0), (12,0), (7,0), (8,0), (10,0), (3,0), (11,0), (9,0), (10,0), (9,0), (22,0), (2,0), (0,2), (8,0), (10,0), (7,0), (21,0), (7,0), (8,0), (5,0), (12,0), (9,0), (8,0), (7,0), (7,0), (13,0), (9,0), (8,0), (5,0), (8,0), (8,0), (4,0), (7,0), (7,0), (5,0), (27,0), (12,0), (11,0), (5,0), (22,0), (3,0), (5,0), (6,0), (7,0), (5,0), (2,0), (7,0), (6,0), (3,0), (3,0), (10,0), (4,0), (10,0), (3,0), (8,0), (7,0), (7,0), (5,0), (7,0), (10,0), (3,0), (22,0), (11,0), (24,0), (7,0), (10,0), (5,0), (10,0), (5,0), (20,0), (10,0), (15,0), (11,0), (3,0), (12,0), (6,0), (8,0), (5,0), (7,0), (7,0), (11,0), (5,0), (5,0), (11,0), (7,0), (7,0), (6,0), (21,0), (5,0), (7,0), (14,0), (11,0), (8,0), (7,0), (3,0), (15,0), (10,0), (3,0), (8,0), (10,0), (11,0), (5,0), (3,0), (7,0), (14,0), (5,0), (7,0), (5,0), (12,0), (7,0), (5,0), (6,0), (7,0), (3,0), (0,2), (7,0), (5,0), (7,0), (5,0), (6,0), (8,0), (9,0), (0,2), (2,0), (5,0), (6,0), (9,0), (7,0), (12,0), (8,0), (23,0), (7,0), (22,0), (7,0), (4,0), (7,0), (27,0), (8,0), (8,0), (7,0), (20,0), (23,0), (11,0), (10,0), (14,0), (7,0), (3,0), (14,0), (10,0), (3,0), (12,0), (7,0), (2,0), (5,0), (7,0), (10,0), (14,0), (7,0), (7,0), (15,0), (10,0), (7,0), (24,0), (2,0), (9,0), (7,0), (15,0), (5,0), (11,0), (8,0), (15,0), (14,0), (8,0), (12,0), (7,0), (8,0), (8,0), (12,0), (7,0), (11,0), (11,0), (0,2), (7,0), (11,0), (5,0), (12,0), (7,0), (12,0), (0,7), (10,0), (3,0), (20,0), (9,0), (24,0), (11,0), (3,0), (14,0), (9,0), (7,0), (10,0), (7,0), (10,0), (12,0), (9,0), (7,0), (22,0), (0,3), (0,2), (7,0), (8,0), (12,0), (10,0), (7,0), (18,0), (15,0), (20,0), (11,0), (8,0), (11,0), (8,0), (11,0), (12,0), (7,0), (11,0), (5,0), (11,0), (5,0), (12,0), (7,0), (0,2), (6,0), (7,0), (7,0), (11,0), (5,0), (5,0), (7,0), (10,0), (15,0), (3,0), (10,0), (10,0), (3,0), (10,0), (10,0), (21,0), (7,0), (0,2), (23,0), (0,2), (7,0), (8,0), (7,0), (22,0), (7,0), (12,0), (7,0), (0,2), (7,0), (11,0), (5,0), (24,0), (7,0), (13,0), (4,0), (0,2), (8,0), (11,0), (5,0), (12,0), (9,0), (5,0), (7,0), (7,0), (11,0), (0,2), (7,0), (27,0), (7,0), (12,0), (7,0), (0,2), (8,0), (23,0), (7,0), (6,0), (10,0), (8,0), (11,0), (3,0), (19,0), (10,0), (3,0), (22,0), (7,0), (10,0), (5,0), (12,0), (7,0), (20,0), (15,0), (7,0), (7,0), (0,2), (5,0), (5,0), (7,0), (7,0), (10,0), (20,0), (7,0), (11,0), (23,0), (5,0), (6,0), (8,0), (19,0), (6,0), (7,0), (5,0), (7,0), (22,0), (7,0), (0,2), (8,0), (0,2), (7,0), (8,0), (12,0), (12,0), (7,0), (20,0), (11,0), (3,0), (7,0), (10,0), (3,0), (11,0), (5,0), (24,0), (7,0), (22,0), (6,0), (7,0), (7,0), (0,2), (7,0), (5,0), (7,0), (9,0), (7,0), (14,0), (5,0), (10,0), (20,0), (22,0), (7,0)] (by decide)

private lemma h_31_18 : KRProp 31 18 :=
  checkKR_sound 31 18 [(3,1), (5,2), (7,1), (13,1), (19,1), (23,1), (29,1)] [(23,0), (15,0), (23,0), (7,0), (9,0), (9,0), (5,0), (13,0), (13,0), (3,0), (4,0), (6,0), (5,0), (13,0), (15,0), (9,0), (0,3), (5,0), (8,0), (11,0), (6,0), (7,0), (4,0), (5,0), (6,0), (7,0), (8,0), (7,0), (12,0), (5,0), (3,0), (10,0), (6,0), (4,0), (10,0), (5,0), (7,0), (13,0), (21,0), (7,0), (8,0), (3,0), (7,0), (6,0), (4,0), (6,0), (4,0), (5,0), (6,0), (8,0), (5,0), (15,0), (13,0), (5,0), (5,0), (5,0), (5,0), (12,0), (10,0), (13,0), (5,0), (15,0), (6,0), (9,0), (9,0), (7,0), (2,0), (15,0), (7,0), (15,0), (7,0), (3,0), (8,0), (23,0), (5,0), (5,0), (13,0), (15,0), (3,0), (3,0), (5,0), (4,0), (11,0), (23,0), (5,0), (0,3), (6,0), (13,0), (9,0), (20,0), (12,0), (6,0), (21,0), (10,0), (13,0), (11,0), (0,3), (5,0), (15,0), (3,0), (17,0), (5,0), (3,0), (5,0), (12,0), (4,0), (11,0), (5,0), (0,3), (5,0), (6,0), (13,0), (13,0), (11,0), (8,0), (8,0), (4,0), (14,0), (23,0), (11,0), (15,0), (5,0), (15,0), (7,0), (3,0), (5,0), (6,0), (4,0), (6,0), (4,0), (15,0), (5,0), (15,0), (10,0), (9,0), (11,0), (3,0), (11,0), (13,0), (7,0), (9,0), (5,0), (12,0), (7,0), (0,3), (5,0), (21,0), (5,0), (5,0), (13,0), (0,3), (4,0), (4,0), (5,0), (15,0), (25,0), (15,0), (6,0), (7,0), (8,0), (6,0), (19,0), (9,0), (4,0), (9,0), (11,0), (8,0), (7,0), (15,0), (7,0), (5,0), (5,0), (15,0), (3,0), (0,3), (4,0), (17,0), (5,0), (13,0), (19,0), (0,3)] (by decide)

private lemma h_31_19 : KRProp 31 19 :=
  checkKR_sound 31 19 [(2,2), (3,2), (5,2), (7,1), (13,1), (23,1), (29,1)] [(4,0), (7,0), (10,0), (9,0), (9,0), (3,0), (4,0), (4,0), (14,0), (4,0), (9,0), (4,0), (10,0), (10,0), (10,0), (12,0), (10,0), (5,0), (12,0), (5,0), (12,0), (24,0), (4,0), (7,0), (9,0), (3,0), (15,0), (10,0), (13,0), (5,0), (4,0), (7,0), (4,0), (14,0), (11,0), (4,0), (6,0), (3,0), (7,0), (4,0), (6,0), (15,0), (7,0), (4,0), (17,0), (6,0), (0,2), (4,0), (7,0), (10,0), (10,0), (4,0), (2,0), (6,0), (6,0), (4,0), (4,0), (4,0), (10,0), (3,0), (9,0), (5,0), (11,0), (5,0), (7,0), (9,0), (6,0), (4,0), (10,0), (10,0), (6,0), (5,0), (5,0), (14,0), (4,0), (6,0), (0,2), (9,0), (9,0), (16,0), (6,0), (5,0), (4,0), (10,0), (4,0), (13,0), (23,0), (9,0), (10,0), (11,0), (16,0), (5,0), (7,0), (10,0), (22,0), (7,0), (14,0), (12,0), (5,0), (4,0), (7,0), (4,0), (7,0), (13,0), (5,0), (9,0), (4,0), (12,0), (25,0), (4,0), (7,0), (4,0), (10,0), (7,0), (5,0), (5,0), (15,0), (7,0), (0,5), (7,0), (10,0), (7,0), (10,0), (5,0), (9,0), (5,0), (4,0), (7,0), (4,0), (9,0), (7,0), (8,0), (7,0), (5,0), (15,0), (9,0), (4,0), (5,0), (0,2), (14,0), (15,0), (6,0), (7,0), (6,0), (6,0), (4,0), (3,0), (7,0), (6,0), (6,0), (10,0), (6,0), (2,0), (4,0), (9,0), (4,0), (17,0), (4,0), (10,0), (6,0), (6,0), (6,0), (6,0), (4,0), (4,0), (6,0), (28,0), (15,0), (6,0), (5,0), (6,0), (13,0), (12,0), (7,0), (6,0), (10,0), (2,0), (11,0), (3,0), (5,0), (4,0), (9,0), (4,0), (5,0), (0,73), (9,0), (6,0), (5,0), (4,0), (9,0), (4,0), (3,0), (7,0), (12,0), (9,0), (11,0), (10,0), (10,0), (8,0), (7,0), (10,0), (9,0), (10,0), (14,0), (9,0), (7,0), (4,0), (4,0), (4,0), (14,0), (15,0), (11,0), (10,0), (14,0), (4,0), (13,0), (4,0), (7,0), (9,0), (4,0), (10,0), (7,0), (5,0), (16,0), (12,0), (11,0), (5,0), (26,0), (15,0), (7,0), (11,0), (15,0), (5,0), (4,0), (9,0), (4,0), (9,0), (5,0), (9,0), (5,0), (5,0), (9,0), (0,2), (4,0), (7,0), (10,0), (14,0), (9,0), (6,0), (6,0), (6,0), (10,0), (6,0), (7,0), (6,0), (10,0), (6,0), (4,0), (6,0), (9,0), (4,0), (6,0), (4,0), (10,0), (13,0), (4,0), (6,0), (8,0), (6,0), (4,0), (4,0), (7,0), (13,0), (6,0), (9,0), (6,0), (5,0), (6,0), (6,0), (13,0), (7,0), (10,0), (6,0), (16,0), (5,0), (6,0), (5,0), (4,0), (16,0), (4,0), (10,0), (0,23), (12,0), (6,0), (5,0), (6,0), (0,2), (4,0), (7,0), (0,2), (16,0), (13,0), (11,0), (3,0), (7,0), (10,0), (6,0), (13,0), (10,0), (10,0), (10,0), (0,2), (11,0), (9,0), (4,0), (4,0), (7,0), (9,0), (13,0), (0,7), (0,2), (4,0), (5,0), (4,0), (9,0), (4,0), (4,0), (10,0), (14,0), (8,0), (12,0), (5,0), (10,0), (25,0), (7,0), (5,0), (21,0), (23,0), (24,0), (5,0), (11,0), (12,0), (4,0), (7,0), (9,0), (9,0), (12,0), (9,0), (12,0), (5,0), (4,0), (7,0), (4,0), (7,0), (0,5237), (10,0), (6,0), (6,0), (11,0), (22,0), (7,0), (6,0), (0,2), (10,0), (6,0), (6,0), (17,0), (4,0), (6,0), (4,0), (7,0), (0,2), (4,0), (10,0), (14,0), (6,0), (0,7), (4,0), (10,0), (4,0), (6,0), (0,7), (9,0), (5,0), (6,0), (5,0), (16,0), (6,0), (10,0), (7,0), (10,0), (6,0), (6,0), (5,0), (6,0), (0,2), (4,0), (7,0), (10,0), (16,0), (1,3), (0,2), (6,0), (5,0), (4,0), (14,0), (4,0), (0,2), (0,7331), (12,0)] (by decide)

private lemma h_31_20 : KRProp 31 20 :=
  checkKR_sound 31 20 [(3,2), (5,1), (7,1), (11,1), (13,1), (23,1), (29,1)] [(11,0), (13,0), (3,0), (9,0), (10,0), (23,0), (8,0), (9,0), (2,0), (13,0), (7,0), (5,0), (11,0), (7,0), (10,0), (11,0), (4,0), (7,0), (5,0), (10,0), (7,0), (6,0), (5,0), (5,0), (7,0), (7,0), (3,0), (7,0), (5,0), (7,0), (9,0), (7,0), (5,0), (6,0), (8,0), (7,0), (6,0), (5,0), (7,0), (9,0), (11,0), (10,0), (5,0), (2,0), (6,0), (8,0), (11,0), (6,0), (5,0), (10,0), (9,0), (5,0), (5,0), (16,0), (17,0), (5,0), (6,0), (3,0), (9,0), (11,0), (11,0), (6,0), (7,0), (7,0), (8,0), (15,0), (5,0), (18,0), (7,0), (14,0), (7,0), (7,0), (15,0), (6,0), (7,0), (5,0), (7,0), (7,0), (3,0), (7,0), (6,0), (2,0), (7,0), (7,0), (7,0), (11,0), (14,0), (5,0), (12,0), (5,0), (11,0), (8,0), (13,0), (7,0), (12,0), (14,0), (10,0), (4,0), (7,0), (11,0), (10,0), (11,0), (9,0), (6,0), (5,0), (11,0), (10,0), (15,0), (8,0), (17,0), (11,0), (7,0), (7,0), (10,0), (7,0), (7,0), (7,0), (6,0), (6,0), (5,0), (0,5), (7,0), (5,0), (3,0), (7,0), (7,0), (5,0), (7,0), (7,0), (6,0), (7,0), (12,0), (7,0), (12,0), (5,0), (5,0), (0,5), (5,0), (10,0), (9,0), (11,0), (6,0), (7,0), (13,0), (10,0), (7,0), (11,0), (5,0), (9,0), (5,0), (11,0), (4,0), (7,0), (6,0), (9,0), (6,0), (17,0), (21,0), (7,0), (1,2), (7,0), (7,0), (0,5), (6,0), (5,0), (7,0), (7,0), (0,5), (7,0), (7,0), (8,0), (7,0), (7,0), (10,0), (7,0), (7,0), (6,0), (13,0), (6,0), (5,0), (0,5)] (by decide)

private lemma h_31_21 : KRProp 31 21 :=
  checkKR_sound 31 21 [(2,1), (3,1), (5,2), (11,1), (13,1), (23,1), (29,1)] [(11,0), (6,0), (15,0), (9,0), (15,0), (10,0), (9,0), (6,0), (7,0), (5,0), (7,0), (11,0), (6,0), (9,0), (3,0), (6,0), (19,0), (11,0), (6,0), (4,0), (8,0), (6,0), (6,0), (8,0), (4,0), (9,0), (8,0), (10,0), (6,0), (6,0), (11,0), (8,0), (10,0), (8,0), (6,0), (7,0), (0,2), (7,0), (11,0), (11,0), (6,0), (9,0), (10,0), (6,0), (0,2), (6,0), (10,0), (7,0), (10,0), (4,0), (11,0), (6,0), (10,0), (5,0), (10,0), (10,0), (6,0), (10,0), (8,0), (9,0), (3,0), (6,0), (16,0), (8,0), (6,0), (0,3), (8,0), (7,0), (8,0), (6,0), (10,0), (8,0), (6,0), (10,0), (6,0), (10,0), (4,0), (6,0), (10,0), (3,0), (6,0), (15,0), (13,0), (15,0), (7,0), (13,0), (11,0), (6,0), (6,0), (5,0), (7,0), (15,0), (6,0), (10,0), (10,0), (9,0), (10,0), (11,0), (7,0), (6,0), (6,0), (6,0), (5,0), (6,0), (6,0), (8,0), (13,0), (12,0), (3,0), (6,0), (5,0), (6,0), (6,0), (8,0), (10,0), (6,0), (6,0), (8,0), (8,0), (6,0), (8,0), (8,0), (6,0), (10,0), (6,0), (10,0), (8,0), (6,0), (6,0), (13,0), (5,0), (17,0), (11,0), (0,2), (7,0), (6,0), (6,0), (13,0), (6,0), (6,0), (11,0), (3,0), (6,0), (12,0), (15,0), (10,0), (11,0), (6,0), (6,0), (5,0), (7,0), (11,0), (6,0), (22,0), (8,0), (24,0), (12,0), (8,0), (10,0), (0,2), (6,0), (11,0), (8,0), (6,0), (0,3), (8,0), (8,0), (19,0), (7,0), (6,0), (5,0), (6,0), (15,0), (8,0), (10,0), (6,0), (6,0)] (by decide)

private lemma h_31_22 : KRProp 31 22 :=
  checkKR_sound 31 22 [(3,3), (5,2), (13,1), (23,1), (29,1)] [(13,0), (2,0), (25,0), (4,0), (7,0), (6,0), (4,0), (4,0), (7,0), (7,0), (3,0), (7,0), (5,0), (7,0), (12,0), (7,0), (11,0), (4,0), (7,0), (12,0), (7,0), (4,0), (12,0), (7,0), (10,0), (7,0), (12,0), (9,0), (4,0), (3,0), (15,0), (7,0), (2,0), (4,0), (10,0), (9,0), (9,0), (7,0), (4,0), (10,0), (13,0), (11,0), (9,0), (7,0), (17,0), (7,0), (6,0), (7,0), (4,0), (7,0), (9,0), (8,0), (13,0), (4,0), (7,0), (7,0), (13,0), (7,0), (9,0), (7,0), (12,0), (7,0), (17,0), (7,0), (7,0), (0,179), (7,0), (10,0), (7,0), (13,0), (5,0), (7,0), (7,0), (10,0), (11,0), (25,0), (0,47), (4,0), (9,0), (9,0), (4,0), (7,0), (5,0), (7,0), (7,0), (4,0)] (by decide)

private lemma h_31_23 : KRProp 31 23 :=
  checkKR_sound 31 23 [(2,3), (3,3), (5,2), (13,1), (29,1)] [(5,0), (13,0), (7,0), (7,0), (9,0), (3,0), (8,0), (2,0), (18,0), (5,0), (3,0), (5,0), (3,0), (8,0), (5,0), (8,0), (9,0), (18,0), (17,0), (3,0), (4,0), (8,0), (3,0), (5,0), (11,0), (5,0), (5,0), (5,0), (13,0), (3,0), (11,0), (10,0), (7,0), (14,0), (5,0), (9,0), (9,0), (10,0), (9,0), (2,0), (13,0), (5,0), (10,0), (8,0), (5,0), (8,0), (0,3), (10,0), (12,0), (13,0), (3,0), (11,0), (8,0), (8,0), (5,0), (5,0), (5,0), (3,0), (8,0), (13,0), (2,0), (6,0), (10,0), (3,0), (3,0), (8,0), (8,0), (5,0), (10,0), (13,0), (3,0), (5,0), (13,0), (14,0), (5,0), (14,0), (5,0), (16,0), (15,0), (10,0), (11,0), (12,0), (8,0), (4,0), (14,0), (5,0), (5,0), (5,0), (6,0), (14,0), (5,0), (7,0), (3,0), (4,0), (11,0), (3,0), (8,0), (5,0), (8,0), (5,0), (9,0), (8,0), (3,0), (11,0), (17,0), (11,0), (5,0), (21,0), (8,0), (6,0), (13,0), (7,0), (3,0), (8,0), (11,0), (3,0), (5,0), (5,0), (0,7), (5,0), (8,0), (6,0), (3,0), (7,0), (10,0), (10,0), (7,0), (15,0), (9,0), (5,0), (11,0), (11,0), (10,0), (4,0), (10,0), (5,0), (5,0), (17,0), (14,0), (5,0), (15,0), (10,0), (13,0), (7,0), (8,0), (3,0), (8,0), (11,0), (18,0), (5,0), (5,0), (0,7), (3,0), (11,0), (10,0), (3,0), (4,0), (9,0), (3,0), (15,0), (18,0), (8,0), (5,0), (8,0), (8,0), (3,0), (9,0), (5,0), (10,0), (5,0), (0,67), (8,0)] (by decide)

private lemma h_31_24 : KRProp 31 24 :=
  checkKR_sound 31 24 [(3,2), (5,2), (7,1), (13,1), (29,1)] [(13,0), (4,0), (6,0), (5,0), (7,0), (13,0), (10,0), (4,0), (10,0), (9,0), (15,0), (6,0), (9,0), (19,0), (5,0), (7,0), (21,0), (11,0), (3,0), (7,0), (3,0), (11,0), (11,0), (7,0), (16,0), (11,0), (18,0), (21,0), (15,0), (4,0), (9,0), (10,0), (9,0), (4,0), (6,0), (12,0), (3,0), (6,0), (7,0), (19,0), (9,0), (10,0), (15,0), (12,0), (15,0), (10,0), (7,0), (4,0), (0,3), (11,0), (5,0), (19,0), (9,0), (3,0), (11,0), (9,0), (10,0), (9,0), (0,3), (11,0), (9,0), (11,0)] (by decide)

private lemma h_31_25 : KRProp 31 25 :=
  checkKR_sound 31 25 [(2,1), (3,3), (7,1), (13,1), (29,1)] [(7,0), (4,0), (18,0), (7,0), (4,0), (7,0), (16,0), (7,0), (7,0), (7,0), (16,0), (7,0), (4,0), (9,0), (13,0), (4,0), (4,0), (7,0), (7,0), (4,0), (3,0), (13,0), (11,0), (16,0), (7,0), (10,0), (7,0), (18,0), (11,0), (4,0), (17,0), (7,0), (4,0), (11,0), (7,0), (12,0), (5,0), (11,0), (7,0), (12,0), (6,0), (14,0), (3,0), (4,0), (11,0), (4,0), (4,0), (10,0), (7,0), (18,0), (7,0)] (by decide)

private lemma h_31_26 : KRProp 31 26 :=
  checkKR_sound 31 26 [(3,3), (5,1), (7,1), (29,1)] [(15,0), (6,0), (5,0), (5,0), (6,0), (5,0), (5,0), (2,0), (9,0), (5,0), (11,0), (6,0), (11,0), (0,7), (11,0), (17,0), (5,0), (5,0), (5,0), (5,0), (5,0), (5,0), (5,0)] (by decide)

private lemma h_31_27 : KRProp 31 27 :=
  checkKR_sound 31 27 [(2,2), (5,1), (7,1), (29,1)] [(7,0), (13,0), (7,0), (5,0), (5,0), (22,0), (8,0), (7,0), (20,0), (9,0), (5,0), (6,0), (7,0), (7,0)] (by decide)

private lemma h_31_28 : KRProp 31 28 :=
  checkKR_sound 31 28 [(3,1), (5,1), (29,1)] [(11,0), (15,0), (3,0)] (by decide)

private lemma h_31_29 : KRProp 31 29 :=
  checkKR_sound 31 29 [(2,1), (3,1), (5,1)] [] (by decide)

private lemma h_31_30 : KRProp 31 30 :=
  checkKR_sound 31 30 [] [] (by decide)

private lemma h_32_0 : KRProp 32 0 :=
  checkKR_sound 32 0 [] [] (by decide)

private lemma h_32_1 : KRProp 32 1 :=
  checkKR_sound 32 1 [(31,1)] [] (by decide)

private lemma h_32_2 : KRProp 32 2 :=
  checkKR_sound 32 2 [(3,1), (5,1), (31,1)] [(8,0), (6,0), (5,0)] (by decide)

private lemma h_32_3 : KRProp 32 3 :=
  checkKR_sound 32 3 [(5,1), (29,1), (31,1)] [(8,0), (10,0), (7,0), (11,0)] (by decide)

private lemma h_32_4 : KRProp 32 4 :=
  checkKR_sound 32 4 [(5,1), (7,1), (29,1), (31,1)] [(19,0), (21,0), (10,0), (9,0), (5,0), (6,0), (11,0), (8,0), (12,0), (10,0), (8,0)] (by decide)

private lemma h_32_5 : KRProp 32 5 :=
  checkKR_sound 32 5 [(3,3), (7,1), (29,1), (31,1)] [(6,0), (13,0), (14,0), (7,0), (13,0), (15,0), (8,0), (3,0), (12,0), (11,0), (8,0), (9,0), (7,0), (11,0), (10,0), (8,0), (13,0), (9,0), (9,0), (21,0), (11,0), (8,0), (12,0), (7,0)] (by decide)

private lemma h_32_6 : KRProp 32 6 :=
  checkKR_sound 32 6 [(3,2), (7,1), (13,1), (29,1), (31,1)] [(16,0), (12,0), (9,0), (4,0), (13,0), (13,0), (16,0), (8,0), (16,0), (13,0), (4,0), (10,0), (18,0), (12,0), (10,0), (16,0), (13,0), (15,0), (9,0), (8,0), (12,0), (7,0), (2,0), (8,0), (12,0), (8,0), (15,0), (14,0), (4,0), (14,0), (10,0), (7,0), (9,0), (13,0), (10,0), (8,0), (12,0), (14,0), (20,0), (10,0)] (by decide)

private lemma h_32_7 : KRProp 32 7 :=
  checkKR_sound 32 7 [(3,2), (5,2), (13,1), (29,1), (31,1)] [(12,0), (13,0), (16,0), (13,0), (10,0), (20,0), (10,0), (3,0), (11,0), (3,0), (13,0), (1,0), (9,0), (6,0), (12,0), (10,0), (19,0), (9,0), (13,0), (11,0), (19,0), (13,0), (1,0), (17,0), (15,0), (5,0), (10,0), (16,0), (16,0), (3,0), (8,0), (10,0), (16,0), (12,0), (15,0), (10,0), (15,0), (9,0), (10,0), (11,0), (17,0), (13,0), (15,0), (10,0), (12,0), (5,0), (13,0), (11,0), (17,0), (12,0), (10,0), (8,0), (10,0), (9,0), (11,0), (9,0), (13,0), (15,0), (17,0), (13,0), (11,0), (0,19), (10,0)] (by decide)

private lemma h_32_8 : KRProp 32 8 :=
  checkKR_sound 32 8 [(3,3), (5,2), (13,1), (29,1), (31,1)] [(13,0), (12,0), (14,0), (19,0), (3,0), (21,0), (11,0), (16,0), (18,0), (11,0), (4,0), (18,0), (12,0), (4,0), (14,0), (10,0), (2,0), (11,0), (4,0), (7,0), (5,0), (11,0), (17,0), (20,0), (10,0), (14,0), (13,0), (12,0), (10,0), (18,0), (10,0), (2,0), (14,0), (16,0), (18,0), (6,0), (11,0), (17,0), (4,0), (14,0), (4,0), (12,0), (9,0), (11,0), (17,0), (6,0), (13,0), (5,0), (11,0), (2,7), (16,0), (10,0), (12,0), (20,0), (18,0), (18,0), (16,0), (11,0), (16,0), (12,0), (13,0), (21,0), (6,0), (12,0), (12,0), (11,0), (18,0), (6,0), (13,0), (18,0), (9,0), (11,0), (10,0), (14,0), (12,0), (20,0), (14,0), (16,0), (16,0), (18,0), (26,0), (19,0), (16,0), (11,0), (11,0), (17,0)] (by decide)

private lemma h_32_9 : KRProp 32 9 :=
  checkKR_sound 32 9 [(3,1), (5,2), (13,1), (23,1), (29,1), (31,1)] [(15,0), (7,0), (10,0), (14,0), (5,0), (5,0), (7,0), (14,0), (12,0), (13,0), (14,0), (7,0), (3,0), (4,0), (15,0), (13,0), (4,0), (3,0), (5,0), (6,0), (4,0), (11,0), (13,0), (11,0), (3,0), (13,0), (10,0), (12,0), (5,0), (21,0), (25,0), (1,0), (6,0), (24,0), (11,0), (6,0), (4,0), (29,0), (1,0), (4,0), (15,0), (10,0), (12,0), (5,0), (6,0), (11,0), (11,0), (19,0), (4,0), (17,0), (13,0), (10,0), (7,0), (3,0), (19,0), (8,0), (6,0), (5,0), (21,0), (29,0), (6,0), (4,0), (0,3), (17,0), (6,0), (20,0), (21,0), (10,0), (12,0), (13,0), (21,0), (5,0), (4,0), (13,0), (19,0), (5,0), (11,0), (24,0), (15,0), (5,0), (24,0), (15,0), (15,0), (16,0), (0,3), (4,0), (24,0)] (by decide)

private lemma h_32_10 : KRProp 32 10 :=
  checkKR_sound 32 10 [(3,1), (5,1), (11,1), (13,1), (23,1), (29,1), (31,1)] [(12,0), (6,0), (20,0), (8,0), (11,0), (15,0), (4,0), (13,0), (9,0), (7,0), (8,0), (24,0), (14,0), (6,0), (16,0), (4,0), (0,5), (8,0), (4,0), (6,0), (16,0), (6,0), (19,0), (11,0), (20,0), (4,0), (6,0), (7,0), (12,0), (6,0), (13,0), (19,0), (14,0), (2,0), (4,0), (14,0), (14,0), (2,0), (6,0), (12,0), (4,0), (2,0), (26,0), (2,0), (14,0), (2,0), (6,0), (15,0), (2,0), (14,0), (20,0), (30,0), (2,0), (21,0), (11,0), (13,0), (11,0), (11,0), (13,0), (2,0), (21,0), (9,0), (7,0), (12,0), (12,0), (14,0), (20,0), (8,0), (3,0), (8,0), (4,0), (11,0), (8,0), (4,0), (20,0), (15,0), (11,0), (16,0), (6,0), (6,0), (0,11), (0,3), (8,0), (12,0), (23,0), (14,0), (16,0), (14,0), (4,0), (0,3), (0,5), (8,0), (0,7), (5,0), (13,0), (14,0), (2,0), (6,0), (26,0), (4,0), (2,0), (15,0), (18,0), (6,0), (2,0), (11,0), (16,0), (14,0), (2,0), (6,0), (0,5), (2,0), (16,0), (14,0), (15,0), (2,0), (21,0), (6,0), (13,0)] (by decide)

private lemma h_32_11 : KRProp 32 11 :=
  checkKR_sound 32 11 [(3,2), (5,1), (7,1), (13,1), (23,1), (29,1), (31,1)] [(8,0), (13,0), (0,3), (7,0), (16,0), (9,0), (14,0), (3,0), (16,0), (7,0), (3,0), (5,0), (3,0), (1,0), (5,0), (14,0), (5,0), (1,0), (25,0), (5,0), (7,0), (3,0), (10,0), (3,0), (10,0), (6,0), (2,0), (9,0), (5,0), (3,0), (7,0), (1,0), (8,0), (12,0), (4,0), (20,0), (16,0), (3,0), (18,0), (5,0), (3,0), (1,0), (8,0), (14,0), (7,0), (4,0), (9,0), (3,0), (18,0), (1,0), (15,0), (3,0), (25,0), (5,0), (15,0), (19,0), (4,0), (10,0), (3,0), (7,0), (9,0), (5,0), (7,0), (3,0), (6,0), (29,0), (3,0), (0,7), (4,0), (8,0), (3,0), (6,0), (17,0), (29,0), (3,0), (15,0), (9,0), (24,0), (15,0), (9,0), (7,0), (3,0), (2,0), (6,0), (5,0), (0,47), (5,0), (7,0), (12,0), (16,0), (5,0), (7,0), (3,0), (7,0), (18,0), (3,0), (13,0), (7,0), (13,0), (17,0), (15,0), (21,0), (14,0), (3,0), (17,0), (4,0), (15,0), (18,0), (13,0), (12,0), (9,0), (7,0), (5,0), (0,7), (15,0), (3,0), (5,0), (4,0), (7,0), (25,0), (16,0), (7,0), (23,0), (3,0), (0,131), (9,0), (5,0), (12,0), (4,0), (10,0), (7,0), (26,0), (27,0), (13,0), (5,0), (3,0), (9,0), (17,0), (5,0), (12,0), (4,0), (18,0), (7,0), (15,0), (8,0), (15,0), (3,0), (17,0), (16,0), (27,0), (0,79), (4,0), (15,0), (3,0), (13,0), (17,0), (0,83), (0,5), (3,0), (12,0), (13,0), (17,0), (20,0), (4,0), (0,5), (3,0), (12,0), (5,0), (7,0), (3,0), (7,0), (5,0), (15,0), (13,0), (17,0), (17,0), (3,0), (15,0), (24,0), (23,0), (15,0)] (by decide)

private lemma h_32_12 : KRProp 32 12 :=
  checkKR_sound 32 12 [(3,1), (5,2), (7,1), (13,1), (23,1), (29,1), (31,1)] [(4,0), (7,0), (8,0), (5,0), (10,0), (18,0), (4,0), (17,0), (8,0), (6,0), (4,0), (6,0), (2,0), (15,0), (17,0), (17,0), (10,0), (17,0), (6,0), (7,0), (17,0), (4,0), (11,0), (5,0), (7,0), (7,0), (16,0), (4,0), (6,0), (8,0), (2,0), (16,0), (7,0), (13,0), (15,0), (17,0), (4,0), (7,0), (6,0), (6,0), (2,0), (9,0), (7,0), (4,0), (8,0), (15,0), (4,0), (19,0), (7,0), (14,0), (16,0), (4,0), (6,0), (16,0), (13,0), (6,0), (16,0), (11,0), (8,0), (10,0), (16,0), (2,0), (8,0), (4,0), (7,0), (4,0), (16,0), (0,3), (11,0), (9,0), (7,0), (18,0), (5,0), (0,3), (4,0), (16,0), (22,0), (4,0), (4,0), (15,0), (8,0), (4,0), (7,0), (22,0), (18,0), (16,0), (6,0), (13,0), (7,0), (4,0), (27,0), (8,0), (4,0), (7,0), (4,0), (10,0), (6,0), (3,0), (4,0), (7,0), (22,0), (20,0), (4,0), (4,0), (26,0), (16,0), (24,0), (8,0), (14,0), (28,0), (15,0), (6,0), (0,3), (11,0), (6,0), (4,0), (10,0), (8,0), (0,3), (5,0), (14,0), (8,0), (24,0), (4,0), (10,0), (16,0), (4,0), (13,0), (15,0), (8,0), (27,0), (8,0), (24,0), (14,0), (6,0), (7,0), (0,3), (4,0), (24,0), (13,0), (15,0), (8,0), (16,0), (19,0), (7,0), (16,0), (4,0), (20,0), (22,0), (7,0), (24,0), (10,0), (16,0), (5,0), (15,0), (22,0), (19,0), (14,0), (4,0), (7,0), (15,0), (8,0), (6,0), (8,0), (0,3), (0,13), (16,0), (20,0), (15,0), (4,0), (8,0), (4,0), (14,0), (14,0), (4,0), (5,0), (4,0), (7,0), (22,0), (8,0), (0,3)] (by decide)

private lemma h_32_13 : KRProp 32 13 :=
  checkKR_sound 32 13 [(3,1), (5,2), (7,1), (19,1), (23,1), (29,1), (31,1)] [(5,0), (8,0), (6,0), (6,0), (11,0), (10,0), (8,0), (5,0), (15,0), (9,0), (6,0), (9,0), (7,0), (10,0), (6,0), (6,0), (10,0), (4,0), (17,0), (8,0), (18,0), (3,0), (12,0), (6,0), (8,0), (5,0), (17,0), (9,0), (22,0), (6,0), (16,0), (5,0), (15,0), (3,0), (7,0), (6,0), (5,0), (5,0), (6,0), (22,0), (3,0), (10,0), (8,0), (5,0), (9,0), (16,0), (5,0), (20,0), (8,0), (15,0), (5,0), (9,0), (9,0), (1,0), (9,0), (15,0), (17,0), (6,0), (16,0), (11,0), (8,0), (7,0), (7,0), (7,0), (8,0), (5,0), (17,0), (4,0), (1,0), (10,0), (8,0), (19,0), (6,0), (1,3), (4,0), (10,0), (14,0), (16,0), (5,0), (10,0), (20,0), (11,0), (8,0), (3,0), (6,0), (25,0), (22,0), (5,0), (8,0), (5,0), (28,0), (7,0), (6,0), (8,0), (5,0), (9,0), (7,0), (11,0), (15,0), (3,0), (9,0), (12,0), (5,0), (9,0), (10,0), (8,0), (6,0), (11,0), (7,0), (5,0), (16,0), (7,0), (10,0), (11,0), (10,0), (20,0), (11,0), (9,0), (3,0), (6,0), (15,0), (5,0), (20,0), (15,0), (19,0), (20,0), (8,0), (11,0), (7,0), (27,0), (6,0), (8,0), (20,0), (11,0), (7,0), (8,0), (11,0), (5,0), (25,0), (5,0), (10,0), (18,0), (17,0), (20,0), (8,0), (10,0), (4,0), (5,0), (10,0), (5,0), (5,0), (5,0), (19,0), (24,0), (7,0), (17,0), (9,0), (0,3), (9,0), (5,0), (16,0), (18,0), (0,7), (21,0), (7,0), (20,0), (17,0), (21,0), (16,0), (9,0), (21,0), (5,0), (10,0), (8,0), (11,0), (9,0), (29,0), (6,0), (25,0), (15,0), (25,0)] (by decide)

private lemma h_32_14 : KRProp 32 14 :=
  checkKR_sound 32 14 [(3,3), (5,2), (19,1), (23,1), (29,1), (31,1)] [(4,0), (10,0), (6,0), (4,0), (5,0), (18,0), (12,0), (11,0), (9,0), (6,0), (4,0), (5,0), (16,0), (10,0), (6,0), (4,0), (2,0), (4,0), (6,0), (5,0), (5,0), (10,0), (19,0), (4,0), (19,0), (12,0), (6,0), (10,0), (8,0), (10,0), (2,0), (4,0), (6,0), (23,0), (12,0), (6,0), (4,0), (5,0), (4,0), (23,0), (17,0), (6,0), (4,0), (4,0), (5,0), (23,0), (9,0), (6,0), (4,0), (5,0), (6,0), (10,0), (2,0), (11,0), (10,0), (2,0), (4,0), (5,0), (10,0), (8,0), (6,0), (4,0), (8,0), (8,0), (22,0), (2,0), (9,0), (6,0), (0,97), (4,0), (4,0), (5,0), (6,0), (26,0), (8,0), (2,0), (10,0), (0,109), (4,0), (8,0), (20,0), (6,0), (6,0), (4,0), (5,0), (10,0), (15,0), (2,0), (23,0), (4,0), (9,0), (11,0), (8,0), (6,0), (4,0), (5,0), (4,0), (7,0), (16,0), (21,0), (12,0), (4,0), (4,0), (5,0), (5,0), (13,0), (6,0), (4,0), (5,0), (6,0), (2,0), (6,0), (11,0), (6,0), (0,11), (18,0), (6,0), (12,0), (8,0), (5,0), (16,0), (6,0), (6,0), (6,0), (2,0), (16,0), (20,0), (11,0), (10,0), (4,0), (8,0), (17,0), (8,0), (9,0), (8,0), (16,0), (17,0), (4,0), (12,0), (8,0), (9,0), (6,0), (4,0), (5,0), (20,0), (11,0), (22,0), (2,0), (8,0), (6,0), (4,0), (5,0), (10,0), (6,0), (6,0), (4,0), (5,0), (1,3), (10,0), (6,0), (2,0), (6,0), (20,0), (6,0), (6,0), (19,0), (1,7), (0,13), (11,0), (6,0), (2,0), (8,0), (6,0), (6,0), (11,0), (0,1427), (24,0), (4,0), (10,0), (8,0), (9,0)] (by decide)

private lemma h_32_15 : KRProp 32 15 :=
  checkKR_sound 32 15 [(3,2), (5,1), (17,1), (19,1), (23,1), (29,1), (31,1)] [(5,0), (7,0), (10,0), (5,0), (10,0), (5,0), (6,0), (6,0), (10,0), (9,0), (10,0), (19,0), (13,0), (7,0), (7,0), (10,0), (6,0), (18,0), (5,0), (6,0), (6,0), (11,0), (3,0), (7,0), (23,0), (7,0), (7,0), (12,0), (11,0), (7,0), (0,3), (5,0), (7,0), (24,0), (8,0), (4,0), (5,0), (3,0), (5,0), (10,0), (9,0), (7,0), (5,0), (12,0), (6,0), (11,0), (6,0), (4,0), (11,0), (1,0), (17,0), (7,0), (11,0), (6,0), (10,0), (3,0), (10,0), (5,0), (7,0), (18,0), (9,0), (20,0), (6,0), (9,0), (1,0), (23,0), (13,0), (7,0), (0,3), (7,0), (9,0), (7,0), (11,0), (3,0), (6,0), (9,0), (23,0), (4,0), (7,0), (18,0), (21,0), (6,0), (11,0), (12,0), (1,0), (10,0), (13,0), (16,0), (11,0), (7,0), (10,0), (12,0), (19,0), (7,0), (5,0), (3,0), (8,0), (7,0), (5,0), (0,3), (7,0), (5,0), (11,0), (6,0), (7,0), (13,0), (4,0), (5,0), (12,0), (6,0), (7,0), (13,0), (9,0), (7,0), (0,3), (13,0), (5,0), (6,0), (12,0), (22,0), (10,0), (25,0), (7,0), (7,0), (7,0), (6,0), (21,0), (4,0), (8,0), (9,0), (7,0), (20,0), (11,0), (0,3), (10,0), (12,0), (6,0), (5,0), (9,0), (9,0), (11,0), (13,0), (9,0), (13,0), (7,0), (0,3), (7,0), (10,0), (11,0), (11,0), (16,0), (6,0), (11,0), (7,0), (7,0), (12,0), (6,0), (20,0), (4,0), (7,0), (0,3), (7,0), (21,0), (7,0), (18,0), (12,0), (6,0), (10,0), (10,0), (9,0), (7,0), (13,0), (9,0), (7,0), (12,0), (6,0), (7,0), (23,0), (13,0), (5,0), (0,3), (0,3)] (by decide)

private lemma h_32_16 : KRProp 32 16 :=
  checkKR_sound 32 16 [(3,2), (5,1), (17,1), (19,1), (23,1), (29,1), (31,1)] [(6,0), (8,0), (7,0), (6,0), (11,0), (6,0), (7,0), (7,0), (18,0), (10,0), (11,0), (20,0), (19,0), (8,0), (8,0), (13,0), (12,0), (19,0), (6,0), (24,0), (7,0), (12,0), (4,0), (8,0), (24,0), (8,0), (8,0), (10,0), (12,0), (8,0), (7,0), (6,0), (8,0), (25,0), (24,0), (7,0), (6,0), (4,0), (6,0), (11,0), (10,0), (8,0), (6,0), (10,0), (7,0), (12,0), (7,0), (13,0), (11,0), (2,0), (18,0), (8,0), (12,0), (24,0), (11,0), (4,0), (11,0), (6,0), (8,0), (7,0), (10,0), (21,0), (8,0), (0,3), (2,0), (7,0), (0,7), (8,0), (0,173), (8,0), (26,0), (8,0), (12,0), (4,0), (7,0), (10,0), (19,0), (12,0), (8,0), (19,0), (22,0), (7,0), (12,0), (4,0), (2,0), (11,0), (10,0), (0,11), (12,0), (8,0), (11,0), (13,0), (20,0), (3,0), (6,0), (4,0), (9,0), (8,0), (6,0), (10,0), (8,0), (6,0), (12,0), (10,0), (8,0), (14,0), (20,0), (6,0), (28,0), (7,0), (8,0), (4,0), (12,0), (8,0), (1,3), (11,0), (8,0), (7,0), (13,0), (10,0), (11,0), (26,0), (8,0), (8,0), (7,0), (18,0), (22,0), (5,0), (9,0), (10,0), (8,0), (11,0), (12,0), (11,0), (11,0), (0,5), (7,0), (6,0), (10,0), (10,0), (12,0), (14,0), (10,0), (14,0), (8,0), (0,109), (8,0), (24,0), (12,0), (12,0), (0,17), (19,0), (0,3), (8,0), (7,0), (14,0), (7,0), (21,0), (6,0), (8,0), (7,0), (8,0), (22,0), (8,0), (4,0), (0,5), (7,0), (11,0), (11,0), (10,0), (8,0), (14,0), (22,0), (8,0), (0,13), (7,0), (5,0), (7,0), (14,0), (12,0), (1,3), (11,0)] (by decide)

private lemma h_32_17 : KRProp 32 17 :=
  checkKR_sound 32 17 [(3,3), (5,2), (19,1), (23,1), (29,1), (31,1)] [(13,0), (8,0), (5,0), (0,7), (11,0), (5,0), (2,0), (3,0), (7,0), (11,0), (12,0), (9,0), (7,0), (5,0), (13,0), (7,0), (15,0), (5,0), (9,0), (7,0), (5,0), (19,0), (5,0), (3,0), (6,0), (11,0), (9,0), (21,0), (4,0), (8,0), (5,0), (1,0), (5,0), (11,0), (7,0), (21,0), (3,0), (10,0), (7,0), (1,5), (4,0), (8,0), (11,0), (5,0), (8,0), (11,0), (12,0), (19,0), (1,0), (12,0), (9,0), (13,0), (0,5), (8,0), (12,0), (5,0), (7,0), (2,0), (6,0), (5,0), (7,0), (14,0), (10,0), (3,0), (5,0), (15,0), (7,0), (9,0), (21,0), (5,0), (7,0), (5,0), (9,0), (6,0), (11,0), (5,0), (25,0), (5,0), (9,0), (7,0), (11,0), (9,0), (7,0), (1,0), (8,0), (11,0), (5,0), (13,0), (5,0), (9,0), (12,0), (7,0), (11,0), (22,0), (3,0), (7,0), (7,0), (15,0), (5,0), (4,0), (8,0), (7,0), (21,0), (14,0), (7,0), (10,0), (5,0), (9,0), (13,0), (13,0), (5,0), (0,13), (9,0), (9,0), (5,0), (5,0), (9,0), (16,0), (11,0), (8,0), (5,0), (11,0), (9,0), (5,0), (10,0), (19,0), (5,0), (6,0), (5,0), (15,0), (12,0), (11,0), (11,0), (12,0), (11,0), (8,0), (5,0), (7,0), (5,0), (11,0), (9,0), (15,0), (7,0), (19,0), (11,0), (9,0), (25,0), (11,0), (11,0), (0,13), (5,0), (7,0), (11,0), (11,0), (9,0), (9,0), (23,0), (7,0), (5,0), (8,0), (10,0), (6,0), (20,0), (5,0), (7,0), (0,269), (5,0), (21,0), (5,0), (9,0), (5,0), (5,0), (9,0), (0,3), (7,0), (8,0), (5,0), (12,0), (5,0), (11,0), (12,0)] (by decide)

private lemma h_32_18 : KRProp 32 18 :=
  checkKR_sound 32 18 [(3,1), (5,2), (7,1), (19,1), (23,1), (29,1), (31,1)] [(6,0), (11,0), (11,0), (2,0), (6,0), (2,0), (8,0), (3,0), (2,0), (6,0), (2,0), (6,0), (12,0), (8,0), (2,0), (6,0), (16,0), (2,0), (6,0), (3,0), (7,0), (8,0), (4,0), (2,0), (6,0), (13,0), (3,0), (2,0), (6,0), (2,0), (6,0), (22,0), (4,0), (8,0), (2,0), (2,0), (6,0), (7,0), (11,0), (2,0), (2,0), (6,0), (13,0), (10,0), (4,0), (6,0), (2,0), (6,0), (9,0), (9,0), (9,0), (14,0), (2,0), (6,0), (0,7), (6,0), (2,0), (10,0), (2,0), (6,0), (2,0), (10,0), (2,0), (4,0), (8,0), (10,0), (2,0), (6,0), (2,0), (2,0), (8,0), (24,0), (2,0), (6,0), (2,0), (6,0), (10,0), (8,0), (2,0), (2,0), (2,0), (4,0), (25,0), (6,0), (2,0), (6,0), (6,0), (10,0), (21,0), (2,0), (4,0), (2,0), (6,0), (13,0), (9,0), (2,0), (6,0), (2,0), (2,0), (8,0), (22,0), (2,0), (6,0), (2,0), (6,0), (6,0), (8,0), (2,0), (6,0), (6,0), (6,0), (2,0), (6,0), (0,17), (12,0), (10,0), (4,0), (2,0), (6,0), (11,0), (10,0), (2,0), (10,0), (2,0), (6,0), (16,0), (0,3), (11,0), (2,0), (2,0), (6,0), (1,3), (9,0), (10,0), (2,0), (2,0), (6,0), (6,0), (8,0), (4,0), (10,0), (2,0), (6,0), (25,0), (15,0), (10,0), (9,0), (2,0), (6,0), (12,0), (10,0), (2,0), (9,0), (2,0), (6,0), (8,0), (0,3), (2,0), (6,0), (7,0), (24,0), (2,0), (6,0), (2,0), (2,0), (6,0), (8,0), (2,0), (6,0), (2,0), (6,0), (0,877), (8,0), (2,0), (6,0), (2,0), (4,0), (11,0), (10,0), (2,0), (6,0)] (by decide)

private lemma h_32_19 : KRProp 32 19 :=
  checkKR_sound 32 19 [(3,1), (5,2), (7,1), (13,1), (23,1), (29,1), (31,1)] [(1,0), (5,0), (12,0), (14,0), (7,0), (7,0), (6,0), (9,0), (3,0), (6,0), (6,0), (7,0), (5,0), (22,0), (6,0), (7,0), (7,0), (7,0), (7,0), (4,0), (3,0), (5,0), (0,5), (15,0), (7,0), (5,0), (4,0), (8,0), (3,0), (6,0), (4,0), (23,0), (14,0), (5,0), (5,0), (6,0), (7,0), (5,0), (10,0), (3,0), (4,0), (7,0), (0,7), (4,0), (5,0), (7,0), (11,0), (7,0), (5,0), (10,0), (3,0), (3,0), (6,0), (1,0), (11,0), (6,0), (5,0), (3,0), (6,0), (7,0), (5,0), (9,0), (3,0), (5,0), (9,0), (11,0), (21,0), (7,0), (7,0), (3,0), (5,0), (10,0), (7,0), (7,0), (6,0), (7,0), (5,0), (4,0), (6,0), (7,0), (3,0), (7,0), (5,0), (4,0), (6,0), (6,0), (7,0), (11,0), (22,0), (4,0), (5,0), (3,0), (7,0), (5,0), (10,0), (15,0), (7,0), (6,0), (7,0), (3,0), (9,0), (6,0), (7,0), (6,0), (7,0), (5,0), (10,0), (6,0), (7,0), (7,0), (7,0), (6,0), (7,0), (17,0), (13,0), (5,0), (13,0), (6,0), (7,0), (5,0), (11,0), (5,0), (3,0), (4,0), (7,0), (6,0), (4,0), (5,0), (7,0), (6,0), (5,0), (5,0), (7,0), (5,0), (3,0), (9,0), (7,0), (4,0), (9,0), (5,0), (7,0), (13,0), (7,0), (5,0), (10,0), (3,0), (11,0), (6,0), (7,0), (5,0), (0,53), (5,0), (3,0), (6,0), (7,0), (5,0), (0,17), (3,0), (7,0), (8,0), (25,0), (15,0), (7,0), (12,0), (3,0), (5,0), (9,0), (11,0), (7,0), (6,0), (7,0), (4,0), (10,0), (6,0), (4,0), (3,0), (7,0), (5,0), (14,0), (6,0), (7,0)] (by decide)

private lemma h_32_20 : KRProp 32 20 :=
  checkKR_sound 32 20 [(3,2), (5,1), (7,1), (13,1), (23,1), (29,1), (31,1)] [(4,0), (6,0), (6,0), (16,0), (8,0), (8,0), (4,0), (10,0), (29,0), (6,0), (12,0), (8,0), (2,0), (6,0), (14,0), (17,0), (8,0), (4,0), (4,0), (8,0), (22,0), (6,0), (6,0), (8,0), (16,0), (8,0), (5,0), (9,0), (4,0), (4,0), (7,0), (8,0), (17,0), (6,0), (6,0), (4,0), (7,0), (8,0), (27,0), (4,0), (2,0), (10,0), (8,0), (4,0), (6,0), (8,0), (4,0), (12,0), (8,0), (10,0), (4,0), (4,0), (11,0), (7,0), (2,0), (28,0), (6,0), (4,0), (7,0), (7,0), (8,0), (10,0), (4,0), (6,0), (11,0), (4,0), (12,0), (8,0), (6,0), (4,0), (5,0), (6,0), (14,0), (16,0), (7,0), (8,0), (4,0), (6,0), (5,0), (15,0), (4,0), (7,0), (11,0), (6,0), (5,0), (6,0), (8,0), (8,0), (12,0), (4,0), (17,0), (4,0), (8,0), (11,0), (6,0), (10,0), (6,0), (7,0), (8,0), (4,0), (4,0), (0,5), (12,0), (7,0), (5,0), (4,0), (6,0), (16,0), (27,0), (8,0), (8,0), (4,0), (12,0), (8,0), (18,0), (6,0), (14,0), (8,0), (7,0), (8,0), (10,0), (16,0), (4,0), (7,0), (7,0), (8,0), (4,0), (6,0), (8,0), (4,0), (7,0), (6,0), (7,0), (4,0), (4,0), (11,0), (18,0), (4,0), (15,0), (6,0), (8,0), (4,0), (14,0), (6,0), (0,5), (4,0), (5,0), (10,0), (7,0), (8,0), (12,0), (6,0), (4,0), (7,0), (7,0), (8,0), (15,0), (4,0), (8,0), (8,0), (9,0), (10,0), (12,0), (13,0), (4,0), (12,0), (6,0), (10,0), (13,0), (7,0), (4,0), (8,0), (12,0), (0,5), (4,0), (4,0), (7,0), (11,0), (6,0), (15,0), (0,5)] (by decide)

private lemma h_32_21 : KRProp 32 21 :=
  checkKR_sound 32 21 [(3,1), (5,1), (11,1), (13,1), (23,1), (29,1), (31,1)] [(6,0), (5,0), (10,0), (9,0), (13,0), (0,3), (5,0), (3,0), (5,0), (5,0), (6,0), (5,0), (11,0), (5,0), (5,0), (6,0), (3,0), (10,0), (15,0), (5,0), (11,0), (5,0), (10,0), (5,0), (10,0), (5,0), (5,0), (11,0), (5,0), (9,0), (10,0), (1,0), (10,0), (5,0), (5,0), (3,0), (5,0), (8,0), (10,0), (5,0), (5,0), (7,0), (5,0), (13,0), (10,0), (5,0), (2,0), (11,0), (5,0), (12,0), (7,0), (6,0), (8,0), (3,0), (5,0), (24,0), (7,0), (11,0), (5,0), (10,0), (7,0), (3,0), (10,0), (5,0), (9,0), (5,0), (0,3), (9,0), (9,0), (5,0), (13,0), (9,0), (9,0), (5,0), (3,0), (5,0), (9,0), (10,0), (5,0), (4,0), (5,0), (5,0), (11,0), (5,0), (5,0), (10,0), (0,3), (5,0), (15,0), (5,0), (5,0), (5,0), (10,0), (10,0), (6,0), (0,5), (6,0), (5,0), (12,0), (5,0), (8,0), (5,0), (16,0), (5,0), (13,0), (10,0), (0,3), (5,0), (13,0), (5,0), (5,0), (5,0), (5,0), (13,0), (11,0), (8,0), (6,0), (5,0), (0,3)] (by decide)

private lemma h_32_22 : KRProp 32 22 :=
  checkKR_sound 32 22 [(3,1), (5,2), (13,1), (23,1), (29,1), (31,1)] [(4,0), (10,0), (2,0), (7,0), (9,0), (18,0), (7,0), (6,0), (12,0), (2,0), (6,0), (11,0), (16,0), (6,0), (12,0), (2,0), (7,0), (6,0), (6,0), (6,0), (2,0), (7,0), (11,0), (6,0), (6,0), (4,0), (2,0), (7,0), (6,0), (4,0), (2,0), (7,0), (6,0), (6,0), (6,0), (13,0), (2,0), (7,0), (6,0), (1,3), (8,0), (2,0), (6,0), (6,0), (8,0), (6,0), (10,0), (2,0), (7,0), (6,0), (14,0), (10,0), (10,0), (6,0), (4,0), (2,0), (6,0), (8,0), (6,0), (6,0), (12,0), (2,0), (7,0), (6,0), (6,0), (6,0), (6,0), (2,0), (7,0), (11,0), (9,0), (6,0), (7,0), (2,0), (7,0), (6,0), (14,0), (2,0), (7,0), (6,0), (14,0), (6,0), (6,0), (2,0), (7,0), (6,0), (10,0)] (by decide)

private lemma h_32_23 : KRProp 32 23 :=
  checkKR_sound 32 23 [(3,3), (5,2), (13,1), (29,1), (31,1)] [(5,0), (3,0), (5,0), (8,0), (16,0), (17,0), (7,0), (2,0), (10,0), (1,0), (5,0), (8,0), (7,0), (11,0), (3,0), (11,0), (7,0), (5,0), (5,0), (7,0), (7,0), (8,0), (1,0), (4,0), (8,0), (5,0), (18,0), (7,0), (7,0), (5,0), (3,0), (7,0), (5,0), (11,0), (10,0), (15,0), (8,0), (1,0), (11,0), (11,0), (5,0), (7,0), (6,0), (8,0), (3,0), (5,0), (7,0), (9,0), (0,7), (13,0), (4,0), (11,0), (7,0), (10,0), (7,0), (4,0), (5,0), (8,0), (7,0), (5,0), (10,0), (9,0), (9,0), (7,0), (5,0), (4,0), (7,0), (8,0), (8,0), (5,0), (11,0), (8,0), (5,0), (11,0), (7,0), (10,0), (5,0), (11,0), (7,0), (8,0), (15,0), (11,0), (0,3), (5,0), (5,0), (9,0)] (by decide)

private lemma h_32_24 : KRProp 32 24 :=
  checkKR_sound 32 24 [(3,2), (5,2), (13,1), (29,1), (31,1)] [(8,0), (9,0), (9,0), (12,0), (8,0), (4,0), (2,0), (10,0), (8,0), (4,0), (4,0), (8,0), (6,0), (8,0), (8,0), (9,0), (5,0), (9,0), (8,0), (8,0), (8,0), (15,0), (4,0), (6,0), (12,0), (16,0), (4,0), (2,0), (18,0), (6,0), (16,0), (6,0), (4,0), (8,0), (10,0), (9,0), (5,0), (12,0), (8,0), (8,0), (5,0), (15,0), (4,0), (6,0), (12,0), (10,0), (8,0), (6,0), (8,0), (9,0), (4,0), (12,0), (0,3), (18,0), (8,0), (11,0), (14,0), (8,0), (9,0), (16,0), (4,0), (6,0), (12,0)] (by decide)

private lemma h_32_25 : KRProp 32 25 :=
  checkKR_sound 32 25 [(3,2), (7,1), (13,1), (29,1), (31,1)] [(16,0), (13,0), (9,0), (9,0), (3,0), (7,0), (9,0), (7,0), (5,0), (9,0), (4,0), (9,0), (9,0), (16,0), (8,0), (4,0), (7,0), (19,0), (9,0), (4,0), (7,0), (11,0), (6,0), (13,0), (9,0), (9,0), (10,0), (9,0), (11,0), (9,0), (7,0), (11,0), (13,0), (4,0), (5,0), (10,0), (15,0), (11,0), (4,0), (7,0)] (by decide)

private lemma h_32_26 : KRProp 32 26 :=
  checkKR_sound 32 26 [(3,3), (7,1), (29,1), (31,1)] [(2,0), (13,0), (10,0), (6,0), (2,0), (2,0), (10,0), (8,0), (8,0), (2,0), (10,0), (10,0), (16,0), (5,0), (2,0), (14,0), (12,0), (10,0), (8,0), (2,0), (2,0), (14,0), (8,0), (6,0)] (by decide)

private lemma h_32_27 : KRProp 32 27 :=
  checkKR_sound 32 27 [(5,1), (7,1), (29,1), (31,1)] [(7,0), (5,0), (3,0), (7,0), (7,0), (5,0), (5,0), (11,0), (11,0), (3,0), (7,0)] (by decide)

private lemma h_32_28 : KRProp 32 28 :=
  checkKR_sound 32 28 [(5,1), (29,1), (31,1)] [(6,0), (4,0), (5,0), (4,0)] (by decide)

private lemma h_32_29 : KRProp 32 29 :=
  checkKR_sound 32 29 [(3,1), (5,1), (31,1)] [(15,0), (5,0), (3,0)] (by decide)

private lemma h_32_30 : KRProp 32 30 :=
  checkKR_sound 32 30 [(31,1)] [] (by decide)

private lemma h_32_31 : KRProp 32 31 :=
  checkKR_sound 32 31 [] [] (by decide)

end Certs

private lemma hk_7 {r : ℕ} (hr : r < 7) : KRProp 7 r := by
  interval_cases r
  · exact h_7_0
  · exact h_7_1
  · exact h_7_2
  · exact h_7_3
  · exact h_7_4
  · exact h_7_5
  · exact h_7_6

private lemma hk_8 {r : ℕ} (hr : r < 8) : KRProp 8 r := by
  interval_cases r
  · exact h_8_0
  · exact h_8_1
  · exact h_8_2
  · exact h_8_3
  · exact h_8_4
  · exact h_8_5
  · exact h_8_6
  · exact h_8_7

private lemma hk_9 {r : ℕ} (hr : r < 9) : KRProp 9 r := by
  interval_cases r
  · exact h_9_0
  · exact h_9_1
  · exact h_9_2
  · exact h_9_3
  · exact h_9_4
  · exact h_9_5
  · exact h_9_6
  · exact h_9_7
  · exact h_9_8

private lemma hk_10 {r : ℕ} (hr : r < 10) : KRProp 10 r := by
  interval_cases r
  · exact h_10_0
  · exact h_10_1
  · exact h_10_2
  · exact h_10_3
  · exact h_10_4
  · exact h_10_5
  · exact h_10_6
  · exact h_10_7
  · exact h_10_8
  · exact h_10_9

private lemma hk_11 {r : ℕ} (hr : r < 11) : KRProp 11 r := by
  interval_cases r
  · exact h_11_0
  · exact h_11_1
  · exact h_11_2
  · exact h_11_3
  · exact h_11_4
  · exact h_11_5
  · exact h_11_6
  · exact h_11_7
  · exact h_11_8
  · exact h_11_9
  · exact h_11_10

private lemma hk_12 {r : ℕ} (hr : r < 12) : KRProp 12 r := by
  interval_cases r
  · exact h_12_0
  · exact h_12_1
  · exact h_12_2
  · exact h_12_3
  · exact h_12_4
  · exact h_12_5
  · exact h_12_6
  · exact h_12_7
  · exact h_12_8
  · exact h_12_9
  · exact h_12_10
  · exact h_12_11

private lemma hk_13 {r : ℕ} (hr : r < 13) : KRProp 13 r := by
  interval_cases r
  · exact h_13_0
  · exact h_13_1
  · exact h_13_2
  · exact h_13_3
  · exact h_13_4
  · exact h_13_5
  · exact h_13_6
  · exact h_13_7
  · exact h_13_8
  · exact h_13_9
  · exact h_13_10
  · exact h_13_11
  · exact h_13_12

private lemma hk_14 {r : ℕ} (hr : r < 14) : KRProp 14 r := by
  interval_cases r
  · exact h_14_0
  · exact h_14_1
  · exact h_14_2
  · exact h_14_3
  · exact h_14_4
  · exact h_14_5
  · exact h_14_6
  · exact h_14_7
  · exact h_14_8
  · exact h_14_9
  · exact h_14_10
  · exact h_14_11
  · exact h_14_12
  · exact h_14_13

private lemma hk_15 {r : ℕ} (hr : r < 15) : KRProp 15 r := by
  interval_cases r
  · exact h_15_0
  · exact h_15_1
  · exact h_15_2
  · exact h_15_3
  · exact h_15_4
  · exact h_15_5
  · exact h_15_6
  · exact h_15_7
  · exact h_15_8
  · exact h_15_9
  · exact h_15_10
  · exact h_15_11
  · exact h_15_12
  · exact h_15_13
  · exact h_15_14

private lemma hk_16 {r : ℕ} (hr : r < 16) : KRProp 16 r := by
  interval_cases r
  · exact h_16_0
  · exact h_16_1
  · exact h_16_2
  · exact h_16_3
  · exact h_16_4
  · exact h_16_5
  · exact h_16_6
  · exact h_16_7
  · exact h_16_8
  · exact h_16_9
  · exact h_16_10
  · exact h_16_11
  · exact h_16_12
  · exact h_16_13
  · exact h_16_14
  · exact h_16_15

private lemma hk_17 {r : ℕ} (hr : r < 17) : KRProp 17 r := by
  interval_cases r
  · exact h_17_0
  · exact h_17_1
  · exact h_17_2
  · exact h_17_3
  · exact h_17_4
  · exact h_17_5
  · exact h_17_6
  · exact h_17_7
  · exact h_17_8
  · exact h_17_9
  · exact h_17_10
  · exact h_17_11
  · exact h_17_12
  · exact h_17_13
  · exact h_17_14
  · exact h_17_15
  · exact h_17_16

private lemma hk_18 {r : ℕ} (hr : r < 18) : KRProp 18 r := by
  interval_cases r
  · exact h_18_0
  · exact h_18_1
  · exact h_18_2
  · exact h_18_3
  · exact h_18_4
  · exact h_18_5
  · exact h_18_6
  · exact h_18_7
  · exact h_18_8
  · exact h_18_9
  · exact h_18_10
  · exact h_18_11
  · exact h_18_12
  · exact h_18_13
  · exact h_18_14
  · exact h_18_15
  · exact h_18_16
  · exact h_18_17

private lemma hk_19 {r : ℕ} (hr : r < 19) : KRProp 19 r := by
  interval_cases r
  · exact h_19_0
  · exact h_19_1
  · exact h_19_2
  · exact h_19_3
  · exact h_19_4
  · exact h_19_5
  · exact h_19_6
  · exact h_19_7
  · exact h_19_8
  · exact h_19_9
  · exact h_19_10
  · exact h_19_11
  · exact h_19_12
  · exact h_19_13
  · exact h_19_14
  · exact h_19_15
  · exact h_19_16
  · exact h_19_17
  · exact h_19_18

private lemma hk_20 {r : ℕ} (hr : r < 20) : KRProp 20 r := by
  interval_cases r
  · exact h_20_0
  · exact h_20_1
  · exact h_20_2
  · exact h_20_3
  · exact h_20_4
  · exact h_20_5
  · exact h_20_6
  · exact h_20_7
  · exact h_20_8
  · exact h_20_9
  · exact h_20_10
  · exact h_20_11
  · exact h_20_12
  · exact h_20_13
  · exact h_20_14
  · exact h_20_15
  · exact h_20_16
  · exact h_20_17
  · exact h_20_18
  · exact h_20_19

private lemma hk_21 {r : ℕ} (hr : r < 21) : KRProp 21 r := by
  interval_cases r
  · exact h_21_0
  · exact h_21_1
  · exact h_21_2
  · exact h_21_3
  · exact h_21_4
  · exact h_21_5
  · exact h_21_6
  · exact h_21_7
  · exact h_21_8
  · exact h_21_9
  · exact h_21_10
  · exact h_21_11
  · exact h_21_12
  · exact h_21_13
  · exact h_21_14
  · exact h_21_15
  · exact h_21_16
  · exact h_21_17
  · exact h_21_18
  · exact h_21_19
  · exact h_21_20

private lemma hk_22 {r : ℕ} (hr : r < 22) : KRProp 22 r := by
  interval_cases r
  · exact h_22_0
  · exact h_22_1
  · exact h_22_2
  · exact h_22_3
  · exact h_22_4
  · exact h_22_5
  · exact h_22_6
  · exact h_22_7
  · exact h_22_8
  · exact h_22_9
  · exact h_22_10
  · exact h_22_11
  · exact h_22_12
  · exact h_22_13
  · exact h_22_14
  · exact h_22_15
  · exact h_22_16
  · exact h_22_17
  · exact h_22_18
  · exact h_22_19
  · exact h_22_20
  · exact h_22_21

private lemma hk_23 {r : ℕ} (hr : r < 23) : KRProp 23 r := by
  interval_cases r
  · exact h_23_0
  · exact h_23_1
  · exact h_23_2
  · exact h_23_3
  · exact h_23_4
  · exact h_23_5
  · exact h_23_6
  · exact h_23_7
  · exact h_23_8
  · exact h_23_9
  · exact h_23_10
  · exact h_23_11
  · exact h_23_12
  · exact h_23_13
  · exact h_23_14
  · exact h_23_15
  · exact h_23_16
  · exact h_23_17
  · exact h_23_18
  · exact h_23_19
  · exact h_23_20
  · exact h_23_21
  · exact h_23_22

private lemma hk_24 {r : ℕ} (hr : r < 24) : KRProp 24 r := by
  interval_cases r
  · exact h_24_0
  · exact h_24_1
  · exact h_24_2
  · exact h_24_3
  · exact h_24_4
  · exact h_24_5
  · exact h_24_6
  · exact h_24_7
  · exact h_24_8
  · exact h_24_9
  · exact h_24_10
  · exact h_24_11
  · exact h_24_12
  · exact h_24_13
  · exact h_24_14
  · exact h_24_15
  · exact h_24_16
  · exact h_24_17
  · exact h_24_18
  · exact h_24_19
  · exact h_24_20
  · exact h_24_21
  · exact h_24_22
  · exact h_24_23

private lemma hk_25 {r : ℕ} (hr : r < 25) : KRProp 25 r := by
  interval_cases r
  · exact h_25_0
  · exact h_25_1
  · exact h_25_2
  · exact h_25_3
  · exact h_25_4
  · exact h_25_5
  · exact h_25_6
  · exact h_25_7
  · exact h_25_8
  · exact h_25_9
  · exact h_25_10
  · exact h_25_11
  · exact h_25_12
  · exact h_25_13
  · exact h_25_14
  · exact h_25_15
  · exact h_25_16
  · exact h_25_17
  · exact h_25_18
  · exact h_25_19
  · exact h_25_20
  · exact h_25_21
  · exact h_25_22
  · exact h_25_23
  · exact h_25_24

private lemma hk_26 {r : ℕ} (hr : r < 26) : KRProp 26 r := by
  interval_cases r
  · exact h_26_0
  · exact h_26_1
  · exact h_26_2
  · exact h_26_3
  · exact h_26_4
  · exact h_26_5
  · exact h_26_6
  · exact h_26_7
  · exact h_26_8
  · exact h_26_9
  · exact h_26_10
  · exact h_26_11
  · exact h_26_12
  · exact h_26_13
  · exact h_26_14
  · exact h_26_15
  · exact h_26_16
  · exact h_26_17
  · exact h_26_18
  · exact h_26_19
  · exact h_26_20
  · exact h_26_21
  · exact h_26_22
  · exact h_26_23
  · exact h_26_24
  · exact h_26_25

private lemma hk_27 {r : ℕ} (hr : r < 27) : KRProp 27 r := by
  interval_cases r
  · exact h_27_0
  · exact h_27_1
  · exact h_27_2
  · exact h_27_3
  · exact h_27_4
  · exact h_27_5
  · exact h_27_6
  · exact h_27_7
  · exact h_27_8
  · exact h_27_9
  · exact h_27_10
  · exact h_27_11
  · exact h_27_12
  · exact h_27_13
  · exact h_27_14
  · exact h_27_15
  · exact h_27_16
  · exact h_27_17
  · exact h_27_18
  · exact h_27_19
  · exact h_27_20
  · exact h_27_21
  · exact h_27_22
  · exact h_27_23
  · exact h_27_24
  · exact h_27_25
  · exact h_27_26

private lemma hk_28 {r : ℕ} (hr : r < 28) : KRProp 28 r := by
  interval_cases r
  · exact h_28_0
  · exact h_28_1
  · exact h_28_2
  · exact h_28_3
  · exact h_28_4
  · exact h_28_5
  · exact h_28_6
  · exact h_28_7
  · exact h_28_8
  · exact h_28_9
  · exact h_28_10
  · exact h_28_11
  · exact h_28_12
  · exact h_28_13
  · exact h_28_14
  · exact h_28_15
  · exact h_28_16
  · exact h_28_17
  · exact h_28_18
  · exact h_28_19
  · exact h_28_20
  · exact h_28_21
  · exact h_28_22
  · exact h_28_23
  · exact h_28_24
  · exact h_28_25
  · exact h_28_26
  · exact h_28_27

private lemma hk_29 {r : ℕ} (hr : r < 29) : KRProp 29 r := by
  interval_cases r
  · exact h_29_0
  · exact h_29_1
  · exact h_29_2
  · exact h_29_3
  · exact h_29_4
  · exact h_29_5
  · exact h_29_6
  · exact h_29_7
  · exact h_29_8
  · exact h_29_9
  · exact h_29_10
  · exact h_29_11
  · exact h_29_12
  · exact h_29_13
  · exact h_29_14
  · exact h_29_15
  · exact h_29_16
  · exact h_29_17
  · exact h_29_18
  · exact h_29_19
  · exact h_29_20
  · exact h_29_21
  · exact h_29_22
  · exact h_29_23
  · exact h_29_24
  · exact h_29_25
  · exact h_29_26
  · exact h_29_27
  · exact h_29_28

private lemma hk_30 {r : ℕ} (hr : r < 30) : KRProp 30 r := by
  interval_cases r
  · exact h_30_0
  · exact h_30_1
  · exact h_30_2
  · exact h_30_3
  · exact h_30_4
  · exact h_30_5
  · exact h_30_6
  · exact h_30_7
  · exact h_30_8
  · exact h_30_9
  · exact h_30_10
  · exact h_30_11
  · exact h_30_12
  · exact h_30_13
  · exact h_30_14
  · exact h_30_15
  · exact h_30_16
  · exact h_30_17
  · exact h_30_18
  · exact h_30_19
  · exact h_30_20
  · exact h_30_21
  · exact h_30_22
  · exact h_30_23
  · exact h_30_24
  · exact h_30_25
  · exact h_30_26
  · exact h_30_27
  · exact h_30_28
  · exact h_30_29

private lemma hk_31 {r : ℕ} (hr : r < 31) : KRProp 31 r := by
  interval_cases r
  · exact h_31_0
  · exact h_31_1
  · exact h_31_2
  · exact h_31_3
  · exact h_31_4
  · exact h_31_5
  · exact h_31_6
  · exact h_31_7
  · exact h_31_8
  · exact h_31_9
  · exact h_31_10
  · exact h_31_11
  · exact h_31_12
  · exact h_31_13
  · exact h_31_14
  · exact h_31_15
  · exact h_31_16
  · exact h_31_17
  · exact h_31_18
  · exact h_31_19
  · exact h_31_20
  · exact h_31_21
  · exact h_31_22
  · exact h_31_23
  · exact h_31_24
  · exact h_31_25
  · exact h_31_26
  · exact h_31_27
  · exact h_31_28
  · exact h_31_29
  · exact h_31_30

private lemma hk_32 {r : ℕ} (hr : r < 32) : KRProp 32 r := by
  interval_cases r
  · exact h_32_0
  · exact h_32_1
  · exact h_32_2
  · exact h_32_3
  · exact h_32_4
  · exact h_32_5
  · exact h_32_6
  · exact h_32_7
  · exact h_32_8
  · exact h_32_9
  · exact h_32_10
  · exact h_32_11
  · exact h_32_12
  · exact h_32_13
  · exact h_32_14
  · exact h_32_15
  · exact h_32_16
  · exact h_32_17
  · exact h_32_18
  · exact h_32_19
  · exact h_32_20
  · exact h_32_21
  · exact h_32_22
  · exact h_32_23
  · exact h_32_24
  · exact h_32_25
  · exact h_32_26
  · exact h_32_27
  · exact h_32_28
  · exact h_32_29
  · exact h_32_30
  · exact h_32_31

/-! ### Part 4: Main theorems -/

/-- Exact frontier form matching `Erdos1094.erdos_1094.R1.H1.R1.H1.R1.H2` for `7 ≤ k ≤ 32`. -/
theorem no_exc_k7_32_core (k r q : ℕ) (hk7 : 7 ≤ k) (hk32 : k ≤ 32) (hr : r < k)
    (hq_dvd : q ∣ (k - 1).choose r) (hkq : k ≤ q) :
    let n := k * q + r
    ¬ (∀ i < k,
      let L := (n - i) / (n - i).gcd (k * (k - 1).choose i)
      L = 1 ∨ L.Prime ∧ q < L) := by
  have hall : KRProp k r := by
    interval_cases k
    · exact hk_7 hr
    · exact hk_8 hr
    · exact hk_9 hr
    · exact hk_10 hr
    · exact hk_11 hr
    · exact hk_12 hr
    · exact hk_13 hr
    · exact hk_14 hr
    · exact hk_15 hr
    · exact hk_16 hr
    · exact hk_17 hr
    · exact hk_18 hr
    · exact hk_19 hr
    · exact hk_20 hr
    · exact hk_21 hr
    · exact hk_22 hr
    · exact hk_23 hr
    · exact hk_24 hr
    · exact hk_25 hr
    · exact hk_26 hr
    · exact hk_27 hr
    · exact hk_28 hr
    · exact hk_29 hr
    · exact hk_30 hr
    · exact hk_31 hr
    · exact hk_32 hr
  dsimp only
  intro hL
  obtain ⟨i, hi, hnot⟩ := hall q hkq hq_dvd
  exact hnot (hL i hi)

/-- Direct `Erdos1094` theorem: no `(n, k)` with `7 ≤ k ≤ 32` and `k² ≤ n` satisfies
`(n.choose k).minFac > max (n / k) k`. -/
theorem no_exc_k7_32 (n k : ℕ) (hk7 : 7 ≤ k) (hk32 : k ≤ 32) (hksq : k * k ≤ n) :
    ¬ (n.choose k).minFac > max (n / k) k := by
  intro hmin
  have hk : 0 < k := by omega
  set q := n / k
  set r := n % k
  have hkq : k ≤ q := (Nat.le_div_iff_mul_le hk).mpr hksq
  have hr : r < k := Nat.mod_lt n hk
  have hn_eq : k * q + r = n := by
    have := Nat.div_add_mod n k
    omega
  have hq_min : q < (n.choose k).minFac := (le_max_left q k).trans_lt hmin
  -- Step 1: q ∣ (k - 1).choose r.
  have hq_dvd : q ∣ (k - 1).choose r := by
    have hkC := (Nat.coprime_of_lt_minFac hk.ne' (hkq.trans_lt hq_min)).symm
    have hqC := (Nat.coprime_of_lt_minFac (by omega : q ≠ 0) hq_min).symm
    have hcop := hkC.mul_left hqC
    have hm : n - r ∣ n.choose k * (k * (k - 1).choose r) :=
      (marked_binomial n k r hr) ▸ dvd_mul_right _ _
    rw [show n - r = k * q by omega] at hm
    exact Nat.dvd_of_mul_dvd_mul_left hk (hcop.dvd_mul_left.mp hm)
  -- Step 2: every cofactor L i is 1 or a prime > q.
  have hcap : n < (q + 1) ^ 2 := by
    have h1 : n < k * (q + 1) := by nlinarith
    have h2 : k * (q + 1) ≤ q * (q + 1) := Nat.mul_le_mul_right (q + 1) hkq
    nlinarith
  have hL : ∀ i < k,
      let L := (k * q + r - i) / (k * q + r - i).gcd (k * (k - 1).choose i)
      L = 1 ∨ L.Prime ∧ q < L := by
    intro i hi
    rw [hn_eq]
    have hx : 0 < n - i := by nlinarith
    have hdvd_C : (n - i) / (n - i).gcd (k * (k - 1).choose i) ∣ n.choose k :=
      cancels_from_mark hx ((marked_binomial n k i hi) ▸ dvd_mul_right _ _)
    have hL_pos : 0 < (n - i) / (n - i).gcd (k * (k - 1).choose i) :=
      Nat.div_pos (Nat.le_of_dvd hx (Nat.gcd_dvd_left _ _)) (Nat.gcd_pos_of_pos_left _ hx)
    have hL_le : (n - i) / (n - i).gcd (k * (k - 1).choose i) ≤ n :=
      (Nat.div_le_self _ _).trans (Nat.sub_le n i)
    exact small_or_prime hL_pos hdvd_C hq_min hL_le hcap
  exact no_exc_k7_32_core k r q hk7 hk32 hr hq_dvd hkq hL

#print axioms no_exc_k7_32_core
#print axioms no_exc_k7_32

end Erdos1094K7_32
