# Notes on Erdős 1094 (attempt 1, 2026-12-23)

Claim: for n >= 2k, lpf(C(n,k)) <= max(n/k, k), except for finitely many (n,k).

Basic fact used throughout (Kummer, units digit): for every prime p, if n mod p < k mod p then p | C(n,k).

## Computation (search.py, out.txt)
- For 4 <= k <= 90 and 2k <= n <= k^2 I did a full Kummer check of every prime p <= k. The exceptions found are
  (13,4),(14,4),(23,5),(44,8),(46,10),(47,10),(74,10),(94,10),(95,10),(47,11),(241,16),(284,28).
  Together with (7,3) and (62,6), which has n > k^2, these are the 14 known exceptions.
- Primes in (k/2,k] alone, via the units-digit test n mod p >= k-p, leave very few survivors. For k = 73 and k = 81 they leave none at all in [2k,k^2]. The survivor count jumps when the smallest prime above k/2 is far from k/2.

## Attacks and where each one failed
1. **Large sieve / Selberg sieve on the middle range.** A survivor must have n mod p in [k-p, p) for each p in (k/2,k], so about half the residues are removed for each prime. The large sieve gives the bound (N+Q^2)/L. With Q = k^A, L is only about (ck)^A/A!, so the bound grows with A. The sieve dimension is about p/2, and neither form of the large sieve handles that. DEAD.
2. **Gallagher's larger sieve.** It needs few allowed residues, but here nu(p) is about p/2. DEAD.
3. **Short-interval primes for the middle range (n = Ck).** For primes p in (k/2,k], p | C(n,k) when p lies in J_m = ((n-k)/(m-1), n/m] for some m with C < m < 2C. With m = floor(1.5C), J_m has length about 0.2k/C at height about 2k/3. By Baker–Harman–Pintz, for all sufficiently large k (not made explicit) there are no exceptions with 2k <= n <= c k^{1.475}. This unconditionally beats Jarosz's RH range (n up to k^{3/2}/log k) for large k.
   - Using primes p ~ k/j instead does not help: the relative interval length is always about k/n.
   - So this method stops near n ~ k^{1.5} even under RH.
   - I did NOT write this up as partial: it is a routine swap of prime-gap inputs and is probably superseded by item 4.
4. **Literature recollection (UNVERIFIED, no network).** I think the middle range is classical. Let g(k) be the least n > k+1 with lpf(C(n,k)) > k. I recall:
   - Erdős–Lacampagne–Selfridge 1993: g(k) > c k^2/log k.
   - Granville–Ramaré, Mathematika 43 (1996): g(k) >= exp(c sqrt(log^3 k / log log k)).
   - Konyagin, Mathematika 46 (1999): g(k) >= exp(c log^2 k).
   The method is exponential sums sum_p e(hn/p), which give equidistribution of {n/p}, so that some p <= k has {n/p} < {k/p}.
   If this is right, every exception with n <= k^2 has bounded k, and the real open part is n > k^2 (the Ecklund–Erdős–Selfridge conjecture that lpf <= n/k there). That would contradict prior_art.md's claim that "2k<=n<=k^2 is open". A future attempt with library access should check this first.
5. **Structure for n > k^2 (correct and elementary, but standard).** Suppose an exception has n > k^2. Write each block element n-j (0 <= j < k) as a_j b_j, where a_j is the (n/k)-smooth part.
   - Legendre exactness gives prod a_j = k!.
   - Each b_j is 1 or a single prime P_j > n/k, because b_j <= n < (n/k)^2.
   - If b_j > 1 then a_j <= k-1. Hence every element with k-smooth part >= k is fully smooth and divides lcm(1..k), since exactness caps v_p at e_p.
   - The multiple of k in the block is such an element. This gives n <= lcm(1..k)+k (Jarosz's bound).
   - Taking k prime or a prime power gives nothing more.
   - **Exception <=> (no carries for p <= k) AND every element of the block is (k-smooth part < k) x (prime > n/k), apart from the smooth elements, which divide L = lcm(1..k).**
6. **Attempted combinatorial lemma.** Claim: in any Legendre-exact window, at least eps*k elements have k-smooth part >= k. Then (n-k)^{eps k} <= k!, so n <= k^{1/eps}, and with Konyagin's bound this would contradict largeness and give finiteness.
   - The lemma fails heuristically. The residue space mod L has about e^k classes, and P(sp(m) < k) is about e^{-gamma} ~ 0.56 per element. So about e^k * 0.56^k = e^{0.42k} adversarial windows are expected in which all elements except O(1) have smooth part < k.
   - A mass count (sum of log a_j = log k!) gives no contradiction either: the smooth elements can carry all the mass.
   - So no purely local (CRT) contradiction exists. The obstruction is the "k-tuple of primes" condition, which cannot be refuted deterministically. DEAD as stated.
7. **Prime-pattern sieve for n > k^2.** Counting n <= X with all (n-j)/a_j prime only gives density zero, as Riasat already has. Finiteness needs the count to be < 1 uniformly in k, and the dimension-k sieve loses k! factors. DEAD.

## Best next ideas
- Verify item 4 (Konyagin and Granville–Ramaré). If true, the whole problem is the n > k^2 range, with exceptions forced to have n >= exp(c log^2 k).
- For n > k^2: n lies within k of a divisor M of L = lcm(1..k) with k | M and M > k^2. So for each k there are at most k*d(L) candidates. Try to show that some M+t (|t| < k) has a prime factor in (k, (M+t)/k]. For example, use M's huge smooth part to force sp(M+t) = sp(t) and then sieve the numbers (M+t)/t by primes in (k, n/k] jointly over t. A divisors-of-L-in-short-intervals bound might restrict M further.
