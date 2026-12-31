# Erdős #9 — notes (attempt 1, 2026-12-23)

Claim: A = odd n not of form p+2^a+2^b. Is the upper density of A positive? Open (see prior_art.md).
Result of this attempt: **none**. Below: attacks, where each failed, next ideas.

## Heuristic verdict: expect the answer to be NO (density 0), but a proof is far beyond current tools
- r(n) := #{(a,b,p)} ~ sigma(n) * c log n, where sigma(n) is a singular series.
  Define for a prime set P (orders dividing L) U_P(n) = fraction of (a,b) in (Z/L)^2 with no q in P dividing n-2^a-2^b,
  and sigma_z(n) = U_{P_z}(n) / prod_{q<=z}(1-1/q).
- **Fact (easy, checked):** sigma_z is a martingale in z w.r.t. n in Zhat (CRT independence: a new prime q kills each
  surviving pair with prob exactly 1/q). E sigma_z = 1. E sigma_z^2 = E_{pairs} prod_q(...) looks uniformly bounded,
  since P(q | 2^a+2^b-2^c-2^d) is about 1/q + O(1/ord_q 2). This is not proved carefully. So sigma_z -> sigma in L^2.
- Exceptions at scale x need sigma(n) <~ 1/log x. Positive upper density would need P(sigma <= eps) to stay >= c
  as eps -> 0, i.e. an atom at 0. The covered set {n: some finite covering} is OPEN in Zhat, so an atom at 0 coming
  from coverings <=> some finite covering exists <=> an AP of exceptions exists (and that already gives positive LOWER density).
- Known constructions (Yu: n = 0 mod 2^L-1 with L=2^t; Pan; Ding-Sun-Zhao) all give sigma(n) ~ 2^-T on sets of
  density ~ prod of Fermat-factor primes ~ 2^{-2^T}. That is consistent with P(sigma<=eps) -> 0 super-polynomially.

## Attack 1: find a finite covering (gives an AP of exceptions, so YES). Failed: none exists at small periods.
- Necessary mass condition: sum_q mu_q >= 1, with mu_q = max_n |S_q(n)|/d_q^2 (script mass.py).
  mu_3=1/2 (n=0 mod 3), mu_5=1/4, mu_7=2/9, mu_11=1/10, mu_17=1/8 (n=0). Cumulative mass is already 1.07 at q<=11
  and 4.1 at q<=30000, so **counting gives no obstruction**.
- Structure: the n_q=0 choice at a prime of even order d kills whole lines b-a = d/2 mod d. One factor of each Fermat
  number F_0..F_{T-1} kills every line with v_2(b-a) < T. This is exactly Yu's M = 2^L-1 construction.
  Remaining lines: b-a = 0 mod 2^T. On these, every prime is "non-killing". Each such line needs its own 1-D
  Sierpinski-type covering of a, with classes a = log_2(n_q/(1+2^j)) mod d_q, which depend on j mod (odd part of d_q).
  No killing is possible there because -1 is not in an odd-order subgroup. This multi-line consistency is the obstruction.
- SAT (cover_sat.py L qmax): UNSAT for L=24 and L=48 with all prime factors of 2^L-1 (complete, so rigorous for these
  periods). UNSAT for L=120 and L=240 with primes <= 1000 (incomplete prime lists). L=360 timed out (>280 s).
- Next: (i) MaxSAT for the minimum uncovered fraction as a function of L. If it decays only like 2^-T, that is
  evidence no covering exists. (ii) Try L = 2^T*3*5*7*... using only the reduced instance (the lines b-a = 0 mod 2^T
  with Fermat killing fixed). That instance is about K*L' clauses, which is much smaller.

- reduced_sat.py (Fermat killing fixed, lines j = 0 mod 2^T only): T=5, K=315 (L=10080, primes <= 1500, 3.2M clauses)
  and T=6, K=45 (L=2880, primes <= 3000) both TIMED OUT at 250 s, so the result is inconclusive. Rough per-line mass for
  the second run is <= ~1.27 only if every prime is "present" on every line. Non-primitive-root primes (7, 31, 73, ...)
  are present on only part of the lines, so the effective per-line mass is probably < 1 and UNSAT is likely.
  Next: add a per-line mass pre-check (sum over q present on line j of 1/d_q must be >= 1 for every j). Choose n_q to
  maximise the minimum over lines. That is a cheap necessary test which could prove UNSAT quickly for big L.

## Attack 2: prove density 0 (NO) by a weighted second moment. Failed: needs a breakthrough.
- #{r>0} >= (sum r w)^2 / sum r^2 w^2 with w = 1/sigma_z(n). Density 0 of A <=> Var(r/sigma) = o(mean^2).
- This needs an ASYMPTOTIC count of p - p' = 2^c+2^d-2^a-2^b, i.e. int |S|^2 |G|^4 with G = sum e(2^a alpha).
  On minor arcs |G| <= lambda L with lambda < 1 fixed only (Pintz-Ruzsa / Heath-Brown-Puchta). That gives a minor-arc
  contribution of the SAME order as the main term, so you get positive proportion (Romanoff-type) but not 1 - o(1).
  Gallagher wins only with k large powers. A sieve upper bound loses a constant factor because of parity.
  Dead without a new idea, e.g. a pair-correlation asymptotic averaged over the lacunary shift set.

## Attack 3: union of Yu-type constructions over many scales. Failed.
- At scale x, a class mod M = 2^L-1 helps only if L >= log x / B, so its density is <= x^{-1/B}. Every useful
  modulus at scale x is that large, so no union reaches a constant. This is a quantitative dead end. A
  positive-density version needs sets where almost all (fraction 1 - O(1/log x)) pairs are covered, on >= c x integers.

## Attack 4: prove no covering exists (would show "no AP of exceptions"; not the full question). Failed.
- Mass gives no obstruction (see attack 1). The line decomposition reduces the problem to simultaneous Sierpinski
  coverings on lines j = 0 mod 2^T with j-dependent classes. No contradiction was found, and the general case is
  similar to the odd covering problem.

## Attack 5: show sigma has no atom at 0 (martingale / 0-1 law). Incomplete.
- sigma_z is an L^2-bounded martingale (modulo proving the uniform bound), but P(sigma=0) = 0 does not follow, and
  {sigma=0} is not obviously a tail event. Even if it were proved, linking exceptions to small sigma rigorously is the
  Attack-2 problem again.

## Files
- mass.py: cumulative covering mass. cover_sat.py: SAT covering search.
