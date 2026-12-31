# Notes, Problem 359 (session 1, 2026-12-23)

Main questions NOT settled. Proved partial results are in `partial.md`.

Useful reformulation: P = partial sums. a_{K+1} = mex of positive elements of P−P (n=1). P has strictly
increasing gaps ("convex ruler"). The greedy rule always takes gap = mex.

## Attacks
1. **Block counting by first term** (worked, gives partial.md). x−n ≤ Σ_{a≤x} min(x/a, √(2x)+1). Gives
   Σ_{a≤x}1/a ≥ loglog x/log 2 − O(1) for ALL x, a_{k+1}<0.355k², and conditional bounds (zero density ⇒ o(k²)).
   Ceiling: cannot reach k^{1+c} even assuming Andrews' order for A.
2. **o(k²) by showing convex rulers of quadratic length don't exist** (stuck). If a_{K+1} ≥ cK², A must have
   positive density on a window [c'K, CK], and blocks of the first K terms cover all of [K, cK²] with bounded average
   multiplicity. For WEAKLY increasing gaps this is possible: 1^r,(r+1)^s covers up to ~K²/4; also an AP
   of difference 2^s followed by triangular numbers (triangulars t_i, i<2^s, hit all residues mod 2^s). So any
   proof must use strictness or greediness in a quantitative way. For strict gaps: `ruler.py` exhaustive K ≤ 9 and
   beam (width 600) to K=45 has mex/K² falling 0.26 → 0.09; suggests non-existence, but beam is only a lower bound.
   For {1..K} it fails by the multiplication-table theorem; quadratic-form constructions fail likewise (divisor problem).
   First-moment/union bounds over sets A fail: 2^{O(K)} sets against miss probabilities of only constant order.
3. **Improve the constant 1/log 2 in limsup A(x)log x/x by forcing collisions** (stuck). Equality would make P a
   near-perfect difference set with P(N) ~ √(N/log N), exactly Erdős's threshold for infinite Sidon sets. Excluding
   that needs an improvement of Erdős's infinite-Sidon upper bound for convex sets. Hard, but convexity may help.
4. **Zero density via greediness** (stuck). Only used: pair sums give upper density ≤ 2/3 (Coppersmith–Phillips have
   2/3−1/512 for #839, cited from memory). Freud-type windows are not excluded; log-density → 0 is part of #839.
   No equidistribution of P available: fine-scale choice of the a_i is arbitrary in all estimates I tried.
5. **Adversarial seeds** (`check.py`): prefixes odd, even, 1 mod 3, upper half, 90% block, single {1000}, continued
   greedily to 10^6: all decay to density 0.16–0.22. No self-sustaining dense structure seen.
   Not proved; other seeds untested.

## Data (n=1, seq.py)
A(x)/x at 10^3..10^6: .345 .281 .241 .215. A(x)log x/(x loglog x): 1.233 1.166 1.136 1.132 (Andrews' conjecture → 1).
Σ1/a over [√x/log x, x] is ≈2.6 at 10^6 versus proved lower bound 1.

## Best next ideas
- Prove no strictly convex K-gap ruler covers [K, cK²] (c fixed). Then a_k = o(k²) unconditionally. Local model: near
  index i, P is an AP of difference a_i with quadratic perturbation. Or look for a strictly convex S with |S|=O(√N) and
  S+{triangular numbers} ⊇ [1,N] (additive complement of squares; van Doorn's constructions, #33) which would kill it.
- Optimise Theorem 2 using triple sums in Lemma 2, or combine with the Rédei–Rényi Fourier inequality (constant only).
