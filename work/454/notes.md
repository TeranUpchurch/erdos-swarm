# Notes on Erdős 454 (attempt 1, 2026-12-23)

Claim: f(n) = min_{1<=i<n} (p_{n+i}+p_{n-i}); is limsup (f(n) - 2p_n) = infinity?
Write D_i(n) = p_{n+i}+p_{n-i}-2p_n. We need n where D_i(n) >= K for every i < n.

## Computation (search.py)
- Primes up to 2*10^7, all n up to about 6.4*10^5, checked in full (all i < n).
- Records of f(n)-2p_n: 2 (n=4), 4 (21), 10 (30), 12 (189), 18 (217), 24 (985), 26 (1847),
  32 (4612), 38 (9834), 58 (14357), 68 (63536), 70 (189689), 72, 78, 82, 88 (n=381415, p=5509453).
  The records keep growing, so the data favours YES.
- Record n sit just before a large gap. For example p=1327 is followed by a gap of 34 and p=155921 by a gap of 86.
- Number of n that survive (D_i >= 2 for all i <= I) falls off roughly like I^{-1/3} to I^{-1/2}, which fits a random walk that has to stay positive.

## Heuristic (corrects prior_art.md)
p_k ~ k log k is CONVEX, so the smooth part of D_i is about +i^2/n, which is positive. prior_art.md has this sign wrong.
- Cramér-model fluctuation of D_i: about sqrt(i) log n. The drift beats it once i >~ n^{2/3}.
- Below that point, D_i behaves like a two-sided random walk that must stay >= K. That happens with probability about n^{-1/3}, and the sum of n^{-1/3} diverges, so heuristically the answer is YES.
- This also shows where the difficulty lies: we need prime-count comparisons
  (pi(p+x+K)-pi(p) <= pi(p)-pi(p-x)) at a single point p for EVERY scale x from 1 up to about p^{2/3}
  (and, without RH, up to about p, because the unconditional PNT error is larger than i^2/n for all i < n/(log)^A).

## Attacks tried (all dead ends as stated)
1. Pomerance's mechanism. Take a vertex n of the lower convex hull of (k,p_k); it exists because p_k/k -> inf. Then D_i > 0, and D_i is even, so D_i >= 2.
   A purely combinatorial strengthening is impossible: odd superlinear sequences with gaps that stay constant for long stretches and then increase by exactly 2 (q_k ~ k log k) have D_1 = 2 at every hull vertex. So any improvement, even to 4, needs real arithmetic input about prime configurations AT hull vertices. Hull vertices are defined globally, and no current tool controls the local gaps there.
2. Slope jump. At a hull vertex with left/right edge slopes s_-, s_+ we get D_i >= i(s_+ - s_-). So it would suffice to find vertices with jump >= K. This is dead: it needs p_{n+i}-p_n >= i(slope+K/2) up to i ~ Kn, which means deviations of size x/log^2 x in pi at scale x ~ p, far larger than PNT/Littlewood oscillations. In the model, real jumps are about n^{-1/3}.
3. Tilted hull. Take a hull vertex of q = p - phi with phi convex and integer-valued (e.g. c|k-a|), so that D_i(p) >= 2 + Delta phi. Forcing the vertex to sit at a is exactly the slope-jump condition (attack 2), so this is circular.
4. Large gap at n (Rankin/Ford-Green-Konyagin-Maynard-Tao) plus control of the other scales. A gap G after p_n handles i up to about G/log p. Beyond that, the walk fluctuation sqrt(x/log p) beats the margin G/log p once x >~ G^2/log p. Even the conjectural maximal gaps (log^2 p) are far below the p^{1/3} needed to reach the drift-dominated range. So even strong uniform short-interval hypotheses do not suffice. One needs the genuine "walk stays positive" event, i.e. information about joint fluctuations at all scales.
5. Maier-matrix / Friedlander-Granville irregularities. These give a dense-before / sparse-after pattern at ONE scale H = (log x)^lambda (or somewhat larger). They control neither the small scales (local gaps) nor the scales up to x^{2/3}. Dead as a full method. It might work as one ingredient if paired with something that handles the other scales, but no such ingredient is known.
6. Conditional route (k-tuples). Prime k-tuples fixes finitely many local gaps but says nothing about the large scales. Combined with RH it still leaves the range n^eps < i < n^{3/4} open, for the reason given in attack 4.

## Assessment / next ideas
- The natural partial target is limsup >= 4, i.e. beating Pomerance's parity constant. That needs some arithmetic statement about gaps next to convex-hull vertices of (k,p_k). One possible idea: show that among hull vertices, D_1 = g_n - g_{n-1} cannot equal 2 at all of them, for instance using results that pairs of consecutive gaps (g, g+2) can't be the only pattern near hull vertices. I see no tool for this.
- A rigorous theorem in a Cramér/Granville random model (limsup = inf almost surely) is likely provable by a Bessel/ballot-type argument, but it is only a heuristic and does not count as partial.
- Status: none.
