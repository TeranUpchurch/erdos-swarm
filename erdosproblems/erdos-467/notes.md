# Notes on Erdős 467 (attempt 1, 2026-12-23, short-budget session)

Result: none. Only one small greedy experiment was run (see below). Exhaustive search is hopeless at the relevant scale,
and prior art already excludes x <= 7012.

## Accounting that shapes the problem (heuristic, but useful)
- Large primes p in (x/w, x] cover in total only about x*log w/log x points of [0,x), so almost all
  of the 2x coverage must come from small/medium primes. Necessary condition per colour C:
  sum_{p in C} ceil(x/p) >= x, i.e. sum_{C} 1/p + |C|/x >= 1. This is weak and gives no disproof.
- Random residues: the colour-C survivors are about x*prod_{p in C}(1-1/p). If each colour gets about half of the
  primes in the sieve-density sense, the survivors are about x/sqrt(log x). Only about x/log x large primes are left to mop them up.
  The deficit is a factor sqrt(log x) (this is Yi Yu's barrier).
- Single-colour Rankin/FGKMT gain: with a_p=0 on ALL medium primes (z, x/2], the survivors are only primes
  plus smooth numbers (density about 1/log x instead of log z/log x). The gain is entirely due to the
  medium band being FULL. Splitting the medium band between colours destroys it: for a half-density
  subset, the residue-0 survivors behave like a dimension-1/2 sieve, the same as random.

## Attacks considered and why they fail
1. Split by scale bands, alternating colours (A gets (y,y^2] bands at even levels, B at odd), with
   residue 0. Each colour's survivors have density about prod over its bands of 1/2, which is (log x)^{-1/2}. Same as random.
   Dead.
2. Split at sqrt(x): A_mid=(z,sqrt x], B_mid=(sqrt x, x/2], residue 0. A's survivors are m*q with q>sqrt x
   prime and m z-smooth, about x*log z/log x, and then A's small primes cut that to about x/log x. That is only at the
   constant-factor level, so it is borderline. But B's survivors include ALL sqrt(x)-smooth n (density
   rho(2) = 1-log 2, about 0.31), and B's small primes cannot remove them without stealing A's small primes.
   Dead as stated. A refined multi-split with constants tracked might be worth one more look.
3. Several centres per colour (block-local centres). A prime p with centre c_j only benefits near c_j,
   and the rest of its x/p hits are "random", so this loses. Dead (heuristically).
4. Disproof via a lower bound on survivors. It would need a Jacobsthal-type lower bound much stronger than
   Iwaniec's (j(P(z)) << z^2 log^2 z). Davis's conditional link to Erdős 1204 (liminf A(k)/(k log k) <= pi/4)
   suggests the statement is "probably false" but gives no proof. Out of reach.
5. Exact-ish tiling viewpoint: each colour needs sum 1/p only slightly above 1 if residues tile [0,x)
   efficiently. But prime-modulus APs cannot nearly tile an interval long compared with the moduli (CRT
   independence), and the overlap loss is exactly the sieve loss above. No construction found.

## Obstacle, named
Any construction must give BOTH colours a "full-band" Rankin-type gain. The only known mechanism
(residue 0 on a complete band of medium primes) needs the whole band in one colour. A new idea would be needed:
a mechanism making the survivors of a half-density prime set have density much below (log x)^{-1/2} on [0,x)
using varied residues. Proving this impossible would be a Jacobsthal-type breakthrough.

## Computation (greedy.py)
This is a naive greedy: primes in increasing order, each prime gets the colour and residue that cover the most still-uncovered
points of that colour. Uncovered counts (A, B) with pi(x) for comparison:
x=1000: (188,142), 168 primes; 3000: (508,381); 10000: (1597,1094); 30000: (4632,2721).
The leftover fractions fall slowly (0.19 to 0.15 and 0.14 to 0.09), so they stay a positive fraction of x, matching
the random-sieve heuristic. Naive greedy is useless here, and it is not evidence for or against the statement.

## Best next idea
Track exact constants in attack 2 with more splitting points (A gets (x^{1/2^{k+1}}, x^{1/2^k}] for some k, B
for others, plus a smart split of the small primes and of (x/2,x]). Check numerically, for x about 10^6-10^7, the
survivor counts after a greedy mop-up. Expect it to fail by a growing factor. It is a cheap test of whether
any constant-level miracle happens.
