# Prior art for Erdős Problem 1094

## verdict
open

## evidence
- No source found settles finiteness. The Jarosz/0kwas paper (isitsolved.com 2611.00169) says outright 'not solved here'. It proves finiteness for each fixed k, shows finiteness is equivalent to bounding k, and lists the 14 known exceptions through k≤200 (reviewer checked only k≤60).
- Riasat, arXiv 2612.35241, covers the n>k² range only. It checks k≤300 (the only exception is (62,6)) and counts counterexamples with n≤X as O(X·exp(-c√(log X)loglog X)). It leaves 2k≤n≤k² and finiteness for all k open.
- Javilop/erdos-1094-smooth-blocks: its theorems 'allow an infinite exceptional set'. It gives at most X^{0.525} exceptional pairs with n≤X and makes no finiteness claim. It is AI-assisted with no independent review.
- yotam1001 repo: counterexamples to the 1993 Erdős–Lacampagne–Selfridge conjectures, which concern the bound n/k with p>17. These do not contradict #1094, because there k exceeds p, so the max is k.
- open-math-agents issue #165081 and PR #302907 retract a 'solved-elsewhere' claim. Ecklund's theorem is max{n/k, n/2}, not max{n/k, k}, so it does not settle 1094.
- Zenodo 23159701 (Roy Sayantan, 'A Structural Reduction...') is titled as a reduction. I could not read its PDF, so I could not check its claims.
- The jarredbarber/erdos-1094 repo is described as an 'autonomous agent proof', but the page showed no content. I could not tell whether it claims a full proof. The merged Lean PRs on lefttosolve2 appear to be sub-steps (R1.H1 and R1.H2) of a larger reduction, not a full proof.

## not checked
- Contents of the Zenodo 23159701 PDF
- Contents of the jarredbarber/erdos-1094 and erdos-1094g repos (proofs/ and result.json)
- The vibemathing repo
- The lefttosolve2 PR contents, in particular whether PR #285885 or #304268 hold a full Lean proof
- The datacite source, which timed out and which I did not retry
- The erdosproblems.com page and forum, which I was told not to open
- The Lean4Human repo on the shifted-index variant
- Independent checking of the k≤200 and k≤300 computations
- A full arXiv listing search for the last few weeks

## known results
- Ecklund 1969: the least prime factor of C(n,k) is at most n/k for n≥k², with a short exception list. This is the Sylvester–Schur-type area. The inequality max(n/k, n/2) is a separate matter.
- Erdős–Selfridge and Ecklund–Eggleton–Erdős–Selfridge (EEES) give the lists of exceptions. The 14 known exceptional pairs include (62,6), (7,3) and others, and none have k>~ 200.
- For each fixed k only finitely many n are exceptional, since n<lcm(1..k)+k (Jarosz).
- For n≥k²: counterexample pairs are density zero (Riasat). No exception is known beyond (62,6) for k≤300.
- Under RH, exceptions are excluded for 4k≤n≤πk^{3/2}/(32 log k) (Jarosz, via Dudek's prime gaps).
- Javilop: an upper bound of X^{0.52} on the number of exceptional pairs with n≤X, with structure results for log n≥ck.
- A heuristic digit-clock model predicts about 0.11 further exceptions with n<k² for k≥30, so the heuristic expects finiteness.

## failed approaches
- Extending Ecklund-style arguments to the range k<n<k²: Jarosz has no tool for simultaneous avoidance of residue windows modulo about k/(2 log k) primes.
- Primes in (k/2,k] with window conditions: this needs short-interval prime results that are only available under RH, and it covers only n up to about k^{3/2}/log k.
- Computation alone cannot give finiteness, because it only covers bounded k (the Lean kernel stops at k=30, the exhaustive search at k≈200–300).
- Kummer-carry and squarefree-obstruction reductions (Sayantan) are reductions only, with no closure.
- Riasat's family n=k·C(k-1,r)+r for k+1 prime is cut down by divisibility, but it still needs k≥301 and ρ≥71, so it is not closed.

## tractability
2

## attack
1) Sieve and large-sieve line on the middle range k<n<k². Exceptional n must lie in the digit-window set mod p for every prime p≤k. Count such n by a large sieve or Selberg sieve using primes in (k/2,k], where the window is a single short interval mod p, and try to show the count is below 1 unconditionally. The obstacle is that a power-saving prime-gap input is needed without RH. Combining the Javilop smooth-block structure (n+j smooth for many j) with a smooth-number-in-short-interval estimate (Harman, Matomäki–Radziwiłł style) might replace RH.\n2) Computation and structure: extend the exhaustive search to k≈1000–5000 using the Riasat/Jarosz reductions, the divisor-count bound and quotient-divisibility obstruction, plus the k·⌊n/k⌋ | lcm(1..k) constraint. This hunts for a counterexample to finiteness, which would be a new exception at large k, and the digit-clock model says it is unlikely. The obstacle is the exp(c k/log k) candidate count, so it needs heavy pruning, for example CRT over the primes in (k/3,k/2] with a lattice or meet-in-the-middle search.\n3) Unconventional: treat 'n avoids all digit windows for p≤k' as a covering-system or SAT problem. Encode n modulo the primorial as boolean digit constraints and use a SAT or ILP solver to prove infeasibility for all k in a block k∈[K,2K], or to find a satisfying assignment. Infeasibility certificates could be made uniform in k through the Lucas-digit structure, so a uniform pattern in the UNSAT cores might suggest a general proof. The obstacle is that the number of variables grows with k, and a uniform proof still needs an analytic input."
