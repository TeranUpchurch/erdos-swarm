# Notes on Erdős 103 (first attempt, 2026-12-23). Result: none

Notation: N(D) = max size of a 1-separated set of diameter <= D; D(n) = its inverse;
P = a minimiser; "rigid" = no nontrivial continuous motion through minimisers.
h(n) < infinity implies every minimiser is rigid. a = 2/sqrt3 = density of the triangular lattice.

Nothing below settles h(n) >= 2 for even one new n, let alone infinitely many.

## Numerics (`slp.py`, sequential LP with random starts; heuristic, no certificates)
Usage `python slp.py nmin nmax sec_per_n seed`. Best values found, with the number of individually free points:
- No rattler: n = 7, 9, 10, 12-17, 19, 22, 23, 24, 27, 29-33.
- At least one rattler: n = 8, 11, 18, 20, 21, 25, 26, 28, 34, 35, 36 (2 rattlers at 34 and 36).
- No ties and no plateau seen. The runner-up is often within 1e-4 or less (n = 22, 23, 26, 33, 34).
- For n >= 24 the best value was hit only 1-9 times in ~260-360 runs, except n = 27 (105 of 300).
  At n = 32 it was hit once. Those optima, and so their rattler counts, are not reliable.
- The rattler test looks at single points only (active normals in an open half-plane, tolerance 1e-6).
  It would miss collective flexes, and "no rattler" is not a proof of rigidity.
Reading: small n shows no trend that settles the question. Isolated-looking optima still occur past n = 30.

## Attack 1: caging, Maxwell count -> forced flex. STOPPED
If P is rigid (n >= 3): every point of P on the boundary of conv P is a vertex and a diameter endpoint
(otherwise push it outward along the normal). Every non-diametral point has contact directions not
contained in a closed half-plane. So for every direction v, each point starts a v-ascending contact
path that ends at a diametral vertex. In particular no straight lattice row can form a free facet.
Failure: contact degrees up to 6 are available against about 4 needed, so counting gives no deficit.
Curved rows can satisfy the "strictly supported from above" condition.

## Attack 2: plateaus or jumps of N. STOPPED
N jumping by >= 2 at some D is the plateau case of prior_art.md. If all jumps are 1, D(n) is strictly
increasing, and removing a point from an (n+1)-minimiser gives only diameter D(n+1) > D(n).
I found no mechanism that forces an exact coincidence; averaging only gives approximate ones (Attack 5).

## Attack 3: boundary blow-up (n -> infinity) and a robust rattler. STOPPED
Idea: rescale at a boundary point; limits are half-plane packings that are lattice-like in depth, with
relative angle psi. If for some open set of psi every surface-optimal packing had a rattler with
positive clearance, large minimisers would have rattlers.
Failure: one must know the surface-optimal packings. For small psi there are long terraces with a
wedge gap between 0 and sqrt3/2, which is a strip-packing problem of Füredi/Molnár type (from memory;
sources not checked). The conjectured optima there are alternating tilted blocks, which look jammed.
Also psi may avoid any prescribed open set (see the obstacle in Attack 5).

## Attack 4: Morse theory / parity on configuration space. STOPPED
Topology of {1-separated n-tuples of diameter <= D}/isometries constrains all critical points, not the
number of global minima. One orbit of global minima is topologically consistent.

## Attack 5: block shifting, aimed at D(n+1) - D(n) -> 0. INCOMPLETE; would not settle h(n) anyway
Goal: for each eps > 0, N(D+eps) >= N(D) + 1 for all large D.
Easy averaged version (proved): #{n <= x : D(n+k)-D(n) >= eps} <= k D(x+k)/eps = O(k sqrt(x)/eps) by
telescoping. For the other n, delete k >= 3 points from an (n+k)-minimiser: this gives at least
C(n+k,k)/(2(n+k)^2) sets of diameter <= D(n)+eps that are pairwise not close modulo isometry (an
isometry is fixed, up to small error, by the images of two far-apart points). So outside a sparse set
of n there are many separated NEAR-minimisers. This is soft and says nothing about h(n) itself, so I
do not claim it as a partial result.
Sketch for all n: put P in a constant-width body K. Take a boundary window of length l and a seam at
depth y, and shift the part of P between seam and boundary by a lattice vector t whose outward
component is in [eps/8, eps/4]. The new points lie in K + (eps/2)B, about a*sigma*l points are gained
(sigma = outward component), and the vertical cuts should cost O(y + |t|).
Useful facts:
- Dirichlet cells have area >= sqrt3/2. Total excess over the cells of points at depth >= 2 is O(D).
- By Minkowski there is a lattice vector v, |v| <= Q ~ 16/eps, with normal component <= eps/16; if that
  component is nonzero a multiple of v works as t. So |t| <= C(eps)/dist(psi, directions of vectors
  of length <= Q).
- If psi stays a fixed distance from those directions, |t| is bounded and thin-strip estimates look enough.
Obstacle: the lattice may stay almost aligned with the boundary in every bounded-depth window. The total
excess bound does not exclude this. Then one needs depths y between about D^(2/3) and D^(5/6), |t| ~ D/(eps y),
and coherence of P under a long shift t.
Missing lemma: if a (Ky x y) window has total cell excess <= kappa*y with kappa small (depending on K),
then away from a small fraction of the window P is within o(1) of ONE lattice. Pigeonholing over
dyadic scales gives kappa ~ 1/log D. Friesecke-James-Müller plus Korn-Poincaré in BD would do it
without defects, but up to ~kappa*y dislocations are allowed. One would need "a dislocation isolated at
distance r costs >= c r" plus a ball construction. I did not prove this.

## Attack 6: disproof by a rigid unique family. STOPPED
Needs exact global optima for infinitely many n. The symmetric candidates (curved hexagonal packings)
are reported non-optimal for large k (prior_art.md), and I have no upper bound on N(D) sharp to O(1).

## Best next ideas
1. For exact multiplicity: find a local move that preserves diameter EXACTLY. Block shifts always need
   a small slack zeta > 0 at the seam; a seam with exact contacts, or with existing slack, would not.
2. Prove the missing lemma in Attack 5. It gives D(n+1)-D(n) -> 0 if the sketch survives, not h(n).
3. Extend `slp.py` to n = 40-100 with better global search and a collective-flex LP test.
