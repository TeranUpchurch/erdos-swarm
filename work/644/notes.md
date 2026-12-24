# Notes, problem 644. Proved results are in partial.md.

## Round 3 (focus, 2026-12-23): r = 9 at the conjectured 2/3. Two sessions; the first was cut off before writing notes.
Extends: research round-2 light-triple lemma, research round-3 idea 1 (FKW windows at r=9), the b_s(G) static relaxation.
- PROVED (partial.md Theorem C): light-triple lemma for r = 6+3n. A triple with empty common intersection and pair
  intersections <= t/2 gives tau <= t whenever t >= 2k/(n+2).
- PROVED (partial.md Theorem D, new this session): if no two members meet in (t/2, T] points (T = max(t, 2k-2t)), then
  tau <= t. At r=9 with t = ceil(2k/3): window (k/3, 2k/3]. Proof: E_2 avoids t points of E_1, and E_3 avoids the remaining
  k-t points of E_1 plus 2t-k points of E_2 \ E_1. All three pairwise intersections are then <= t, hence <= t/2 by hypothesis,
  and Theorem C applies. This is the r=9 analogue of the r=7 middle-window theorem (structure.tex), without the entropy argument.
- EXACT STATIC MAP (exact_static.py / static_map.py: CP-SAT, integer masses; static_cont.py: SCIP, slow, 40 s per point).
  OLD map12.txt and seeded.py/g9.py are HEURISTIC and too pessimistic (they said (1/3,1/3,0) is 0.722; the exact value is 2/3).
  Do not trust them. smapc12.txt = exact L on the 1/12 grid with k=120 (some points NOTOPT within 20 s; those values are upper bounds).
  OK at 2/3: the whole light region; (1/2,1/2,1/2); (2/3,1/3,1/3); (5/12,5/12,1/3); (5/12,0,0); (1/3,1/3,0).
  BAD: (1/2,0,0) 0.7167; (5/12,5/12,0) 0.7083; (1/2,1/2,0) 0.75; (3/4,1/4,1/4) 0.7083; (5/12,1/4,0) 0.6833.
  L is NOT monotone in p (more overlap shrinks the Q classes).
- WHERE THE STATIC METHOD STOPS: a pair in the window. With |E_1 ∩ E_2| = x in (5k/12, 2k/3] and E_3 disjoint from E_1 ∪ E_2
  (allowed to the adversary: E_3 only has to avoid E_1 ∩ E_2 plus 2k/3-x more points), the profile (x,0,0) is statically bad (checked at x = 1/2 only; 5/12 is exactly 2/3).
  With x = 0 (disjoint opening) the reachable profiles include (1/2,1/2,0), bad. So any proof of c_9 = 2/3 needs adaptive rows
  or another anchor choice exactly for "window pairs". One adaptive step did not close (1/2,1/2,0) in the first session's
  heuristic runs (adapt1.py, 0.733), but those runs used the weak heuristic static evaluator, so re-test with exact_static.
- Longer CP-SAT runs (few.py, 90 s): (5/12,1/3,1/3) <= 0.683, (1/2,1/3,1/3) <= 0.70, (7/12,1/3,1/3) <= 0.708, (5/12,5/12,5/12) = 0.683
  (proved optimal), (5/12,5/12,1/3) = 2/3 (proved optimal). For the unproved points the lower bound stays at the trivial 1/2.
  CP-SAT needs symmetry breaking (rows are interchangeable) or LP-dual cuts to prove optimality.
- WHY THE WINDOW (k/3, 2k/3] CANNOT BE SHRUNK BY THIS SELECTION: if E_1 ∩ E_2 = y, forcing both |E_3 ∩ E_i| <= a costs
  2 - 2a - y, so a >= 2/3 - y/2. The binding case is y = 0, i.e. disjoint openings. A family with no two members meeting in
  fewer than delta*k points would get the window (k/3, 2k/3 - delta/2]. Not written up; small gain.
- r = 7 has no light-triple lemma of this kind: with 3 shared rows plus one common row, Hall's condition for I = {1,2,3} reads
  4t - P >= 3k, so at t = 3k/4 it forces P = 0 (pairwise disjoint, trivial).

## Next (round 4)
1. TOP, concrete: an EXACT one-adaptive-step evaluator for r=9 at t = 2k/3. Use exact_static.py's CP-SAT model with s = 5 rows
   and atom classes refined by the reply F (in F or not in F). Remaining bad pairs are those with an endpoint in F. The adversary
   places F's k points on non-requested atoms. Run it on the disjoint opening (1/2,1/2,0) and on window pairs (x,0,0) with
   x in (5/12, 2/3]. If one adaptive step plus 5 static rows wins there, Theorem D plus a case split on whether window pairs
   exist could give c_9 = 2/3. The adversary's choice set is a polytope and L is not concave in it, so grid the reply (not only
   its vertices) before believing a win.
2. The disjoint board game at 7 moves, continuous value: is it <= 2/3? Discrete: (k,t) = (6,4) lost, (7,5) won (board.py).
   Try (9,6) and (12,8) with board.py plus symmetry reduction. If it is lost in the limit, c_9 = 2/3 needs edges outside E_1 ∪ E_2,
   or it suggests (it does not imply: the replies must also satisfy (9,2) among themselves) a family on 2k points with (9,2)
   and tau > (2/3+eps)k. Theorem B allows up to 0.8k on 2k points, so families on 2k points are a genuine disproof test of the
   conjectured formula at r=9 (not of 644 itself).

## Round 2 (focus): r = 12 = q^2+q via AG(2,3), and the online game. Done; see "Round 2 details" at the bottom.
No new proved result in round 2. partial.md is unchanged. The main output is a computed signal, shown below:
the random-replier barrier seems to occur exactly at r = 7 and r = 12, not at r = 6, 8, 9.

## Main finding
nu_r := max fractional matching number of an INTERSECTING family of nonempty subsets of [r].
- Proved: f(k,r) >= ceil(k/(nu_r-1)) for all k,r. Exactly the 1992 values for r=3..6; ceil(3k/4) at r=7; 5k/7 at r=8.
- Proved: tau(F) <= n/nu_r + r for families on n vertices, so the formula is tight when n <= nu_r k/(nu_r-1).
- nu_3..nu_9 = 3/2, 5/3, 9/5, 2, 7/3, 12/5, 5/2, certified exactly (nucert.py, check_wit.py). So f(k,9) >= 2k/3.
  nu_r <= max_s min(s, r/s). nu_12 <= 3, nu_13 <= 13/4.
- CONJECTURE: c_r = 1/(nu_r-1) for all r. It would settle both questions. All that is missing is the upper bound for large n.

## Structural lemma (proved, not used)
tau(F) >= t+1 implies tau*(F) >= 1 + t/k. Proof: w an optimal fractional cover, S its top t vertices, theta = min w on S.
An edge E avoiding S has 1 <= w(E) <= k*theta, so w(S) >= t/k, and w(X) >= w(S)+w(E) >= 1+t/k.
Dually, F lies in {E : w(E)>=1} and there is a distribution on F with every vertex density <= 1/(1+c).

## Attacks and where each stopped
1. Existence of c_r by blow-up. Layered product: an edge must contain F-edges in >(1-1/r) of the layers for (r,2) to survive.
   Then either S kills 1/r of the layers cheaply, or (using random layerings) the edge grows, because lines through one
   point disagree on whether to use it. No layering works for all S at once.
2. Existence by games. With a fixed number N of test edges the scaled value converges as k->inf (heuristic, not written up).
   Passing N->inf needs atoms smaller than 2^N/k; sampling needs a union bound over 2^{O(k)} sets S against exp(-eps^2 k).
3. Minimax/fixed point for the upper bound. If all test edges lay in a set of <= nu*c*k vertices, a partition weighted
   by the optimal H wins at once (that is Theorem B). Points outside the partition are uncontrolled. Averages over many
   edges are fine, but r=7 edges are too few to realise an average (a discrepancy problem). This is the real obstacle.
4. Non-threshold block-symmetric families (profiles P on d equal blocks, r=7, exact MILP: prof.py, search.py).
   d = 2,3,4, about 30 families: best c about 0.6. Constant 7-tuples + Fano already force n_v <= 7/4 * p_v in some block.
   Only small, symmetric, sampled P were tried, so this is evidence only. BUG WARNING: scan.py and prof.py's own cost()
   give false values c = x when n = x (a block swallowed whole costs 0 to kill); search.py has the corrected cost().
5. Perturbation around the single-block 3/4 family, any d. Write n_v = n0_v + eta*m_v, sum m_v = 1, profiles b0 + eta*u, sum u = 0.
   Near the Fano centre a 7-tuple is bad iff sum_i u^i <= 4m coordinatewise. To have c = 3/4 + eta(1-sigma), P must meet
   every {u <= y} with sum y = sigma. But 7P contains the translate P+6p, so 7P meets those too, forcing sigma >= 4.
   So c <= 3/4 - 3*eta: 3/4 is a strict LOCAL maximum among block-symmetric families (sketch, first order only).
   A counterexample must be far from the single block.
6. Upper bounds for larger r by hand: E1,E2 plus an a x b grid of edges avoiding (E1 n E2), row i of E1, column j of E2 gives
   about k/(2-1/a-1/b), with a few extra edges so that no point is in all grid edges. Never below k/2.

## Best next ideas
- TOP (round 2). Make r = 9 the main target for an upper-bound proof, not r = 12. Against the proportional random
  replier, the r = 9 value RISES above the conjectured k/t = 3/2 for small rho; this is certified by explicit H. r = 12 DIPS
  below 2, which is heuristic. So an adaptive-query proof of f(k,9) <= 2k/3 + O(1) is not excluded by the
  BARRIER.md-type obstruction. Concretely: run the r = 9 light-triple scheme (research.md idea 1) and handle heavy triples
  with an adaptive stage. Before that, map the static b_6(G) region with the LP (research technique 'Hall or LP covers').
- Prove the dip claim: for r = 7 (Fano) and r = 12 (AG(2,3)), d k*/d rho at rho = 0 is negative for EVERY optimal H.
  For r = 6, 8, 9 it is positive. Guess: a barrier exists iff the optimal fractional matchings are tight designs
  (all histories of size s with s*nu = r, the equality case of (*)). Then r = 13 (PG(2,3)) would also have a barrier,
  and r = 10, 11 would not. Check r = 10, 11, 13 with randadv.py, but seeds are needed (random starts are too weak).
- Prove the upper bound for block-symmetric families globally: the "6 equal edges + 1 chosen by density" trick from attack 5
  is the only step found that uses arbitrary (non-convex) P.
- Test the conjectured formula at r = 8 (5/7) and r = 9 (2/3) with multi-block families; beating it would be informative.
- Get Kostochka 2002 and check whether nu_r or Theorem A is already there.

## Round 2 details (2026-12-23)
Extends: BARRIER.md random replier (cartiyoungercousin), research round-2 ideas 2, 8 and 9, and the light-triple/board-game picture.

A. RANDOM REPLIER AS AN LP (randadv.py, randrun.py). Universe of mass U. Each step the player names mass 1, and the reply
   removes the named mass plus a fraction rho of every other history atom. Final histories must lie in an intersecting
   up-set H on [r]. For fixed H and rho, max U is an LP. Local search runs over maximal H by flipping minimal members.
   k*(rho) = (V-1)(1-rho) is the largest edge/query ratio at which the player beats this replier. At rho = 0, k* = nu_r - 1.
   Results (best H found, ratio k/t):
     r=6 : k*(.01,.02,.05) = 1.0034, 1.0068, 1.0173 > 1.      RISES (r=6 is solved; consistent).
     r=7 : k*(.02,.05,.1) = 1.3314, 1.3297, 1.3300 < 4/3.     DIPS. t/k = 0.752 reproduces BARRIER.md exactly. Sanity check passed.
     r=8 : k*(.01,.03) = 1.40043, 1.40145 > 7/5 (seeded with the r=8 witness).   RISES.
     r=9 : k*(.005,.01,.02,.03,.1) = 1.5006, 1.5013, 1.5027, 1.5088, 1.532 > 3/2.  RISES (certified: an LP value with an explicit H).
     r=12: k*(.01,.02,.05) = 1.9951, 1.9903, 1.9889 < 2; 2.002 at rho = .2.  DIPS. This is only what local search found, so it is
           not a proof that the barrier exists. Slope about -0.49, against -0.1 for r=7.
   Meaning: at r = 9 (and 8) adaptive-query proofs reaching the conjectured constant are NOT ruled out by this barrier.
   At r = 12 the same online obstruction as at r = 7 apparently returns, although research guessed nu'_12 = nu_12 would prevent it.
   The two-edge restricted number nu' is not the relevant invariant. The leak behaviour of the optimal H (whether leaked
   rows can replace named mass) is.
B. DISJOINT-START BOARD GAME, exact and discrete (board.py, a faster version of bip.py; board n x n, request |P|+|Q|=T,
   reply |P'|+|Q'|=K=n). Moves needed:
     n=3,T=2:7 | n=4,T=2:11 | n=4,T=3:7 | n=5,T=3:>9 | n=5,T=4:6 | n=6,T=3:12 | n=6,T=4:8 | n=6,T=5:6 | n=7,T=5:7 | n=8,T=5:>7 | n=8,T=6:7.
   r=9 needs 7 moves at T/K = 2/3: it is lost at (6,4) and won at (7,5) and (8,6). r=12 needs 10 at T/K = 1/2: lost at (4,2) [11] and
   (6,3) [12]. (8,4) timed out at 280 s. Discrete granularity makes these losses inconclusive: they are at the exact ratio
   with no O(1) slack. research.md's strip estimate (8 moves for r=12) is wrong against two-sided padding: the exact count is 11-12 at small n.
   Not pursued further. Even a won board game covers only the disjoint opening.
C. BOX FAMILIES FOR r >= 8 (boxfam_core.py, boxcegar.py): d blocks with profile box a <= e <= b, exact (r,2) test by MILP
   over intersecting H. Too slow: one infeasibility proof takes 52 s at r=8 and times out (60 s) at r=9, even for the complete
   family. The CEGAR hill-climb at r=7, d=2 reached only 2/3 in 4 min. DEAD for now unless the MILP gets symmetry breaking
   (for example fix edge 1's history pattern) or the H are restricted to known optimal fractional matchings.
D. Hand attempt (not written up): f(k,12) <= 2k/3 + O(1) by E1 = S1+S2+S3, then F_ij avoiding S_i+S_j, then requests S_i + (parts of
   Y_i = F_ij n F_il). It works unless all |Y_i| > 2k/3. That forces Z = F12 n F13 n F23 with |Z| > k/3, and squares then need 9 > 8.
   Stuck there. It would give only 2/3 < 0.68 (Crick's r=10 claim), so it has low value.
