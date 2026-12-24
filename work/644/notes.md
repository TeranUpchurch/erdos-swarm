# Notes, problem 644. Proved results are in partial.md.

## Round 2 (focus): r = 12 = q^2+q via AG(2,3), and the online game (IN PROGRESS, see bottom section "Round 2 details")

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
- Prove the upper bound for block-symmetric families globally: the "6 equal edges + 1 chosen by density" trick from attack 5
  is the only step found that uses arbitrary (non-convex) P.
- Test the conjectured formula at r = 8 (5/7) and r = 9 (2/3) with multi-block families; beating it would be informative.
- Get Kostochka 2002 and check whether nu_r or Theorem A is already there.
