# Erdős 644: partial result

Neither question is settled here. This file proves (A) a lower bound for every r, which equals the
1992 theorem exactly at r = 3,4,5,6 and gives 5/7 at r = 8 and 2/3 at r = 9, and (B) an upper bound in terms of the number of
vertices, which matches (A) for families on few vertices. Together they suggest a formula for c_r (unproved).

Notation: tau(F) is the least size of a set meeting every member of F. F has property (r,2) if any r members are all
met by some pair {x,y}. f(k,r) is the maximum of tau(F) over k-uniform F with (r,2).

## Definition
For r >= 3 let nu_r be the maximum of sum_h w(h), over all families H of nonempty subsets of [r] that are
pairwise intersecting and all w: H -> [0,inf) with sum_{h containing i} w(h) <= 1 for each i in [r].
(Finitely many H, and an LP for each, so the maximum exists and is rational. nu_r >= 3/2 by the triangle on 3 points.)

**Observation.** For sets E_1..E_r in X put M(x) = {i : x not in E_i}. Points x,y together meet all E_i iff
M(x) and M(y) are disjoint. So E_1..E_r have NO 2-point transversal iff the sets M(x) (x in X) are nonempty and
pairwise intersecting. (M(x) empty means x alone meets every E_i.)

## Theorem A. f(k,r) >= ceil( k/(nu_r - 1) ) for all k >= 2, r >= 3.
Proof. Let m = ceil(k/(nu_r-1)) - 1. If m = 0 the bound is 1, which is trivial. Otherwise let |X| = k+m and let F
be all k-subsets of X. A set of m points misses a member of F and a set of m+1 points does not, so tau(F) = m+1.
Suppose E_1..E_r in F have no 2-point transversal. By the Observation, H = {M(x)} is an intersecting family of
nonempty sets. Let w(h) = #{x : M(x)=h}/m. For each i, sum_{h containing i} w(h) = |X \ E_i|/m = 1. Hence
nu_r >= |X|/m = 1 + k/m. But m < k/(nu_r-1) gives 1 + k/m > nu_r, a contradiction. QED

## Theorem B. If F is a finite k-uniform family with (r,2), at least r members and n vertices, then tau(F) <= n/nu_r + r.
Proof. Take an optimal basic solution w of the LP for an optimal H; its support has at most r sets (one constraint
per i in [r]). Since sum_h w(h) = nu_r, the vertex set X can be partitioned into parts X_h (h in the support) with
|X_h| <= ceil(w(h) n/nu_r). Let S_i be the union of the X_h with h containing i. Then |S_i| <= n/nu_r + r.
If tau(F) > n/nu_r + r, some E_i in F avoids S_i, for each i. A point x in X_h lies in S_i for all i in h, so
M(x) contains h. All h are nonempty and pairwise intersecting, so all M(x) are too, and E_1..E_r have no 2-point
transversal. (If some E_i coincide, add further members of F to get r distinct ones; there is still none.)
This contradicts (r,2). QED

Also tau(F) <= n-k+1 trivially, so tau(F) <= min(n-k+1, n/nu_r + r).

**Corollary.** Among k-uniform families with (r,2) on at most k*nu_r/(nu_r-1) vertices, the maximum of tau is
k/(nu_r-1) + O_r(1). (The upper bound is Theorem B; the family in Theorem A has k+m < k*nu_r/(nu_r-1) vertices.)
For r = 7: families on at most 7k/4 vertices have tau <= 3k/4 + 7, and a family with tau >= (3/4+eps)k must span
at least (7/4 + 7eps/3)k - O(1) vertices.

## Values of nu_r
Let s be the least size of a member A of H. Every h meets A, so nu <= sum_h w(h)|h∩A| <= s. Also
s*nu <= sum_h w(h)|h| <= r. Hence **nu_r <= max_s min(s, r/s) <= sqrt(r)**. (*)

- For every integer q >= 2: nu_{q^2+q} <= q and nu_{q^2+q+1} <= (q^2+q+1)/(q+1) = q + 1/(q+1), by (*).
  So f(k, q^2+q) >= ceil(k/(q-1)) and f(k, q^2+q+1) >= ceil((q+1)k/q^2). No projective plane is needed for this.
  (q=2: k and ceil(3k/4). q=3: f(k,12) >= ceil(k/2), f(k,13) >= ceil(4k/9).)
- For every r >= 3: f(k,r) >= ceil(k/(sqrt(r)-1)).
- nu_3 = 3/2, nu_4 = 5/3, nu_5 = 9/5, nu_6 = 2, nu_7 = 7/3, nu_8 = 12/5.

Lower bounds for nu_r (elements written as digits; the degrees are at most 1 in each case):
  r=3: 12,13,23, weight 1/2 each.   r=4: 12,13,14 weight 1/3, 234 weight 2/3.
  r=5: 12:1/5, 14:1/5, 013:3/5, 024:2/5, 234:2/5 (points 0..4).
  r=6: 024,134,015,235 weight 1/2 (points 0..5).   r=7: the Fano plane, weight 1/3.
  r=8: 014:.3, 025:.3, 345:.2, 1236:.4, 456:.2, 247:.3, 157:.3, 0367:.4 (points 0..7).
Upper bounds: r = 3, 6, 7 follow from (*). r = 4, 5, 8 use `nucert.py`. First extend H to a
maximal intersecting family (this does not lower the optimum); it then contains exactly one of a and its complement, for
every a. Let s be the least member size of this maximal H. By (*), a value above the target needs s = 2 (r=4,5) or
s = 3 (r=8), and a smallest member may be taken to be {0,..,s-1}. The script branches on this and at each leaf checks
in exact rational arithmetic a fractional cover y (y(h) >= 1 for every set h still allowed) of total at most the target;
LP duality then gives nu <= target. Runs: `nucert.py 4 5 3 2 20` (4 leaves), `nucert.py 5 9 5 2 20` (18 leaves),
`nucert.py 8 12 5 3 60` (3563 leaves, 6 s), all CERTIFIED. As a negative control, `nucert.py 4 8 5 2 9` correctly
refuses the false target 8/5. `check_wit.py` checks all the lower-bound weights with exact fractions.

**r = 9: nu_9 = 5/2.** Lower: 1234:1/2, 035:1/4, 256:1/4, 0467:1/2, 028:1/4, 368:1/4, 1578:1/2 (points 0..8).
Upper: by (*) only s = 3 can exceed 9/4. `nucert.py 9 5 2 3 1500 0 2` and `nucert.py 9 5 2 3 1500 1 2` are two halves of one
search tree (the breadth-first start is repeated identically in both). Both CERTIFIED (10339 and 155141 leaves, 25 s and 414 s).

| r | 3 | 4 | 5 | 6 | 7 | 8 | 9 |
|---|---|---|---|---|---|---|---|
| lower bound of Theorem A | 2k | ceil(3k/2) | ceil(5k/4) | k | ceil(3k/4) | ceil(5k/7) | ceil(2k/3) |
| known f(k,r) | 2k | ceil(3k/2) | ceil(5k/4) | k | open | open | open |

## Conjecture (not proved)
c_r = 1/(nu_r - 1) for every r >= 3. It holds for r <= 6 by the 1992 theorem, and at r = 7 it is Erdős's 3/4.

## What remains
- The upper bound limsup f(k,r)/k <= 1/(nu_r-1) for families on MORE than k*nu_r/(nu_r-1) vertices, for every r >= 7.
  This is the whole difficulty: Theorem B gives nothing useful when n is large.
- So existence of c_r is still open for every r >= 7, and so is c_7 = 3/4.
- Novelty: the r = 7 lower bound is already known (Fon-Der-Flaass, Kostochka, Woodall 1999, slightly stronger), and the
  sqrt(r) order is close to a reported asymptotic result. I could not consult Kostochka (Combinatorica 22, 2002), which
  may contain part of Theorem A. I found no source in prior_art.md stating nu_r, the r = 8 value or Theorem B.
