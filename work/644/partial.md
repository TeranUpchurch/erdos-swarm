# Erdős 644: partial result

Neither question is settled here. This file proves (A) a lower bound for every r, which equals the
1992 theorem exactly at r = 3,4,5,6 and gives 5/7 at r = 8 and 2/3 at r = 9, and (B) an upper bound in terms of the number of
vertices, which matches (A) for families on few vertices. Together they suggest a formula for c_r (unproved).
It also proves (C) a light-triple lemma and (D) a forbidden-window theorem. These give the conjectured value 2k/3 at r = 9
for families with no two members meeting in between about k/3 and 2k/3 points.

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

## Theorem C (round 3). Light triples, r = 6+3n
Let n >= 0, r >= 6+3n, k >= 1, and let t be an integer with t >= 2k/(n+2). Let F be k-uniform with property (r,2)
and at least r members. Suppose F contains E_1, E_2, E_3 with E_1 ∩ E_2 ∩ E_3 empty and |E_i ∩ E_j| <= t/2 for all i != j.
Then tau(F) <= t.

Proof. Write P_i = E_j ∩ E_l ({i,j,l} = {1,2,3}), p_i = |P_i|, Q_i = E_i \ (E_j ∪ E_l), q_i = |Q_i| = k - p_j - p_l.
The six sets are pairwise disjoint because there is no common point.
(1) Which pairs cover E_1, E_2, E_3. A point of P_i lies in E_j and E_l but not in E_i; a point of Q_i lies only in E_i;
other points lie in none. So a pair {x,y} meeting all three is of the form x in P_i and y in P_j ∪ P_l ∪ Q_i.
Hence the "bad pairs" are those in P_i x P_j (i != j) and in P_i x Q_i.
(2) Rows. We build 3+3n sets ("rows"), each of size <= t, such that every bad pair lies inside one row:
R_12 ⊇ P_1 ∪ P_2, R_13 ⊇ P_1 ∪ P_3, R_23 ⊇ P_2 ∪ P_3, and for each i the rows S_i^1, ..., S_i^n ⊇ P_i.
Every pair in P_i x P_j lies in R_ij. A row "belongs to i" if it contains P_i: these are R_ij, R_il and S_i^1..S_i^n.
It remains to put each point y of Q_i into some row belonging to i; then every pair in P_i x {y} lies in that row.
Free capacities: R_ij has t - p_i - p_j >= 0 and S_i^m has t - p_i >= 0 (since p_i <= t/2).
This is a transportation problem in which all points of Q_i have the same set of admissible rows, so by Hall's theorem
(with capacities, i.e. max-flow min-cut, integrally) it is solvable iff for every nonempty I ⊆ {1,2,3} the demand
sum_{i in I} q_i is at most the total free capacity of the rows belonging to some i in I. Write P = p_1+p_2+p_3.
 - I = {i}: capacity n(t-p_i) + (t-p_i-p_j) + (t-p_i-p_l), demand k - p_j - p_l. Condition: k <= (n+2)(t-p_i).
   True because t - p_i >= t/2 >= k/(n+2).
 - I = {i,j}: all three R-rows and the 2n solo rows of i and j. Capacity (2n+3)t - (n+2)(p_i+p_j) - 2p_l,
   demand 2k - p_i - p_j - 2p_l. Condition: 2k <= (2n+3)t - (n+1)(p_i+p_j). True because p_i+p_j <= t gives
   RHS >= (n+2)t >= 2k.
 - I = {1,2,3}: capacity n(3t - P) + 3t - 2P, demand 3k - 2P. Condition: 3k <= 3(n+1)t - nP. True because P <= 3t/2
   gives RHS >= 3(n+2)t/2 >= 3k.
So the rows exist, all of size <= t.
(3) If tau(F) > t, then for each of the 3+3n rows X there is a member E_X of F avoiding X. Consider E_1, E_2, E_3 and
the E_X (at most 6+3n <= r members; if some coincide or there are fewer than r, add further members of F to reach r
distinct ones, which cannot create a 2-cover). A pair {x,y} meeting E_1, E_2, E_3 is bad, so it lies inside some row X,
and E_X contains neither x nor y. So these members have no 2-point transversal, contradicting (r,2). QED

**Corollary C1 (small pairwise intersections).** Let r = 9 and t = ceil(2k/3), or r = 12 and t = ceil(k/2) (also r = 6, t = k).
If F is k-uniform with (r,2), at least r members, and |E ∩ F| <= t/2 for all distinct E, F in F, then tau(F) <= t.
This is exactly the conjectured value 1/(nu_r - 1) (= 2/3 at r = 9, 1/2 at r = 12) and it is sharp up to O(1) by Theorem A
(the extremal complete families have pairwise intersections >= t/2 - O(1), so they are at the boundary).
Proof. If some three members have no common point, Theorem C (n = 1 or 2) applies. Otherwise every three members share a
point, and then tau(F) <= ceil(k/2) <= t: split any member E into X, Y with |X|, |Y| <= ceil(k/2); if tau > ceil(k/2) there
are members avoiding X and avoiding Y, and these two together with E have no common point. QED

Remarks. (i) For n >= 3 Theorem C still holds but 2k/(n+2) exceeds the conjectured 1/(nu_r - 1) (e.g. r = 15: 2/5 against
nu_15 <= 15/4), and the 3-wise intersecting fallback (k/2) is too weak for the corollary.
(ii) Equivalently: if a (9,2) family has tau > ceil(2k/3), then every triple of members with no common point contains a pair
meeting in more than ceil(2k/3)/2 points. The whole difficulty for c_9 = 2/3 is therefore "heavy" triples. Computations
(round 3, notes.md) show the static 6-row method fails for heavy triples such as (p_1,p_2,p_3) = (k/2, k/2, 0).
(iii) Theorem C was sketched by hand in research.md (round 2, "light-triple lemma"); this is the first written proof here.
It is elementary and may well be folklore; it is recorded as a tool, not as a main result.

## Theorem D (round 3, second session). Forbidden window of intersections
Let n >= 1, r >= 6+3n, k >= 1, and let t be an integer with k/2 <= t <= k and t >= 2k/(n+2). Put T = max(t, 2k-2t).
Let F be k-uniform with property (r,2) and at least r members, and suppose NO two distinct members E, F of F satisfy
t/2 < |E ∩ F| <= T. Then tau(F) <= t.

**Corollary D1 (r = 9).** Let t = ceil(2k/3), so T = t. If no two members of a k-uniform (9,2)-family meet in more than t/2
and at most t points, then tau <= ceil(2k/3), the conjectured value. (A family with tau > ceil(2k/3) therefore has two members
meeting in between about k/3 and 2k/3 points. This is the r = 9 analogue of the "middle window" theorem claimed for r = 7 in
f3rnandomoreno's structure.tex, window (0.458k, 0.75k]. That one needs an entropy argument; here the window follows from Theorem C.)

Proof. Suppose tau(F) > t. Then every set of at most t points is disjoint from some member.
Take any member E_1 and any R ⊆ E_1 with |R| = k - t. Since |E_1 \ R| = t, some member E_2 is disjoint from E_1 \ R.
Then E_1 ∩ E_2 ⊆ R, so |E_1 ∩ E_2| <= k - t <= T (because t <= k). Hence, by hypothesis, |E_1 ∩ E_2| <= t/2.
Also |E_2 \ E_1| >= k - (k-t) = t >= 2t - k >= 0, so we can choose S ⊆ E_2 \ E_1 with |S| = 2t - k.
The set R ∪ S has k - t + 2t - k = t points, so some member E_3 is disjoint from R ∪ S. Then:
 - |E_3 ∩ E_1| <= |E_1 \ R| = t <= T, so |E_3 ∩ E_1| <= t/2 by hypothesis;
 - E_3 ∩ E_2 avoids S and avoids E_1 ∩ E_2 (which lies in R), so |E_3 ∩ E_2| <= k - (2t-k) - |E_1 ∩ E_2| <= 2k - 2t <= T,
   so |E_3 ∩ E_2| <= t/2 by hypothesis;
 - E_1 ∩ E_2 ∩ E_3 ⊆ R ∩ E_3 = ∅.
E_1, E_2, E_3 are distinct because their pairwise intersections have at most t/2 < k points.
So E_1, E_2, E_3 have empty common intersection and pairwise intersections at most t/2. Theorem C (with this n, r >= 6+3n and
t >= 2k/(n+2)) gives tau(F) <= t, a contradiction. QED

Remarks. (i) Only the three intersections among E_1, E_2, E_3 are used. So the hypothesis may be weakened to: for some member
E_1 and every choice of R and S above, the replies meet in sizes outside (t/2, T].
(ii) For r = 12 at the conjectured t = k/2 we get T = k, so Theorem D is just Corollary C1 there. It has content at r = 12 only
for t > k/2, e.g. t = 0.6k with window (0.3k, 0.8k].
(iii) The window cannot simply be shrunk by the same static method. The exact static values below show that a heavy pair
such as |E_1 ∩ E_2| = k/2 with E_3 disjoint from E_1 ∪ E_2 already needs rows bigger than 2k/3 (0.7167k), and so do disjoint
openings with profile (k/2, k/2, 0) (3k/4). These are computed values, not proved bounds.

## Exact static values at r = 9 (computation, round 3; `static_map.py`, `static_cont.py`, `exact_static.py`)
L(p) is the least possible maximum row size when the 2-covers of a triple with empty common intersection and profile
p = (p_1,p_2,p_3) (p_i = |E_j ∩ E_l|/k) must be covered by 6 rows. It is computed exactly by CP-SAT (integer masses, k = 120;
`opt` marked in `smapc12.txt`) or by SCIP (continuous). Values in units of k: L(1/3,1/3,0) = 2/3 (agrees with Theorem C, refuting
the old heuristic map12.txt, which said 0.722); L(1/2,1/2,1/2) = 2/3; L(2/3,1/3,1/3) = 2/3; L(5/12,5/12,1/3) = 2/3;
L(1/2,1/2,0) = 3/4; L(3/4,1/4,1/4) = 17/24; L(5/12,0,0) = 2/3; L(1/2,0,0) = 0.7167; L(5/12,5/12,0) = 0.7083.
This is a finite computation and not part of any theorem; it locates the obstacle (heavy pairs, nearly disjoint openings).

## Conjecture (not proved)
c_r = 1/(nu_r - 1) for every r >= 3. It holds for r <= 6 by the 1992 theorem, and at r = 7 it is Erdős's 3/4.

## What remains
- The upper bound limsup f(k,r)/k <= 1/(nu_r-1) for families on MORE than k*nu_r/(nu_r-1) vertices, for every r >= 7.
  This is the whole difficulty: Theorem B gives nothing useful when n is large.
- So existence of c_r is still open for every r >= 7, and so is c_7 = 3/4.
- Novelty: the r = 7 lower bound is already known (Fon-Der-Flaass, Kostochka, Woodall 1999, slightly stronger), and the
  sqrt(r) order is close to a reported asymptotic result. I could not consult Kostochka (Combinatorica 22, 2002), which
  may contain part of Theorem A. I found no source in prior_art.md stating nu_r, the r = 8 value or Theorem B.
