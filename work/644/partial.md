# Erdős 644: partial result

Neither question is settled here. This file proves (A) a lower bound for every r, which equals the
1992 theorem exactly at r = 3,4,5,6 and gives 5/7 at r = 8 and 2/3 at r = 9, and (B) an upper bound in terms of the number of
vertices, which matches (A) for families on few vertices. Together they suggest a formula for c_r (unproved).
It also proves (C) a light-triple lemma and (D) a forbidden-window theorem. These give the conjectured value 2k/3 at r = 9
for families with no two members meeting in between about k/3 and 2k/3 points. (F) (round 4) shrinks that window to
between k/3 and 7k/12 (at the cost of +1). (G) (round 5) shrinks it to between k/3 and 5k/9, and gives the window (t/2, k-2t/3]
for every target t in [2k/3, 3k/4]. (K) (round 7) handles heavy triples with one reply-dependent member (two explicit
families of profiles, including the corner that limits Javilop's static 33/46 chain). (L) (round 8) proves
f(k,9) <= 0.71k + O(1) (computer-certified, exact independent checker), below every bound claimed elsewhere for r = 9.
[Round 9: the round-8 certificate has a gap (see the correction after Theorem L). (L2) (round 9) proves the stronger
f(k,9) <= 0.705k + O(1) with a strictly checked certificate and three new reply lemmas M1, N1, N2, and (L3) the same
proof gives f(k,9) <= 0.701k + O(1).] [Round 10: (L4) f(k,9) <= 0.695k + O(1), by raising the light threshold to 0.42k
(Lemma A, a certified light cube) and a new reply lemma D; not yet refereed.] [Round 12: (L5) 0.6925k, refereed.]
[Round 14: (B+) an anchored version of Theorem B: tau <= (n+k)/4 + 9 for (9,2)-families on n vertices (also r = 7: (2n+k)/6 + 7,
r = 8: (3n+2k)/10 + 8), tight at n = nu_r k/(nu_r - 1) and with smaller slope than Theorem B; not yet refereed.]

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
(iii) [CORRECTED in round 4] An earlier version said that a heavy pair |E_1 ∩ E_2| = k/2 with E_3 disjoint from
E_1 ∪ E_2 needs rows bigger than 2k/3. That came from an evaluator bug (classes with no bad pair were forced into rows) and is
false: for profile (x,0,0) the only bad pairs are P_1 x Q_1; cut P_1 in 2 and Q_1 in 3 to get 6 rows of size x/2 + 1/3 <= 2/3 for x <= 2/3.
The disjoint opening (k/2,k/2,0) does need more than 2k/3 statically (area argument: the bad-pair graph is bipartite with
area 3/4 k^2, while 6 rows of size t cover at most 6t^2/4). Theorem F below shrinks the window to (t/2, 7k/12].

## Exact static values at r = 9 (computation, round 3; `static_map.py`, `static_cont.py`, `exact_static.py`)
L(p) is the least possible maximum row size when the 2-covers of a triple with empty common intersection and profile
p = (p_1,p_2,p_3) (p_i = |E_j ∩ E_l|/k) must be covered by 6 rows. It is computed exactly by CP-SAT (integer masses, k = 120;
`opt` marked in `smapc12.txt`) or by SCIP (continuous). Values in units of k: L(1/3,1/3,0) = 2/3 (agrees with Theorem C, refuting
the old heuristic map12.txt, which said 0.722); L(1/2,1/2,1/2) = 2/3; L(2/3,1/3,1/3) = 2/3; L(5/12,5/12,1/3) = 2/3;
L(1/2,1/2,0) = 3/4; L(3/4,1/4,1/4) = 17/24.
[CORRECTED in round 4] The old values L(5/12,0,0) = 2/3, L(1/2,0,0) = 0.7167 and L(5/12,5/12,0) = 0.7083 are wrong: when some p_i = 0
the old evaluator forced the isolated class Q_i into a row. Corrected upper bounds (cov.py, explicit LP covers): L(x,0,0) <= x/2+1/3;
L(5/12,5/12,0) <= 0.6875; L(1/2,1/3,0) <= 0.6905; L(4/9,4/9,0) <= 0.7083 (the area test gives >= 0.679).
This is a finite computation and not part of any theorem; it locates the obstacle (heavy pairs, nearly disjoint openings).

## Theorem F (round 4). A smaller forbidden window at r = 9
Let r >= 9, k >= 1, t = ceil(2k/3) and beta = ceil(7k/12). Let F be k-uniform with property (r,2) and at least r members,
and suppose NO two members E, F satisfy t/2 < |E ∩ F| <= beta. Then tau(F) <= max(t, 2 ceil(k/3)) <= ceil(2k/3) + 1.

Compared with Theorem D (window (t/2, t]), the excluded window shrinks from (k/3, 2k/3] to (k/3, 7k/12].
(Research round 4 sketched this with 5k/9 in place of 7k/12. I could not verify its transitivity step at 5/9. The 7/12 below
comes from a simple count; the closing step itself works down to 5/9.)

Proof. Suppose tau(F) > max(t, 2 ceil(k/3)). Then every set of at most t points is disjoint from some member. Call a pair of
distinct members CLOSE if they meet in more than beta points, and DISTANT otherwise. By hypothesis a distant pair meets in at most t/2 points.
Put d = 2k - t - 2beta. Then d <= 2k - 2k/3 - 7k/6 = k/6.

Step 1 (distant pairs are small): every distant pair E_1, E_2 has a := |E_1 ∩ E_2| <= d.
Let I = E_1 ∩ E_2 and choose U_1 ⊆ E_1 \ I, U_2 ⊆ E_2 \ I of sizes floor((t-a)/2) and ceil((t-a)/2). This is possible because
a <= t/2, so (t-a)/2 <= t/2 <= k - a. Let E_3 be a member disjoint from I ∪ U_1 ∪ U_2 (t points). Then
|E_3 ∩ E_i| <= k - a - (t-a-1)/2 = k - (t+a-1)/2 for i = 1, 2. If a >= d+1 = 2k - t - 2beta + 1, this is <= beta, so E_3 is not close
to E_1 or to E_2. Both intersections are then <= t/2, and E_1 ∩ E_2 ∩ E_3 ⊆ I ∩ E_3 = ∅. So E_1, E_2, E_3 is a light triple, and
Theorem C (n = 1, r >= 9, t >= 2k/3) gives tau <= t, a contradiction. (E_3 differs from E_1, E_2 because it meets each in <= t/2 < k points.)

Step 2 (no three pairwise distant members). Let X, Y, Z be pairwise distant. By Step 1 the set J = (X∩Y) ∪ (X∩Z) ∪ (Y∩Z) has at most
3d <= k/2 <= t points, so some member D is disjoint from J. The traces D∩X, D∩Y, D∩Z are pairwise disjoint. If D were close to two of
them, say X and Y, then |D| >= |D∩X| + |D∩Y| >= 2(beta+1) > k, which is impossible since beta >= 7k/12 > k/2. So D is distant from two of
them, say X and Y. Then D, X, Y have empty common intersection (D avoids X∩Y) and all pairwise intersections <= t/2: a light triple,
so tau <= t by Theorem C. Contradiction.

Step 3 (closeness is transitive). Let X, Y be close, Y, Z close, and suppose X, Z are not close (so distant). Inside Y,
|X ∩ Y ∩ Z| >= |X∩Y| + |Z∩Y| - k >= 2beta + 2 - k. But |X ∩ Y ∩ Z| <= |X ∩ Z| <= d = 2k - t - 2beta by Step 1. So 4beta + 2 <= 3k - t.
With beta >= 7k/12 and t >= 2k/3 the left side is >= 7k/3 + 2 and the right side is <= 7k/3. Contradiction.
So "equal or close" is an equivalence relation on F. Members in different classes are distant.

Step 4 (at most two classes, and the one-class case). Three classes would give three pairwise distant members, which Step 2 rules out.
If there is only one class, take any member E and split it into X, Y with |X| = ceil(k/2), |Y| = floor(k/2). Since tau > ceil(k/2)
(because t >= ceil(k/2)), some member avoids X. It meets E in <= k/2 < beta points, so it is not close to E, which contradicts having one class.
So there are exactly two classes C_1 and C_2. Since tau(F) <= tau(C_1) + tau(C_2) and tau(F) > 2 ceil(k/3), we may assume tau(C_2) > ceil(k/3).

Step 5 (four members of C_2 with no common point). Take B_1 in C_2 and split it into three parts of size <= ceil(k/3). For each part
there is a member of C_2 avoiding it: B_2, B_3, B_4. Then B_1 ∩ B_2 ∩ B_3 ∩ B_4 = ∅. All pairs among the B_i are close (they lie in one class),
and this forces them to be distinct.

Step 6 (closing). Take any A in C_1, so |A ∩ B_i| <= d for each i. Let V = B_1 ∪ ... ∪ B_4 and, for y in V, M(y) = {i : y not in B_i}.
M(y) is nonempty because no point lies in all four B_i. We build rows R_1, ..., R_4 of size <= t such that R_i ⊇ A ∩ B_i and every y in V
lies in R_j for some j in M(y). This is a capacitated assignment: bin i has free capacity c_i = t - |A∩B_i| >= t - d. By Hall's theorem
(max-flow min-cut, integral), it suffices that for every nonempty J ⊆ {1,2,3,4}, N(J) := #{y in V : M(y) ⊆ J} <= sum_{i in J} c_i.
Note: B_i close to B_j gives |B_i \ B_j| <= k - beta - 1 =: e. Key inequality: e <= t - d, i.e. 3k - 2t - 1 <= 3beta, which holds since
3beta >= 7k/4 >= 5k/3.
 - |J| = 1, J = {j}: N(J) <= |B_i ∩ B_l ∩ B_m| ({i,l,m} the other indices) <= |B_i \ B_j| <= e <= t - d <= c_j.
 - |J| = 2, J = {i,j}, others l, m: N(J) <= |B_l ∩ B_m|. The sets B_i ∩ B_l ∩ B_m and B_j ∩ B_l ∩ B_m are disjoint (no common point)
   and each has size >= |B_l ∩ B_m| - e (because |B_l \ B_i| <= e). So |B_l ∩ B_m| <= 2e <= 2(t-d) <= c_i + c_j.
 - |J| = 3, missing i: N(J) <= |B_i| = k <= 3(t - d), since t - d >= 2k/3 - k/6 = k/2.
 - J = {1,2,3,4}: N(J) = |V|. Each point of V lies in deg(y) in {1,2,3} of the B_i, and deg - (2/3) C(deg,2) >= 1 for deg = 1,2,3. Summing,
   |V| <= sum_i |B_i| - (2/3) sum_{i<j} |B_i ∩ B_j| <= 4k - (2/3)*6(beta+1) = 4(k - beta - 1) = 4e <= 4(t - d) <= c_1+c_2+c_3+c_4.
So the rows exist. For each i let G_i be a member disjoint from R_i (|R_i| <= t).
Claim: the members A, B_1, ..., B_4, G_1, ..., G_4 (at most 9; add further members if some coincide or r > 9) have no 2-point transversal.
Let {x,y} meet all of them. Some point, say x, lies in A. The point y is in V: otherwise x would lie in all four B_i. Let j be the index
with y in R_j and j in M(y), i.e. y not in B_j. Since {x,y} meets B_j, x is in B_j, so x is in A ∩ B_j ⊆ R_j. So x, y are both in R_j,
and G_j contains neither. Contradiction. This contradicts property (r,2), r >= 9. QED

Remarks. (i) Only Step 3 needs beta >= 7k/12. Steps 1, 2, 4, 5 and 6 work for beta >= 5k/9 (Step 6: e <= t - d iff 3beta >= 3k - 2t - 1).
So proving transitivity of closeness for beta in [5k/9, 7k/12) would give window (k/3, 5k/9].
(ii) A (9,2)-family with tau > ceil(2k/3) + 1 therefore contains two members meeting in between k/3 and 7k/12 points.

## Theorem G (round 5). Window (k/3, 5k/9], and a version for every t between 2k/3 and 3k/4
Let r >= 9, and let k, t, beta be integers with 2k/3 <= t <= 3k/4 (or t = ceil(2k/3)), t >= k/2, beta >= k - 2t/3, k/2 <= beta < k.
Let F be k-uniform with property (r,2) and at least r members, and suppose NO two members satisfy t/2 < |E ∩ F| <= beta.
Then tau(F) <= max(t, 2 ceil(k/3)).
In particular (t = ceil(2k/3), beta = ceil(5k/9), k >= 3): if no two members meet in (t/2, ceil(5k/9)], then tau(F) <= ceil(2k/3)+1.
This contains Theorem F (whose window is larger).

Proof. As for Theorem F, with d = 2k - t - 2beta and with a new Step 3. Suppose tau(F) > max(t, 2 ceil(k/3)). From beta >= k - 2t/3 we get
d <= t/3. CLOSE means meeting in more than beta points; other pairs of distinct members are DISTANT and meet in at most t/2 points.
Step 1 (distant pairs meet in at most d points): the proof in Theorem F uses only a <= t/2, t <= k, ceil((t-a)/2) <= k-a (true: t+a+1 <= 9k/8+1 <= 2k
for k >= 2; k = 1 is vacuous since beta < k forces no integer beta >= k/2), and k-(t+a-1)/2 <= beta for a >= d+1 = 2k-t-2beta+1. All hold.
Step 2 (no three pairwise distant members): the proof uses 3d <= t and 2(beta+1) > k. Both hold.
Step 3 (new; closeness is transitive). Let X, Y be close, Y, Z close, and suppose X, Z are distinct and distant.
Choose R_0 ⊆ X ∩ Y with |R_0| = k - beta (possible: |X∩Y| > beta >= k/2 >= k - beta) and R_1 ⊆ Z \ Y with
|R_1| = min(|Z \ Y|, max(0, k-2beta+d-1)). Then |R_0|+|R_1| <= max(k-beta, 2k-3beta+d-1) = max(k-beta, 4k-t-5beta-1) <= t:
first k - beta <= k/2 <= t; second, 5beta >= 5k - 10t/3 and 4k - 2t <= 5k - 10t/3 iff t <= 3k/4 (for t = ceil(2k/3) with t > 3k/4 see the end).
So some member D is disjoint from R_0 ∪ R_1. Now |D∩X| <= beta and |D∩Y| <= beta, so (as beta < k) D differs from X and Y and is distant from both;
by Step 1 |D∩X|, |D∩Y| <= d. Also D ≠ Z since |Z∩Y| > beta. By Step 2 the members D, X, Z are not pairwise distant, so D is close to Z:
|D∩Z| >= beta+1. Hence |D ∩ (Z\Y)| >= beta+1-d > 0 (d <= t/3 <= k/3 < beta). But |Z\Y| <= k-beta-1. If R_1 = Z\Y, then D ∩ (Z\Y) = ∅, a contradiction.
Otherwise |R_1| >= k-2beta+d-1, so |D∩(Z\Y)| <= (k-beta-1)-(k-2beta+d-1) = beta-d, a contradiction.
Step 4: as in Theorem F (needs ceil(k/2) <= t and k/2 <= beta). Step 5 is unchanged.
Step 6: with e = k-beta-1, the inequalities used are e <= t-d, i.e. 3k-2t-1 <= 3beta (true, since 3beta >= 3k-2t), and, for |J| = 3, k <= 3(t-d)
(true, since t-d >= 2t/3 and 2t >= k). The rest is unchanged.
Remaining rounding case: t = ceil(2k/3) > 3k/4 happens only for k = 1, 2, 4, 5 (t - 2k/3 <= 2/3 forces k < 8). For k <= 5 with beta >= k-2t/3 and beta >= k/2
one checks 5beta >= 4k-2t-1 directly: k=1: no beta < k; k=2 (t=2): beta >= 1, 5 >= 3; k=4 (t=3 = 3k/4, already covered); k=5 (t=4): beta >= 3, 15 >= 11. QED

Remarks. (i) The idea of avoiding a piece of X ∩ Y in Step 3 is from Javilop's unreviewed r = 9 preprint (via research.md); the proof above is self-contained.
(ii) So a (9,2)-family with tau > t+1 (2k/3 <= t <= 3k/4) contains two members meeting in more than t/2 and at most ceil(k-2t/3) points.

## Theorem K (round 7). One adaptive member against a heavy triple (r = 9)
(Lemmas K1, K2 were sketched by hand in research.md round 7. The proof below was re-derived and every load re-checked
in round 7, including the filler totals, which the sketch did not write out.)

Let r >= 9, k >= 1, and let t be an integer with 2k/3 <= t <= 3k/4. Let F be k-uniform with property (r,2) and at least r
members. Suppose F contains E_1, E_2, E_3 with E_1 ∩ E_2 ∩ E_3 = ∅. Write P_1 = E_2 ∩ E_3, P_2 = E_1 ∩ E_3, P_3 = E_1 ∩ E_2,
x = |P_1|, s = |P_2| + |P_3|, Q_i = E_i \ (E_j ∪ E_l). (Index 1 may be any of the three indices: relabel.) If either
 (K1) x + s <= t, 2x <= 3t - k and 3s <= 3t - k, or
 (K2) s <= t <= x + s, 2x <= 3t - k, 4x + 3s <= 7t - 2k and 2x + 3s <= 4t - k,
then tau(F) <= t + 2.

Proof. Suppose tau(F) > t + 2. Then every set of at most t + 2 points misses some member. Recall (Theorem C, step (1)) that a
2-cover of E_1, E_2, E_3 is a pair in P_i x P_j (i != j) or in P_i x Q_i. |Q_1| = k - s, |Q_2| = k - x - |P_3|, |Q_3| = k - x - |P_2|.
We pick one member G avoiding a request R of t points, and then five ROWS R_1..R_5 of at most t+2 points each such that every
pair {u,v} that meets E_1, E_2, E_3 and G lies inside one row. Then the members E_1, E_2, E_3, G and members H_j avoiding R_j
(j = 1..5) are at most 9 members with no 2-point transversal (a 2-cover of all of them meets E_1, E_2, E_3 and G, so it lies in
some R_j, which H_j misses), contradicting (r,2) (add further members if some coincide). Write G_i = G ∩ Q_i, g_i = |G_i|,
g_23 = g_2 + g_3. "Halves" (thirds, quarters) of a set are a partition into 2 (3, 4) parts whose sizes differ by at most 1;
each such part exceeds its exact share by less than 1. Below, all inequalities first are proved for the exact shares;
each row is a union of at most two split parts, so its true size is at most the bound plus 2.

(K1) Let R = P_1 ∪ P_2 ∪ P_3 ∪ (t - x - s points of Q_1) (possible since t - x - s <= k - s). G misses R. A pair in P_i x P_j
has no point in G, so the pairs meeting E_1, E_2, E_3, G are those in P_i x G_i, i = 1,2,3. Here g_1 <= k - s - (t-x-s) = k - t + x,
and g_1 + g_2 + g_3 <= k because the G_i are disjoint subsets of G.
 Case A, g_1 >= k - t + s. Rows R_1..R_4 = (half of P_1) ∪ (half of G_1), all four combinations: every pair of P_1 x G_1 is in
 one of them, size (x + g_1)/2 <= (2x + k - t)/2 <= t since 2x <= 3t - k. R_5 = P_2 ∪ P_3 ∪ G_2 ∪ G_3, size s + g_23 <= s + k - g_1 <= t.
 Case D, k - 2t + 2s <= g_1 < k - t + s. Let c = max(0, (g_1 - x/2)/2) and C ⊆ G_1 with |C| = c. R_1 = P_1 ∪ C, R_2 and R_3 =
 (half of P_1) ∪ (G_1 \ C). A pair (p,g) of P_1 x G_1 lies in R_1 if g is in C, otherwise in R_2 or R_3. If g_1 >= x/2 all three
 have size 3x/4 + g_1/2 < 3x/4 + (k - t + s)/2 <= 3x/4 + (k - x)/2 = k/2 + x/4 <= t (using s <= t - x, and x <= t <= 4t - 2k as
 t >= 2k/3). If g_1 < x/2 the sizes are x <= t and x/2 + g_1 < x. R_4, R_5 = P_2 ∪ P_3 ∪ (half of G_2 ∪ G_3), size
 s + g_23/2 <= s + (k - g_1)/2 <= s + (2t - 2s)/2 = t.
 Case S, g_1 < k - 2t + 2s. R_1, R_2 = P_1 ∪ (half of G_1), size x + g_1/2 < x + s + k/2 - t <= k/2 <= t. R_3, R_4, R_5 =
 P_2 ∪ P_3 ∪ (third of G_2 ∪ G_3), size s + g_23/3 <= s + k/3 <= t since 3s <= 3t - k.
(K2) Let R = P_2 ∪ P_3 ∪ (t - s points of P_1) (possible since s <= t <= x + s). Put W = G ∩ P_1, w = |W| <= x + s - t, and
P_1' = P_1 \ W. Now w + g_1 + g_2 + g_3 <= k and g_1 <= k - s. A pair meeting E_1, E_2, E_3 and G is: in P_1 x P_j (j = 2,3) with
the P_1 point in W; or in P_1 x Q_1 with the P_1 point in W or the Q_1 point in G_1; or in P_j x Q_j (j = 2,3) with the Q_j point
in G_j (P_j misses G); pairs in P_2 x P_3 miss G. So all such pairs lie in W x (P_2 ∪ P_3 ∪ Q_1), P_1 x G_1, P_2 x G_2 or
P_3 x G_3. Every row below contains W, so it suffices that every point of P_2 ∪ P_3 ∪ Q_1 lies in some row and that the three
boards P_1 x G_1, P_2 x G_2, P_3 x G_3 are covered. The FILLER Φ = Q_1 \ G_1 (size f = k - s - g_1) can go into any rows;
it fits iff the rows without it have size <= t each and total size + f <= 5t (then split Φ into the free spaces).
 Case A, g_1 >= k - t + s. R_1..R_4 = W ∪ (half of P_1') ∪ (half of G_1), four combinations, size (x + w + g_1)/2 <=
 (x + (x+s-t) + (k-s))/2 = (2x + k - t)/2 <= t. R_5 = W ∪ P_2 ∪ P_3 ∪ G_2 ∪ G_3, size w + s + g_23 <= s + k - g_1 <= t.
 Total + f = 2(x+w+g_1) + (w+s+g_23) + (k-s-g_1) = 2x + 3w + g_1 + g_23 + k <= 2x + 2w + 2k <= 4x + 2s + 2k - 2t <= 5t, because
 4x + 2s <= 4x + 3s <= 7t - 2k.
 Case D, k - 2t + 2s + w <= g_1 < k - t + s. Let c = max(0, (g_1 - (x-w)/2)/2), C ⊆ G_1 with |C| = c. R_1 = W ∪ P_1' ∪ C, size x + c;
 R_2, R_3 = W ∪ (half of P_1') ∪ (G_1 \ C), size (x+w)/2 + g_1 - c. If c > 0 both equal 3x/4 + w/4 + g_1/2 < 3x/4 + (x+s-t)/4 +
 (k-t+s)/2 = x + 3s/4 + k/2 - 3t/4 <= t by 4x + 3s <= 7t - 2k; if c = 0 both are <= x <= t. R_4, R_5 = W ∪ P_2 ∪ P_3 ∪ (half of
 G_2 ∪ G_3), size w + s + g_23/2 <= w + s + (k - w - g_1)/2 <= t by the case condition. Total + f = 2x + 3w + 2g_1 - c + 2s + g_23
 + (k - s - g_1) <= 2x + 3w + s + k + (k - w) = 2x + 2w + s + 2k <= 4x + 3s + 2k - 2t <= 5t.
 Case S, g_1 < k - 2t + 2s + w. R_1 = W ∪ P_1' ∪ G_1, size x + g_1 < x + k - 2t + 2s + (x + s - t) = 2x + 3s + k - 3t <= t by
 2x + 3s <= 4t - k. R_2..R_5 = W ∪ P_2 ∪ P_3 ∪ (quarter of G_2 ∪ G_3), size w + s + g_23/4 <= (x + s - t) + s + k/4 <= t, because
 x + 2s <= 2t - k/4 [from 2x + 3s <= 4t - k: x + 2s <= 2t - k/2 + s/2, and s <= 2t - k (from 2(t - s) + 3s <= 2x + 3s <= 4t - k)
 <= k/2]. Total + f = (x + g_1) + 4(w + s) + g_23 + (k - s - g_1) <= x + 4w + 3s + k + (k - w - g_1) <= x + 3w + 3s + 2k <=
 4x + 6s + 2k - 3t <= 5t by 2x + 3s <= 4t - k.
In every case the rows exist (sizes <= t + 2 after rounding), which gives the contradiction. QED

Consequences (units of k). At t = 0.71k: K1 covers every triple with |Z| = x + s <= 0.71 and x <= 0.565, s <= 0.3767; K2 covers
x + s >= 0.71, x <= 0.565, 4x + 3s <= 2.97, 2x + 3s <= 1.84. Since Theorem G's window top at t is k - 2t/3 <= (3t - k)/2 for
t >= 9k/13, K1 removes for such t every triple whose largest intersection is in the window and whose Z = P_1 ∪ P_2 ∪ P_3 has
at most t points (take x = the largest intersection, so x > t/2 and s <= t - x < t/2 <= t - k/3, so the condition 3s <= 3t - k
holds automatically). The corner (d0, d0, b) = (0.1167, 0.1167, 0.5333)k at t = 0.70k satisfies K2 (4x+3s = 2.833 <= 2.9,
2x+3s = 1.767 <= 1.8). This is the first proved use of an
adaptive (reply-dependent) row in the r = 9 problem here; it removes the corner (d0, d0, b) that stops Javilop's static chain.
It does NOT by itself give a new bound on f(k,9): the remaining profiles of the Theorem-G chain are listed in notes.md.

## Theorem L (round 8). f(k,9) <= 0.71k + O(1)
**REFEREE (between rounds 8 and 9): NOT PROVED AS WRITTEN (now implied by Theorem L3, which is checked). The hand argument checks out, but the certificate check skips atoms whose partners vanish at a vertex, which breaks the vertex-to-leaf convexity step; 9 vertices fail the correct test. See REFEREE_r8.md and run verify8_strict.py.**
**Statement.** There is an absolute constant C such that every k-uniform family with property (9,2) has tau <= 71k/100 + C.
(This is below 33/46 = 0.7174, the best bound claimed elsewhere for r = 9 (Javilop, unreviewed), and below 11/15 (Crick).
The conjectured value is 2/3, by Theorem A.) The proof is a hand argument (the chain of Theorem G plus two new "reply lemmas")
that reduces everything to finitely many polytopes, plus a computer certificate for those polytopes, checked by an
independent exact verifier.

Notation. tau0 = 71/100. Lengths are in units of k unless an integer is meant. For k <= k0 the bound holds with C = 2k0
since tau <= f(k,3) = 2k; families with fewer than 9 members have tau <= 8. Fix T = ceil(tau0 k) + C0 (C0 an absolute
constant fixed at the end) and suppose tau(F) > T, so every set of at most T points misses a member. "x = y up to O(1)"
means |x - y| <= c for an absolute c; all constants below are absolute. For k large, 2k/3 <= T <= 3k/4.

**Step 1 (a minimal window pair).** By Theorem G (with t = T, beta = ceil(k - 2T/3)) and tau > T >= 2 ceil(k/3), some two
members meet in more than T/2 and at most beta points. Let p0 be the least such size. So no two members meet in a size in
(T/2, p0), and every pair meets in <= T/2 ("distant") or >= p0 ("close") points.

**Step 2 (distant pairs are small).** If |X cap Y| = a <= T/2 then a <= 2k - T - 2p0 + 1. Proof: let I = X cap Y and let D avoid
I plus floor((T-a)/2) points of X \ I and ceil((T-a)/2) points of Y \ I (T points in all; possible as T + a <= 2k). Then
|D cap X|, |D cap Y| <= k - (T+a-1)/2. If a > 2k - T - 2p0 + 1 both are < p0, hence <= T/2 (Step 1, they are < p0 <= beta);
D cap X cap Y is empty; so X, Y, D is a light triple and Theorem C (n = 1, t = T) gives tau <= T. Contradiction.

**Step 3 (the extremal triple).** Among all pairs (E1, E2) with |E1 cap E2| = p0 and all members E3 disjoint from E1 cap E2,
choose one minimising q := max(|E1 cap E3|, |E2 cap E3|); name them so that q = |E1 cap E3| >= r := |E2 cap E3|.
Write P3 = E1 cap E2 (p0 points), P2 = E1 cap E3 (q), P1 = E2 cap E3 (r), Q_i = points of E_i only; E1 cap E2 cap E3 is empty.
(i) q <= k - (T + p0 - 1)/2: the balanced request (P3 plus about (T-p0)/2 points of each of E1 \ P3, E2 \ P3) has a reply
that is a candidate. (ii) EXTREMALITY: every member G disjoint from P3 has max(|G cap E1|, |G cap E2|) >= q.
(iii) each of q, r is distant (<= min(T/2, 2k-T-2p0+1), Step 2) or close (>= p0).
Scaled by k and up to O(1/k), with lam = (2-tau0)/3 = 0.43, b = 1-2tau0/3, h(p) = 1-tau0/2-p/2, d(p) = 2-tau0-2p, the profile
z = (p, q, r) therefore lies in the piece matching its TYPE:
 - B  (q, r distant, p >= lam): lam <= p <= b, 0 <= r <= q <= min(tau0/2, d(p));
 - LL (q, r distant, p <= lam): tau0/2 <= p <= lam, 0 <= r <= q <= tau0/2;
 - LH (q close, r distant): tau0/2 <= p <= lam, p <= q <= h(p), 0 <= r <= tau0/2;
 - HH (q, r close): tau0/2 <= p <= lam, p <= r <= q <= h(p).
(If q is close, p0 <= q <= k - (T+p0-1)/2 forces p <= lam + O(1/k); if p > lam + O(1/k) both are distant.)
By Hoffman's bound (A. J. Hoffman, J. Res. Nat. Bur. Standards 49 (1952) 263-265: for a fixed matrix A, a point satisfying
Az >= b - eps is within H_A |eps| of the nonempty polyhedron Az >= b) there is a point z* of that piece with |z - z*| = O(1/k).

**Step 4 (what a certificate leaf proves).** The certificate (below) splits each piece into polytopes ("leaves"), each with one
TEST that holds at all its vertices, hence on the whole leaf (every test is convex in z). Let z* lie in the leaf.
 (a) STATIC PATTERN: for each of the six atoms P1,P2,P3,Q1,Q2,Q3 a nonempty set of masks (subsets of six rows), such that
   for every "bad" atom pair (P_i,P_j) and (P_i,Q_i) every mask of one meets every mask of the other, and the masses m_a(z*)
   can be split over the masks of a with all six row loads <= tau0. ROUNDING: the true atoms have sizes k m_a(z*) + O(1);
   split each in the same proportions (floors) and put the remainder (O(1) points) on one of its masks. Each row then has
   <= tau0 k + O(1) <= T points (choose C0 large). Every pair meeting E1, E2, E3 lies in P_i x P_j or P_i x Q_i (Theorem C,
   step (1)), hence inside one row. Members avoiding the six rows plus E1, E2, E3 are 9 members with no 2-cover: contradiction.
 (b) K1 for the index p (Theorem K) at tau0 with margin O(1/k) absorbed by C0 (apply Theorem K with t = T - 2): tau <= T.
 (c) REPLY LEMMA adB (piece B; test: p+q+r >= tau0, q+r <= 1/2, p+q+r <= 49/50, r <= p+tau0-1-1/1000). Request
   R = P1 u P2 u (T - q - r points of P3) (if p0 + q + r < T take all of P1 u P2 u P3 and pad with other points). Let G avoid R,
   W = G cap P3, w = |W|, g = |G cap Q3|, hh = |G cap (Q1 u Q2)|, x = p0, s = q + r. Then |G cap E1| <= k - T + r + O(1) < p0,
   so G is distant from E1. The triple E1, E3, G has empty common part (G misses P2) and |E1 cap E3| = q is distant; if G were
   distant from E3 it would be light (Theorem C). So G is close to E3: g >= p0. Next, |G cap E2| = w + |G cap Q2|: if G is
   distant from E2 (case A) then w + |G cap Q1| and w + |G cap Q2| are <= d(p0) + O(1/k); otherwise (case B) w + hh >= p0, which
   needs g + p0 <= 1, i.e. p0 <= 1/2 + O(1/k). Also w <= x + s - tau0, g <= 1 - s, w + g + hh <= 1, hh <= 2 - 2x - s.
   So z_G = (x, s, w, g, hh) satisfies, up to O(1/k), the constraints of the polytope "rep A" or "rep B" listed below, and
   Hoffman gives a certified point z_G* within O(1/k). Its leaf has a 5-row pattern on the reduced atoms
   W, P3 \ W, G cap Q3, Q3 \ G, P1 u P2, G cap (Q1 u Q2), covering the bad atom pairs
   (W, P1uP2), (W, Q3\G), (W, G cap Q3), (P3\W, G cap Q3), (P1uP2, G cap (Q1uQ2)).
   These contain every pair meeting E1, E2, E3 and G: P1 x P2 misses G; P_i x P3 needs its P3 point in W; P3 x Q3 needs a point
   of G, i.e. lies in W x Q3 or (P3\W) x (G cap Q3); P_i x Q_i (i = 1,2) needs the Q_i point in G (merging P1,P2 and Q1,Q2 only
   adds pairs). Rounding as in (a) gives 5 rows of size <= T; with E1, E2, E3, G and members avoiding the rows, 9 members have no
   2-cover. Contradiction.
 (d) REPLY LEMMA adC / adC2 (piece LH; tests p+q+r >= tau0, p + r <= 1/2 (adC) or <= 11/20 with q >= 2/5 (adC2),
   p+q+r <= 49/50, r <= q+tau0-1-1/1000). Request R = P1 u P3 u (T - p0 - r points of P2). G avoids P3, so by extremality
   max(|G cap E1|, |G cap E2|) >= q, while |G cap E1| <= k - T + r + O(1) < q. Hence g := |G cap Q2| = |G cap E2| >= q.
   With x = q, s = p0 + r, W = G cap P2, hh = |G cap (Q1 u Q3)|: w <= x + s - tau0, g >= x, g <= 1 - s, w + g + hh <= 1,
   hh <= 2 - 2x - s: the polytope "rep C". The board is the same as in (c) with P2 in the role of P3 (pairs P1 x P3 miss G).
   Same conclusion.
 (e) adBx / adCx: p + q + r >= 1 + 1/1000 together with the hypothesis on r (and p + r <= tau0 for adCx, so that the request
   fits): the lemma forces g >= p0 (resp. >= q) but g <= k - s < p0 (resp. < q). Contradiction.
In all cases tau <= T, contradicting the assumption. QED, given the certificate.

**The certificate** (round 8; scripts eng8.py, stat8.py, adB8.py, cert8.py; checker verify8.py; data cert8_*.pkl).
Profile pieces B, LL, LH, HH as above at tau0 = 71/100 (tests: static 6-row patterns, K1/K2 for each index, adB, adBx,
adC, adC2, adCx). Reply polytopes in z = (x, s, w, g, hh), all with box bounds, x + s >= tau0, w <= x + s - tau0, g >= x,
g <= 1 - s, w + g + hh <= 1, hh <= 2 - 2x - s, x + s <= 49/50:
  rep0 = rep A, x in [1/2, b], s <= 1/2;  rep1 = rep A, x in [43/100, 1/2], s <= 1/2;  rep2 = rep B, x in [43/100, 1/2], s <= 3/5;
  rep3 = rep C, x in [71/200, 187/400], s <= 1/2;  rep4 = rep C, x in [2/5, 187/400], s <= 11/20;
  rep A adds s <= 2 d(x), hh <= 2(d(x) - w), w <= d(x);  rep B adds s <= 2 d(x), w + hh >= x.
These cover what (c), (d) need: in B, x = p0 in [lam, b] = [43/100, b], s = q + r <= 1/2, and case B only for x <= 1/2;
in LH, x = q in [p0, h(p0)] within [tau0/2, 1 - 3tau0/4] = [71/200, 187/400].
`python verify8.py cert8_prof_B.pkl cert8_prof_LL.pkl cert8_prof_LH.pkl cert8_prof_HH.pkl cert8_rep0.pkl ... cert8_rep4.pkl`
re-encodes every root polytope and every linear test from the formulas above (it imports nothing from the search code),
checks that each tree's splits are complementary half-spaces (so its leaves cover the root), enumerates the vertices of every
leaf by brute force over all n-subsets of its constraints and solves them exactly in rationals, checks linear tests exactly,
and for patterns checks cross-intersection on the bad pairs, nonempty masks for every atom, and an explicit split
(from an LP, rationalised and rescaled per atom to the exact mass) with all exact row loads <= 71/100. Output: all 9 files OK;
29 leaves, 434 vertex checks (B: static x4, K1p, adB; LL, HH: one static pattern each; LH: static, adC, adC2).
Negative controls (`python neg8.py`): a tree with one leaf removed, a tampered pattern, and a wrong linear test are all REJECTED.

**CORRECTION (round 9).** verify8.py drops, at a vertex, every atom whose bad-pair neighbours all have mass 0 there (e.g. Q1
at a vertex with r = 0). That breaks the convexity argument: at a nearby point with r > 0 (in particular the real profile,
which Step 3 only places within O(1/k) of the leaf) Q1 must be placed. With the strict rule (every atom of positive mass
placed), `python verify8s.py` REJECTS cert8_prof_B.pkl (vertex (0.43, 0.355, 0)) and cert8_rep2.pkl. So the round-8
certificate does not prove Theorem L as written. The STATEMENT of Theorem L still holds, because Theorem L2 below
(strictly checked) gives the stronger bound 0.705k + O(1).

Weakest points for a referee: (1) the O(1)/Hoffman bookkeeping in Step 3-4, which is routine but not written with explicit
constants; (2) the extremal choice in Step 3 is over ALL minimal pairs, so the same triple serves every piece, and adC uses
it only through (ii); (3) the vertex enumeration of the checker is a float prefilter (tolerance 1e-8) followed by exact
solving: a vertex could only be missed if the float solve of a nonsingular 3x3 or 5x5 rational system were off by more than
1e-8, which does not happen for these small integer-coefficient systems.

## Theorem L2 (round 9). f(k,9) <= 0.705k + O(1)
**Statement.** There is an absolute constant C such that every k-uniform family with property (9,2) has tau <= 141k/200 + C.

The chain is that of Theorem L (Steps 1-3 unchanged, tau0 = 141/200, T = ceil(tau0 k) + C0, lam = (2-tau0)/3, b = 1-2tau0/3,
h(p) = 1-tau0/2-p/2, d(p) = 2-tau0-2p; pieces B, LL, LH, HH as there). Only the leaf tests change: the old reply lemmas
adB/adC are no longer used, and three new reply lemmas replace them. Each kills a PRIVATE class with its request.
(The idea of avoiding a whole private class plus one point of a double, so that one trace drops strictly below a
threshold, is Javilop's r = 7 'first reply', via research.md round 9.) Notation as in Step 3: P3 = E1 cap E2 (p = p0),
P2 = E1 cap E3 (q), P1 = E2 cap E3 (r), q >= r, Q_i the private parts; E1 cap E2 cap E3 is empty.

**Lemma M1** (all pieces; profile test q >= 1-tau0, r <= q+tau0-1). Request R = P3 u Q1 u {one point of P2} u S2, where
P1 is contained in S2, S2 is contained in E2 \ P3 = P1 u Q2, |S2| = T-k+q-1 (possible: r k <= T-k+qk-1 by the test and the
slack C0; |R| = T). Let G avoid R. Then G cap E1 lies in P2 minus a point, so |G cap E1| < q. G avoids P3 = E1 cap E2, so
(E1, E2, G) is a candidate in the extremal choice of Step 3, and EXTREMALITY gives max(|G cap E1|, |G cap E2|) >= q; hence
g := |G cap E2| = |G cap (Q2 \ S2)| >= q. Also g <= |Q2 \ S2| = 2k-T-p-q+1. With W = G cap P2 (w < q) and N = G cap Q3 (n):
w + g + n <= k. The 2-covers of E1, E2, E3 that also meet G are: P1 x P2 with the P2 point in W; P2 x P3 with the P2 point
in W; P2 x Q2 with the P2 point in W or the Q2 point in G; P3 x Q3 with the Q3 point in N. (P1 x P3 and P1 x Q1 miss G: G
avoids P1, P3, Q1.) So it suffices to cover the bad atom pairs (W, P3), (W, Phi), (W, G2), (P2 \ W, G2), (P3, N) of the
six atoms W, P2 \ W, G2 = G cap Q2, Phi = P1 u (Q2 \ G), P3, N by five rows of size <= T. Scaled reply state
z = (p, q, w, g, n) lies (up to O(1/k)) in the polytope rep M1:
  t/2 <= p <= b, q >= 1-tau0, q <= h(p), q <= 2-tau0-2p, w <= q, q <= g <= 2-tau0-p-q, w + g + n <= 1
(q <= 2-tau0-2p holds in every piece: in B by the cap, in LL, LH, HH because p <= lam makes 2-tau0-2p >= h(p) >= q).

**Lemma N1** (pieces B, LL, where q is distant; profile test q >= 1/20, r <= p+tau0-1). Request R = P2 u Q1 u {one point
of P3} u S3, P1 inside S3 inside E3 \ P2 = P1 u Q3, |S3| = T-k+p-1. Let G avoid R. Then |G cap E1| <= p0-1 < p0, so by the gap
(Step 1) G is distant from E1, and by Step 2 w := |G cap P3| = |G cap E1| <= min(T/2, 2k-T-2p0+1). The triple (E1, E3, G) has
empty common part (G misses P2 = E1 cap E3), and |E1 cap E3| = q is distant. If G were distant from E3, it would be a light
triple and Theorem C gives tau <= T. So g := |G cap E3| = |G cap (Q3 \ S3)| >= p0, and g <= 2k-T-p-q+1. With N = G cap Q2:
the live pairs are P1 x P3 and P2 x P3 with the P3 point in W, P3 x Q3 with the P3 point in W or the Q3 point in G, and
P2 x Q2 with the Q2 point in N (P1 x P2 and P1 x Q1 miss G). This is the board of M1 with (A, B) = (P2, P3):
atoms W, P3 \ W, G3 = G cap Q3, Phi = P1 u (Q3 \ G), P2, N. Polytope rep N1, z = (q, p, w, g, n):
  1/20 <= q <= t/2, t/2 <= p <= b, w <= t/2, q <= 2-tau0-2p, w <= p, p <= g <= 2-tau0-p-q, w + g + n <= 1, w <= 2-tau0-2p.
(If q > 2-tau0-2p there is no admissible g: contradiction directly.)

**Lemma N2** (piece B; profile test q >= 1/5, p >= 12/25, r >= p+tau0-1). As N1 but with S3 inside P1 (|S3| = T-k+p-1 <= r).
Now G may keep K = G cap P1 with |K| <= r-(T-k+p-1). G is again distant from E1 and close to E3 (same argument; the common
part of E1, E3, G is still empty). Over-approximating (all of Q3 may lie in G), the live pairs lie in the bad atom pairs
(W,K), (W, P1 \ G), (W, Q3), (W, P2), (P3 \ W, K), (P3 \ W, Q3), (K, P2), (K, Q1), (P2, N) of the eight atoms
W, P3 \ W, K, P1 cap S3, Q3, P2, N = G cap Q2, Q1. (Check: P1 x P2 needs K; P1 x P3 needs W or K; P2 x P3 needs W;
P1 x Q1 needs K, as G misses Q1; P2 x Q2 needs N, as G misses P2; P3 x Q3 needs W or a Q3 point of G.) The masses are taken
at their maxima (K = r-(tau0+p-1)), which only adds pairs. Polytope rep N2, z = (q, p, r, w, n):
  1/5 <= q <= t/2, max(lam, 12/25) <= p <= b, r <= t/2, w <= t/2, r >= tau0+p-1, w + n <= 1-p, n <= 1-p-r, q <= 2-tau0-2p,
  r <= q, w <= 2-tau0-2p.

In each lemma, if five rows of size <= T cover the live pairs, then E1, E2, E3, G and five members avoiding the rows are 9
members with no 2-cover: contradiction. Rounding and the O(1/k) slack are handled exactly as in Theorem L, Step 4, with one
correction: the certificate must place EVERY atom of positive mass at every vertex (see the correction above), and an atom of
mass 0 at the certified point z* (true size O(1)) is put on one of its masks, at cost O(1) per row.

**The certificate** (scripts cert9.py, verify9.py; data cert9_{prof_B,prof_LL,prof_LH,prof_HH,M1,N1,N2}_141_200.pkl).
`python verify9.py 141 200` (independent re-encoding of all regions, tests and boards; exact vertex enumeration; coverage of
each tree by complementary splits; STRICT pattern loads; check that every piece lies in the profile range of the reply roots):
  prof_B OK 7 leaves (tests K1p, N1, N2, static), prof_LL OK 2 (K1p, static), prof_LH OK 2 (M1, static), prof_HH OK 2 (static),
  M1 OK 3 leaves 56 vertices, N1 OK 3 leaves 100 vertices, N2 OK 3 leaves 72 vertices.
`python neg9.py 141 200`: a removed leaf, a tampered mask, N2 used in LL, M1 used where its condition fails, and an
overloaded pattern are all REJECTED. QED, given the certificate.

Weakest points: the same O(1)/Hoffman bookkeeping as Theorem L, and the float prefilter in the vertex enumeration
(tolerance 1e-8, exact re-solve). The lemmas use extremality (M1) and the gap rule plus Theorem C (N1, N2) only through the
inequalities listed in the polytopes.

## Theorem L3 (round 9). f(k,9) <= 0.701k + O(1)
**REFEREE (between rounds 9 and 10): CHECKED.** Lemmas by hand, verify9.py at 701/1000 (also with exact vertex dedupe), and 10,500 random interior points (sample9.py). See REFEREE_r9.md. Routine O(1) bookkeeping remains.
Same proof as Theorem L2 with tau0 = 701/1000: the same pieces, the same three reply lemmas M1, N1, N2 with the same profile
tests (the constants 1/20, 1/5, 12/25 unchanged), static 6-row patterns and K1. Certificate: cert9_*_701_1000.pkl.
`python verify9.py 701 1000`: prof_B OK 7 leaves (K1p, N1, N2, static), prof_LL OK 2 (K1p, static), prof_LH OK 2 (M1, static),
prof_HH OK 2 (static), M1 OK 3 leaves 56 vertices, N1 OK 2 leaves 70 vertices, N2 OK 8 leaves 198 vertices; ALL OK.
`python neg9.py 701 1000`: all five tampered certificates REJECTED.
(The verifier also encodes a fourth lemma M2, the form of M1 with S2 inside P1 for r slightly above q+t-1; it is not used.)

Why the method stops near 0.70: at the HH corner (p, q, r) = (t/2, h(t/2), ~0.375) at t = 0.70 the static six-row value is
exactly 0.70 (CP-SAT with exact masses, N = 400, 800, 1600). So below 0.70 that corner needs a reply lemma. At t = 0.70 itself
every piece and reply polytope except a neighbourhood of that single point is certified (round 9, notes.md).

## Theorem L4 (round 10). f(k,9) <= 0.695k + O(1)
**REFEREE (between rounds 10 and 11): CHECKED.** Lemmas A, G', M2, D by hand; verify10.py ALL OK; 11,160 random interior points (sample10.py). See REFEREE_r10.md.
**Statement.** There is an absolute constant C such that every k-uniform family with property (9,2) has tau <= 139k/200 + C.
(Not yet refereed. Certificate: `python final10.py 139 200 21 50` builds cert10f_*_139_200_21_50.pkl; `python verify10.py 139 200 21 50`
prints ALL OK.) The new ingredient: the light threshold t/2 of Theorem C is raised to dl = 21/50 = 0.42 > t/2 = 0.3475 by a
certified LIGHT CUBE, which removes the HH corner (t/2, h(t/2), .) that stopped Theorem L3; plus a new reply lemma D for piece B
whose certificate also uses the static cover of a DERIVED triple (E1, E3, G).

Notation: tau0 = 139/200, dl = 21/50, T = ceil(tau0 k) + C0, lam = (2-tau0)/3, b = 1-2tau0/3, h(p) = 1-tau0/2-p/2,
d(p) = 2-tau0-2p; lengths in units of k; O(1) handled exactly as in Theorem L (rounding of patterns, Hoffman's bound). Suppose
tau(F) > T. A triple of members is LIGHT if its common intersection is empty and its three pairwise intersections have at most
dl k points.

**Lemma A (no light triple).** If tau(F) > T then F has no light triple.
Proof. Suppose not. Among all light triples choose one whose sorted pair sizes (max, median) are lexicographically least; name it
so that P3 = E1 cap E2 (p), P2 = E1 cap E3 (q), P1 = E2 cap E3 (r), p >= q >= r; profile z = (p, q, r) in the cube
C_light = {dl >= p >= q >= r >= 0}. The certificate (piece 'light') splits C_light into polytopes, each with one test valid at
all its vertices: (a) a static 6-row pattern (as in Theorem L Step 4(a)); (b) K1/K2 of Theorem K for some index (tau <= T);
(c) M1L: test q >= 1-tau0, r <= q+tau0-1. Request P3 u Q1 u {one point of P2} u S2 (P1 in S2 in E2 \ P3, |S2| = T-k+q-1).
G avoids it; G cap E1 lies in P2 minus a point, so |G cap E1| < q; the triple (E1, E2, G) has empty common part and pair
sizes p, |G cap E1|, g = |G cap E2|. If g < q, all three are <= p <= dl, so it is light with max p and median < q, contradicting
the choice. So g >= q, and g <= |Q2 \ S2| = 2-tau0-p-q. This is Lemma M1's state polytope with p <= dl, q <= p (root R_M1L)
and M1's board. (d) N1L: test r <= p+tau0-1, q >= 1/20. Request P2 u Q1 u {one point of P3} u S3 (P1 in S3 in E3 \ P2,
|S3| = T-k+p-1). Then |G cap E1| < p; the triple (E1, E3, G) has empty common part (G misses P2) and sizes q, |G cap E1|, g =
|G cap E3|. If g < p then either q < p (max < p) or q = p (max p, median < q): both contradict the choice. So g >= p:
Lemma N1's polytope with q <= p <= dl (root R_N1L). (e) N2L: test p+tau0-1 <= r <= p+tau0-1+3/50, q >= 3/10. Same request
with S3 inside P1; the same argument gives |G cap E3| >= p, i.e. w + n <= 1-p: Lemma N2's board (root R_N2L).
In each case five rows of size <= T plus E1, E2, E3, G give 9 members with no 2-cover, or the static/K case gives tau <= T.
Contradiction. QED

**Lemma G' (window).** Theorem G holds with "distant" meaning "meets in at most dl k points": if tau(F) > max(T, 2ceil(k/3)),
then some two members meet in more than dl k and at most beta = ceil(k - 2T/3) points.
Proof. The proof of Theorem G uses Theorem C only to exclude triples with empty common part and all pairs distant; Lemma A does
this for the new meaning of distant. Step 1 needs a <= dl k only for (T-a)/2 <= k-a (true). Steps 2-6 are unchanged
(they use 3d <= T, 2(beta+1) > k, d <= T/3 < beta, which do not involve the threshold; dl < beta since 0.42 < b = 0.5367). QED

**Chain.** As Theorem L Steps 1-3 with dl in place of T/2: p0 = least intersection size in (dl k, beta]; every pair meets in
<= dl k (distant) or >= p0 (close) points; distant pairs meet in <= 2k-T-2p0+1 points (Step 2, using Lemma A); the extremal triple
of Step 3 (q = max trace minimal). Pieces (z = (p,q,r), q >= r): B: p in [max(lam,dl), b], q,r <= dl, q <= d(p);
LL: p in [dl, lam], q,r <= dl; LH: p in [dl, lam], p <= q <= h(p), r <= dl; HH: p in [dl, lam], p <= r <= q <= h(p).
(If q is close, p <= q <= h(p) forces p <= lam.) Lemma M1 (extremality) and M2 apply in every piece as before; Lemma N1 and the
N2-type lemmas (gap rule + Lemma A) in B and LL, with w <= dl or w <= d(p) from Step 2.
New tests in B (each with its own reply certificate, all strict):
 - N2b, N2c, N2d: Lemma N2 restricted to bands p+tau0-1 <= r <= p+tau0-1+bn with (p range, q >=, bn) = ([lam, 12/25], 3/10, 3/50),
   ([47/100, 12/25], 1/5, 1/50), ([12/25, b], 1/5, 1/25). State z = (q,p,r,w,n,T3) with T3 = |G cap E3| (p <= T3 <= 2-tau0-p-q,
   w+n+T3 <= 1). Leaves may use Lemma N2's 5-row board OR the static 6-row cover / K1/K2 of the derived triple (E1, E3, G),
   which has empty common part (G misses P2) and pair sizes (q, w, T3) (G cap E1 = W because G misses P2 and Q1).
 - LEMMA D (new). Test p in [a, b'], q >= c, r >= d', r >= p+tau0-1 for the four boxes (a,b',c,d') = (23/50,49/100,8/25,8/25),
   (47/100,12/25,1/5,19/100), (9/20,47/100,1/5,1/5), (12/25,27/50,1/5,1/5). Request: all of P2, a set U3 of k-p0-q+1 points of P3,
   and S3 inside P1 with |S3| = T-k+p0-1 (total T). Let G avoid it; W = G cap P3 (w <= 2p+q-1), K = G cap P1 (k <= r-(tau0+p-1)),
   g_i = |G cap Q_i|. Then |G cap E1| = w+g1 <= p0-1, so G is distant from E1 (gap) and w+g1 <= d(p) (Step 2). The triple
   (E1, E3, G) has empty common part and q distant, so by Lemma A G is close to E3: k+g3 >= p. Case c: G close to E2
   (w+k+g2 >= p); case d: distant (w+k+g2 <= d(p)). Also w+k+g1+g2+g3 <= 1. The live pairs (2-covers of E1,E2,E3 meeting G):
   P1xP2 needs K; P1xP3 needs K or W; P2xP3 needs W; P1xQ1 needs K or G1; P2xQ2 needs G2 (P2 misses G); P3xQ3 needs W or G3.
   Board: atoms W, P3\W, K, P1\K, P2, G1, Q1\G1, G2, G3, Q3\G3 with bad pairs (W,K), (W,P1\K), (P3\W,K), (K,P2), (W,P2), (W,G3),
   (W,Q3\G3), (P3\W,G3), (K,G1), (K,Q1\G1), (P1\K,G1), (P2,G2), and 5 rows; alternatively the derived triple (E1,E3,G) with
   pair sizes (q, w+g1, k+g3), by a static 6-row pattern or K1/K2. State z = (q,p,r,w,k,g1,g2,g3), 8 dimensions.
Profile tests used (verify10 output): light {static, M1, N1, N2L}; B {static, N1, N2b, N2c, N2d, D1, D2, D3} (K1p at one leaf of
an earlier run; not needed now); LL {static, M1, N1, N2L (reply root N2LL: w <= dl)}; LH {static, M1, M2 (band 3/50)}; HH {one
static pattern}.

**Certificate.** `python verify10.py 139 200 21 50` (independent of the search code: re-encodes every root, test and board; exact
vertex enumeration by double description with the combinatorial adjacency test (checked against brute force by vtest10.py);
coverage by complementary splits; strict pattern loads (every atom of positive mass split over its masks, exact row loads <= tau0);
K-tests with one index for the whole leaf; projection check that every profile cell using a reply lemma satisfies the profile
constraints of that lemma's root). Output: P_light 10 leaves, P_B 24, P_LL 16, P_LH 4, P_HH 1; reply roots R_M1, R_M1L, R_M2,
R_N1, R_N1L, R_N2L, R_N2LL, X_N2b, X_N2c, X_N2d, X_D1c, X_D1d, X_D2c, X_D2d, X_D3c, X_D3d all OK (about 7,700 vertex checks).
ALL OK. QED, given the certificate.

Weakest points: (1) Lemma A's lex-min argument (hand proof above; it is the only new hand step besides Lemma D's derivation);
(2) the same O(1)/Hoffman bookkeeping as Theorem L; (3) in Lemma D the bounds w+g1 <= d(p) and w+k+g2 <= d(p) drop the
weaker "<= dl" (a relaxation, so sound).

## Theorem L5 (round 12). f(k,9) <= 0.6925k + O(1)
**Statement.** There is an absolute constant C such that every k-uniform family with property (9,2) has tau <= 277k/400 + C.
**REFEREE (between rounds 11 and 12): CHECKED.** K1+, Lemmas T and U by hand; verify11.py CHECKED; verify12.py parts 0 and 1 OK; 18,881 random reply/member states drawn from the definitions pass (sample11.py, worst load 0.69239). See REFEREE_L5.md.

Notation: tau0 = t = 277/400, dl = 21/50, T = ceil(t k) + C0, lam = (2-t)/3, b = 1-2t/3, d(p) = 2-t-2p; lengths in units of k; O(1)
terms are handled as in Theorem L (pattern rounding, Hoffman's bound, C0 large). The chain (Lemma A, Lemma G', the least window size p = p0,
the extremal triple with P3 = E1 cap E2 (p), P2 = E1 cap E3 (q), P1 = E2 cap E3 (r), q >= r, pieces light / B / LL / LH / HH) is
that of Theorem L4, with tau0 replaced by 277/400. Lemmas M1 (LL, LH, HH; M1L in 'light') and N1 (B, LL; N1L in 'light') are used unchanged,
with new certificates of their reply polytopes. (M1 is allowed in B too: only extremality is used.) What is new is the
treatment of all remaining profiles: lemmas D, N2, M2 of Theorem L4 are replaced by two general reply lemmas, and K1 by K1+.

**Test K1+.** Index i, x = |P_i|, s = the sum of the other two pair sizes. K1+: x+s <= t, 9x+2s <= 15t-5, 3x+2s <= 6t-2, 3s <= 3t-1.
It gives tau <= T for a triple with empty common part. (Sketched in research.md round 11.) Proof: Theorem K's proof (units k = 1), same requests; the condition 2x <= 3t-1 was used only in Case A.
 K1+, Case A (g_1 >= 1-t+s): if g_1 <= 2t-x use the old 2x2 grid ((x+g_1)/2 <= t). If g_1 > 2t-x, split P_1 = A u B with |A| = min(x, t-g_1/2)
 (t-g_1/2 >= 0 as g_1 <= 1 <= 2t). Two rows: A u (half of G_1), size <= t. Three rows: B u Z_j, where Z_1, Z_2, Z_3 partition G_1 with
 sizes chosen below, one of them also containing P_2 u P_3 u G_2 u G_3, of size m = s+g_23 <= s+1-g_1. They fit iff |B|+m <= t and 3|B|+g_1+m <= 3t.
 If B is empty these read m <= t, g_1+m <= 3t; m <= t as g_1 >= 1-t+s, and g_1+m <= 1+s <= 3t. Else |B| = x-t+g_1/2 and 3|B|+g_1+m <=
 3x-3t+3g_1/2+1+s <= 3t iff g_1 <= 4t-2x-2(1+s)/3, true because g_1 <= 1-t+x and 9x+2s <= 15t-5. And |B|+m <= x-t-g_1/2+s+1 <= t since
 g_1 > 2t-x gives |B|+m < 3x/2-2t+s+1 <= t by 3x+2s <= 6t-2. Every pair of P_1 x G_1 lies in a row. Cases D and S are unchanged.
K2+ (notes.md, kplus.py) is not used by any leaf of the certificate below, so it is not part of the proof.

**Lemma T (unconditional reply).** Let E1, E2, E3 have empty common part, pair sizes as above, and let A_i in [0, |P_i|], A_1+A_2+A_3 = t,
p+q+r <= 2-t. Let G avoid A_i points of each P_i. Put u_i = |G cap P_i|, g_i = |G cap Q_i|. We may enlarge G cap (E1 u E2 u E3) to a set of exactly
k points of E1 u E2 u E3 still avoiding the request (possible: |E1 u E2 u E3| - t = 3-(p+q+r)-t >= 1); this only enlarges the set of pairs meeting E1, E2, E3 and G. So u+g sums to 1,
u_i <= |P_i|-A_i, g_i <= |Q_i|. The 2-covers of E1, E2, E3 are the pairs of P_i x P_j and P_i x Q_i, and such a pair meets G iff one of its points
lies in G. MAIN BOARD: the 12 atoms P_i cap G, P_i \ G, Q_i cap G, Q_i \ G, with bad pairs (X cap G, Y cap G), (X cap G, Y \ G), (X \ G, Y cap G)
for each of the six pairs {X,Y} = {P_i,P_j}, {P_i,Q_i}. If five rows of size <= T cover the bad pairs, then E1, E2, E3, G and five members avoiding
the rows are 9 members with no 2-cover, a contradiction. No structural hypothesis is used. A profile cell is won by Lemma T for one
affine request if its polytope of states (p,q,r,u,g) is split into leaves, each with one 5-row pattern of the main board, or one
of the profile tests (static 6-row pattern, K+, M1, N1).

**Lemma U (gap-rule reply; piece B).** Here G avoids A_i points of each of the six atoms P_1,P_2,P_3,Q_1,Q_2,Q_3 (sum of A = t) and possibly,
for one index h, one more point of E_h, where the points of E_h not in the request number at most p before this point is added; then
|G cap E_h| <= p0-1. Let T_i = |G cap E_i| = u_j+u_l+g_i, and drop the enlargement of G: only sum u + sum g <= 1 is used. Then:
 (1) by the choice of p0 and Step 2, each T_i is DISTANT (<= min(dl, d(p))) or CLOSE (>= p); T_h is distant if the extra point was used;
 (2) if G misses P_1 (resp. P_2), the triple (E2,E3,G) (resp. (E1,E3,G)) has empty common part and its pair P_1 (resp. P_2) is distant in piece B,
     so by Lemma A its other two pairs T_j, T_l are not both distant;
 (3) if G misses P_3, extremality gives max(T_1,T_2) >= q; so if both are distant, T_1 >= q or T_2 >= q.
For every remaining close/distant label of (T_1,T_2,T_3) the states form a polytope; it is split into leaves, each with a 5-row pattern of the main board, or, for an i with
P_i fully avoided, a static 6-row pattern (or K1+) for the DERIVED triple (E_j,E_l,G), which has empty common part and pair sizes
(|P_i|, T_j, T_l). Each leaf gives a contradiction as before. (If G equals one of the E's, its trace on it is k and counts as close.)
Lemma D of Theorem L4 is the case A = (t-1+p, q, 1-p-q, 0,0,0), h = 1, called D21_0_0 in the files. The other requests used:
T = (t/3,t/3,t/3); T1 = (r, q, t-q-r); T2 = (r, (t-r)/2, (t-r)/2); E = |P_i|-(p+q+r-t)/3; TE = (T+E)/2; D21_0_1/2 = (0, q, 1-p-q, 0, 0, 0) plus
(t-1+p)/2 of P_1 and of Q_3, h = 1.

**Certificate** (tests with exact rational re-checking; the search code is not trusted):
 - `python verify11.py 277 400 P_light P_LL P_LH P_HH R_M1 R_M1L R_N1 R_N1L`: light 32 leaves (22 static, 2 K1+, 2 N1L, 6 Lemma T cells), LL 23 (13 static, 1 K1+, 3 N1, 6 Lemma T),
   LH 7 (3 static, 1 M1, 3 Lemma T), HH 1 static pattern; reply roots R_M1 8 leaves, R_M1L 1, R_N1 4, R_N1L 5: ALL OK.
 - `python verify12.py 277 400 <part> 2` for part = 0, 1: piece B, 188 leaves (51 static, 1 K1+, 45 N1) including 91 Lemma U cells (requests D21_0_0 41, TE 14, T 12, T1 11, T2 8,
   D21_0_1/2 5); the checker re-derives every case of (1)-(3) itself, demands a tree for every nonempty case polytope (also for lower-dimensional
   ones), enumerates vertices by exact double description (tested against linear programming), and checks cross-intersection and exact loads.
   RESULT: see the line "Status" below.
 - `python neg12.py 277 400`: tampered certificates are rejected; random profiles of piece B are covered.
**Status:** all checks passed (24 Dec, round 12). verify11.py: ALL OK. verify12.py on the whole of piece B: 188 leaves, 91 Lemma U cells, 403 case
polytopes (21 empty), 157,198 vertex checks, 564 main-board and 17 derived-triple patterns, only Lemma N1 used from the old lemmas: OK (14 min in
one process; use parts to split it). neg12.py: all 16 tampered certificates rejected, 3,000 random profiles of B covered. QED, given the certificate.
Weakest points: Lemma U's case list (hand proof above); the O(1)/Hoffman bookkeeping as in Theorem L; Lemma A as in Theorem L4.

Why the method stops near 0.69: on the line q = r = d(p), p in [0.45,0.47], the replies are rigid and reproduce the profile; static values
(CP-SAT, N = 1000, upper bounds) are 0.692 there at t = 0.6925 and 0.691-0.693 at t = 0.69 (see notes.md, round 12).

## Theorem B+ (round 14). Anchored vertex bound for r = 7, 8, 9
**Statement.** Let F be a k-uniform family with property (r,2) and at least r members, and let n = |V| where V is the union of
the members. Then
 - r = 7: tau(F) <= (n-k)/3 + k/2 + 7 = (2n+k)/6 + 7;
 - r = 8: tau(F) <= 3(n-k)/10 + k/2 + 8 = (3n+2k)/10 + 8   (for n <= 6k);
 - r = 9: tau(F) <= (n-k)/4 + k/2 + 9 = (n+k)/4 + 9.
At n = nu_r k/(nu_r - 1) (= 7k/4, 12k/7, 5k/3) these equal k/(nu_r - 1) = 3k/4, 5k/7, 2k/3, the value of the complete family
(Theorem A), so they are tight there up to O(1). For larger n they are strictly better than Theorem B (slopes 1/3, 3/10, 1/4
against 1/nu_r = 3/7, 5/12, 2/5). Consequence: a (7,2)-family with tau >= (3/4+eps)k needs n >= (7/4+3 eps)k - O(1) vertices
(Theorem B gave 7/4 + 7eps/3); a (9,2)-family with tau >= (2/3+eps)k needs n >= (5/3+4 eps)k - O(1) (Theorem B: 5/3 + 5eps/2).
For example a (9,2)-family with tau > 0.69k + 9 has more than 1.76k vertices.

**Proof.** Fix any member E0 and put A = V \ E0 (|A| = n-k), B = E0 (|B| = k). Rows are indexed 1..r-1. We split A into parts
A_S and B into parts B_S, where S runs over given "masks" (subsets of the row indices), and let row R_j be the union of all
parts whose mask contains j. Suppose tau(F) > max_j |R_j|. Then for each j some member E_j avoids R_j. Consider the r members
E0, E1, ..., E_{r-1} (if some coincide, add further members of F to have r distinct ones; this cannot create a 2-cover).
For a point x let M(x) = {i : x not in E_i}. A point of A_S lies outside E0 and inside every R_j (j in S), so M(x) contains
{0} u S. A point of B_S lies inside every R_j (j in S), so M(x) contains S. By the Observation (after the Definition), the r
members have no 2-cover as soon as these lower bounds are pairwise intersecting, i.e. as soon as
 (i) any two B-masks intersect, and (ii) every A-mask meets every B-mask   (two A-points share 0).
That contradicts (r,2), so tau(F) <= max_j |R_j|. Part sizes: split A and B into parts whose sizes are the targets below
rounded up or down (possible since the targets of A sum to n-k and those of B to k), so each part exceeds its target by less
than 1; a row is a union of some of the parts and there are at most 8 parts in each case below, so every row exceeds its
target load by less than 8 <= r.
 - r = 7 (rows 1..6). A-masks {1,2}, {3,4}, {5,6}, each with 1/3 of A. B-masks {1,3,5}, {2,4,5}, {2,3,6}, {1,4,6}, each with
   1/4 of B. (i): the six intersections are {5}, {3}, {1}, {2}, {4}, {6}. (ii): each B-mask takes one row from each A-pair.
   Each row lies in one A-mask and in exactly two B-masks, so every row has load (n-k)/3 + 2k/4.
 - r = 9 (rows 1..8). A-masks {2,4}, {1,6}, {5,7}, {3,8}, each with 1/4 of A. B-masks {1,2,3,7}, {3,4,6,7}, {1,4,5,8},
   {2,5,6,8}, each with 1/4 of B. (i): intersections {3,7}, {1}, {2}, {4}, {6}, {5,8}. (ii): each B-mask contains one row of
   each A-pair (e.g. {1,2,3,7} contains 2, 1, 7, 3). Each row lies in one A-mask and two B-masks: load (n-k)/4 + 2k/4.
 - r = 8 (rows 1..7). Put x = (n-k)/(5k) (so x <= 1 iff n <= 6k). A-masks {1,2} and {2,6} with x k each, {4,5} and {3,7} with
   (3x/2) k each (total (5x)k = n-k). B-masks {2,3,4} and {2,5,7} with (1/4 - x/4) k each, {1,3,5,6} and {1,4,6,7} with
   (1/4 + x/4) k each (total k). (i): {2,3,4} n {1,3,5,6} = {3}, n {2,5,7} = {2}, n {1,4,6,7} = {4}; {1,3,5,6} n {2,5,7} = {5},
   n {1,4,6,7} = {1,6}; {2,5,7} n {1,4,6,7} = {7}. (ii): {1,2} meets them in 2,1,2,1; {2,6} in 2,6,2,6; {4,5} in 4,5,5,4;
   {3,7} in 3,3,7,7. Loads (in units of k): row 1: x + 2(1/4+x/4) = 1/2 + 3x/2; row 2: 2x + 2(1/4-x/4) = 1/2 + 3x/2;
   rows 3, 4, 5, 7: 3x/2 + (1/4-x/4) + (1/4+x/4) = 1/2 + 3x/2; row 6: x + 2(1/4+x/4) = 1/2 + 3x/2. So every row has load
   k/2 + 3(n-k)/10.  QED
(`python chkbplus14.py` re-checks (i), (ii), the masses and all row loads in exact rational arithmetic at 200 values of n.)
(The masks were found by CP-SAT, `bplus14.py r N tl n...` (uses `conf14.completion`); CP-SAT reports these values as the
best it finds for this one-anchor scheme at every n tried, e.g. r = 9: 0.68 at n = 1.72, 0.6875 at 1.745 (grid 1/400), 0.70
at 1.8, 0.725 at 1.9, 0.75 at 2.0; so the formulas are probably optimal for one anchor, but that is not claimed.)
Remark. Outside a set U: if E0 is inside U and the rows are built on U only, a point x outside U is harmless unless it lies
in all E_j, j in S, for some B-mask S (x outside E0 gives 0 in M(x); A-patterns contain 0; so only B-patterns can fail).
This is why the scheme is not a bound for general families: replies may share points outside U.

## Lemma Abs (round 14, a tool; not yet used in a theorem). Two anchors with absorption (r = 9)
**Statement.** There is a constant C such that the following holds. Let F be k-uniform with property (9,2), T = 0.69k + C, and
let E1, E2 be members with |E1 n E2| = 0.455k (up to O(1)). Split E1 n E2, E1 \ E2, E2 \ E1 into parts with the masks (subsets of
the row indices 2..8) and sizes (units of k):
 E1 n E2: {3,5,6,7} 0.135, {2,3,4,8} 0.3175, {2,3,4,5,8} 0.0025;
 E1 \ E2: {2,5,7} 0.18, {4,6,7} 0.17, {3,5,6,7} 0.015, {3,4,6,8} 0.01, {5,6,8} 0.17;
 E2 \ E1: {4,5} 0.18, {2,6} 0.1825, {7,8} 0.1825,
and let R_j be the union of the parts whose mask contains j. Then |R_j| <= 0.6825k + 8 for every j and |R_3| <= 0.48k + 8.
If tau(F) > T, let E_j (j = 2,4,5,6,7,8) be members avoiding R_j and X = ((E_5 n E_6 n E_7) u (E_2 n E_4 n E_8)) \ (E1 u E2).
Then |X| > T - |R_3| >= 0.21k + C - 8.
**Proof.** If |R_3 u X| <= T, some member E_3 avoids R_3 u X. Take the 9 members E1, E2, E_2, ..., E_8 and M(x) = {members not
containing x}. A point of E1 n E2 with mask S has M(x) containing S; of E1 \ E2: S u {E2}; of E2 \ E1: S u {E1}. These lower
bounds are pairwise intersecting (checked exactly by `chkabs14.py`: any two masks of E1 n E2 meet, every mask of E1 n E2 meets every
other mask, every mask of E1 \ E2 meets every mask of E2 \ E1; a point of E1 \ E2 and one of E2 \ E1 need a common row since {E2}, {E1}
are disjoint). A point x outside E1 u E2 has M(x) containing {E1, E2}, so it meets the patterns of E1 \ E2, E2 \ E1 and of other
outside points; against a point of E1 n E2 with mask S: if x is in X then x is in R_3 u X, so x is not in E_3 and 3 lies in M(x) and
in S (3 is in every mask of E1 n E2); if x is not in X, then x misses one of E_5, E_6, E_7 (which handles S = {3,5,6,7}) and one of
E_2, E_4, E_8 (which handles {2,3,4,8} and {2,3,4,5,8}). So the nine members have no 2-cover, contradicting (9,2). QED
(Row loads, exact: rows 2, 5, 6, 7, 8: 0.6825; rows 3 (without X), 4: 0.48, 0.68. Part sizes rounded as in Theorem B+.)
**Meaning.** For ANY two members meeting in 0.455k (no gap rule, no E3, no extremality), tau > 0.69k forces three replies to known
requests (E_5, E_6, E_7, or E_2, E_4, E_8) to share more than about 0.21k points outside E1 u E2. The unconstrained adversary can do
this, so the lemma alone proves nothing; it reduces the problem to this "shared outside core" configuration (see notes.md, Next).
With absorbed mass 0.25 (two absorbing rows 3 and 5, cores of two replies) a plan with value 0.6875 exists (notes.md, two14.py).

## Conjecture (not proved)
c_r = 1/(nu_r - 1) for every r >= 3. It holds for r <= 6 by the 1992 theorem, and at r = 7 it is Erdős's 3/4.

## What remains
- The upper bound limsup f(k,r)/k <= 1/(nu_r-1) for families on MORE than k*nu_r/(nu_r-1) vertices, for every r >= 7.
  This is the whole difficulty: Theorem B gives nothing useful when n is large.
- So existence of c_r is still open for every r >= 7, and so is c_7 = 3/4.
- Novelty: the r = 7 lower bound is already known (Fon-Der-Flaass, Kostochka, Woodall 1999, slightly stronger), and the
  sqrt(r) order is close to a reported asymptotic result. I could not consult Kostochka (Combinatorica 22, 2002), which
  may contain part of Theorem A. I found no source in prior_art.md stating nu_r, the r = 8 value or Theorem B.
