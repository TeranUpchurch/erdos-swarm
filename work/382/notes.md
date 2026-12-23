# Notes on Erdős 382 (attempt 1, 2026-12-23)

Claim: bad interval [u,v] = largest prime P of prod_{u<=m<=v} m has exponent >= 2.
For v-u < P this means: some m = P^2 k in the interval, all others P-smooth, P <= sqrt(v).
Q1: v-u = v^{o(1)}?  Q2: v-u unbounded?  Heuristic: an interval of length H near v is all
v^{1/2}-smooth with prob ~ rho(2)^H ~ 0.31^H, so expect H ~ c log v: Q1 yes, Q2 yes. Both look out of reach.

## Attack A (Q2): one-variable polynomial families + Dirichlet  -- DEAD (equivalent to PTE chains)
Reduction (correct, simple): if M(t) in Z[t] and constants c_0..c_H in arithmetic progression
(difference delta) are such that every M(t) - c_i splits into linear factors over Q, and one of them
has a repeated root r, then put t = p + r, p prime. Every factor is (alpha p + beta)/const. Factors with
value > p are forced composite with a fixed prime l > alpha dividing them, via congruences on p
(CRT + Dirichlet), so all their prime factors are < p. This gives infinitely many bad intervals of width H.
Conversely, with p linear in the parameter, any factor of degree >= 2 has size >> p^2 and its smoothness
cannot be forced. So this route needs "ideal Prouhet-Tarry-Escott chains" of length H+1 whose constants
are in AP and one member has a double root. That is at least as hard as PTE chains (ideal PTE is known
only up to size 12). Searches (search.py, cubic.py, cubic2.py):
 - search.py (general degree d): reported no 3-term AP for d=4 (R=50) or d=5 (R=14). Its claim
   "no class with >= 3 constants" conflicts with quart.py (133 such classes at R=60), so search.py may be
   buggy. Trust quart.py.
 - cubic t^3 - t^2 + c (normalised, double-root member c=0 or 4/27), line parameter height <= 150:
   no 3-term AP containing a double-root member. Probably a rank-0 elliptic curve. So even width 2 fails.
 - quart.py: integer-root quartics, roots in [-160,160], grouped by (e1,e2,e3). There are 1342 classes
   with >= 3 constants, and NONE has three constants in arithmetic progression, even with no double-root
   requirement. So width 2 from quartics needs large height or does not exist.
 - sym4.py: even quartics (t^2-a)(t^2-b), double-root member, circle-parameter height 400: no AP.
Degree 2 gives only width 1 (squares in AP containing 0 have length 2).

## Attack B (Q2): p = x^2+y^2 (Hecke primes with congruences) or p = norm form of degree n
Allows factors of degree < n (automatically < p) and degree n factors (made composite by congruences).
 - If the elements are products of norms of K-linear forms, they cannot differ by constants.
   Tensor argument: f_i(z) conj(f_i)(w) - f_0(z) conj(f_0)(w) = c forces f_i = unit * f_0, c = 0.
 - With m = N^2 (K = 1), N^2 + i splitting into two quadratics forces the one-variable case (-i square).
 - General K: this becomes multivariate PTE-type reducibility of F, F+1, ..., F+H. Not pursued further.
   This is the most promising unexplored corner: find F(x,y) = (x^2+y^2)^2 K(x,y) with every F+i a
   product of factors of degree <= 2 whose top forms are <= C(x^2+y^2).

### Dimension counts (why A is "PTE-hard" and B is geometrically overdetermined)
 - One variable: let V_{d,H} be the set of (H+1)-tuples of root multisets of size d with equal
   e_1..e_{d-1}, constants in AP, and one double root, modulo affine maps of t. Its dimension is
   (H+1)d - H(d-1) - (H-1) - 1 - 2 = d - 2, the same for every H. Each new member adds d unknowns
   and d conditions. So for fixed d, V_{d,H+1} -> V_{d,H} is generically finite and the varieties
   presumably become general type: expect finitely many points (Lang). So one needs d -> infinity together
   with H. That means ideal PTE chains of unbounded size, and ideal PTE is open for size >= 13.
 - Two or more variables: reducibility is a geometric condition (positive codimension), unlike splitting
   in one variable. For p = x^2+y^2 and F = N^2 K with deg K = k, products of quadratics have codimension
   about C(k+6,2) - 2.5(k+4) - 1 in degree 4+k (k=0: 4; k=2: 12), while the family has dimension
   C(k+2,2)+1 (k=0: 2; k=2: 7). This is overdetermined even for one i. Norm forms in n variables are
   similar: dimension C(4n,n) vs C(2n,n)-ish. So multivariable routes need special identities, and the
   generic count gives no room.

## Attack C (Q2): Balog-Wooley cyclotomic strings  -- DEAD
N = c z^L with c/j a D_j-th power, N - j = j prod_{e|D_j} Phi_e(y_j). These are N^eps-smooth with
eps ~ max phi(D_j)/D_j. But the only square factor we control is z^L (p | z), so we need smoothness
level p ~ N^{1/L}, and phi(D_j)/D_j >> 1/loglog D_j > 1/L. Forcing p^2 | Phi_e(y) for a new large p
needs a large square divisor of a polynomial value (squarefull problem), which cannot be proved.

## Attack D (Q1): elementary upper bounds  -- weak
The interval contains no multiple of any prime q > P, so [u/k, v/k] has no prime > P for every k.
With prime gaps x^{0.525} this gives only H < v^{0.525}, worse than Ramachandra's v^{1/2-eps}.
Q1 needs: every interval [x, x+x^eps] contains an integer with a prime factor > x^{1/2}, a classic open
problem (beyond the reach of known short-interval results). The extra P^2 | m does not obviously help.

## Attack E (Q1 conditional on abc)  -- useless
abc on n, n+1 both y-smooth only gives y >> log n. It does not bound runs of v^{1/2}-smooth numbers.

## Attack F (Q2, analytic): Matomaki-Radziwill / Hildebrand-type results
Need H consecutive integers near p^2 k all p-smooth: an H-tuple smooth-number problem (Hildebrand's
conjecture for H >= 3). It is open, so no unconditional route here.

## Best next ideas
1. (Q2, small widths) Search known ideal PTE chains of size 4-12 (Gloden, Shuwen, Borwein tables) for
   members whose constant terms form a 3- or 4-term AP and one of which has a double root. Each hit gives,
   by the reduction in A, infinitely many bad intervals of that width. That is a new but modest result;
   first check that Tao's paper does not already contain it.
2. Attack B with a computer only if a special identity (not generic) is suspected. The dimension count
   argues against it.
3. Check whether Tao arXiv 2603.27990 already proves infinitely many bad intervals of each fixed width
   (it would settle Q2 directly). It was not readable here, since there is no network.
