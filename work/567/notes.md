# Notes on Problem 567

Status: partial result in `partial.md` (H_5 only, H of bounded chromatic number:
R(H_5,H) = O(m^{g_r} log m), g_2=1, g_3=7/6, g_4=11/9, ... -> 5/4). Linear bound still open
for all three graphs. Only the results in partial.md are fully proved; the rest below is
heuristic scaling unless it says "proved".

## Key reformulation (use this)
H_5 = K_{2,3} plus an edge inside the 3-side. So G is H_5-free iff every common neighbourhood
N(x)&N(y) of size >= 3 is independent. If x,y are both adjacent to u,w with uw an edge ("tips"),
their codegree is exactly 2.

Clique case: alpha = n, N = |G|, degree d >= N/n, N(v) has inner degree e >= d/n.
Tips: d e^2 <= N, giving N <= n^{5/2}.

## Attacks
1. Tips + splitting (WORKED, partial). N(v) and T(v) = tips of v have almost no edges between
   them, so one colour class of H goes in N(v), the rest in T(v). Recursion
   3 g_r = 5/2 + g_{r-1}. Fixed point 5/4, so no gain for H = K_n (chi unbounded).
2. Linear for K_{n,n,n}: write d = D N/n, N = Cn^2. Tips route works for D >= n^{1/3}; random
   holes (two inside N(v),N(p), third in T(v)&T(p) etc.) only for D <= log n. Stuck for
   log n << D << n^{1/3}: a quasirandom graph of density D/n has only holes of size about n/D
   from random choice. Next idea: find v,p with atypically few edges N(v)-N(p).
3. Improving 5/2 for K_n by a density/limit argument. At N = n^{5/2} a constant fraction of
   pairs are tips (codegree 2) while mean codegree is n^{1/2}. No contradiction: the tip graph T
   can be quasirandom with each N(u) nearly T-independent, since the error term
   ||T-cJ|| * tr(A^2) is larger than the main term unless ||T-cJ|| < d. If one could show T has
   small spectral norm (< d) the exponent 5/2 would drop.
4. Lower bound by Mattheus-Verstraete (partial linear space, lines -> random bipartite graphs).
   DEAD for H_5: X points, line size k, r lines per point. Beating n^2 needs m = r k^2/X >> 1, so
   each point sees about m points of each line. Then two points p,p' off a line l both see two
   common points 1,4 of l, and p sees a third point 3 of l: this is H_5 with colour classes that
   are bipartite. Avoiding it needs k^2 >= X m^2, impossible as k^2 <~ X in a linear space.
5. Lower bound by any host + eigenvalue/container count. DEAD heuristically. Host X, D, smallest
   eigenvalue -L gives N = X/L against n = X/D, so need D^2 > L X. Trace of A^3 forces triangles
   per edge e >= D/L > X/D. For H_5, D e^2 <= X and L >= D/e give a contradiction. For K_{3,3},
   e <= C sqrt(D), D <= X^{2/3} gives at best n^2, and log factors make it o(n^2). So a
   counterexample needs independence numbers below the Hoffman bound, and hosts such as norm
   graphs cannot do it by the eigenvalue proof. Replacing K_n by random H on n0 vertices of
   degree ~log(N)/density hits the same barrier.
6. Algebraic hosts. Abelian Cayley graphs fail (proved): if S&(S+s) contains x,y then x+y is a
   further common neighbour, so H_5 appears as soon as edges have many triangles. Adjacency
   linear in u for fixed x also fails: common neighbourhoods are affine subspaces, never size 2
   with q large. Possible: sum-type or Hermitian relations in which N(x)&N(y) is a q-point curve
   that splits into conjugate components exactly when it contains an edge (q^5 points, 2
   equations, would match 5/2; q^7 with 3 equations gives 7/3). No example found.
7. K_{3,3}: N(u)&N(v) induces max degree 2 and any other y meets it at most twice, so codegree
   is O(n); gives only n^3 for K_n or K_{n,n}. No tips analogue found. Q_3: not advanced.

## Best next ideas
- Attack 3: bound the spectral norm of the tip graph, or study N(v), T(v), T(T(v)) jointly.
- Attack 6: search for Hermitian/quadratic relations on F_q^5 with the "edge => codegree 2" rule.
- Remove the log in partial.md for r >= 3 (use slack in Delta to choose delta geometrically and
  the Bradac-Gishboliner-Sudakov theorem as base). Minor.
