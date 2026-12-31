# Notes on Erdős #600 (attempt 1, 2026-12-23)

Notation: F_s(n) = max edges on n vertices with every edge in between 1 and s triangles.
e(n,r) = F_{r-1}(n)+1. The question asks whether F_r(n) - F_{r-1}(n) -> infinity, and whether F_r/F_{r-1} -> 1.

## Computation (search.py, CP-SAT, vertex 0 has max degree)
Exact values (OPT) for n = 3..8, and n = 9 for s = 1, 3:
- s=1: 3,3,6,6,9,12,18 | n=9:18, n=10:18, n=11:21
- s=2: 3,6,8,12,15,18 (n = 3..8); n>=9 only a lower bound at 25s
- s=3: 3,6,10,12,16,21,27 (n = 3..9)
The gap F_3 - F_2 is 0 at n=3, 4 (K4) and n=6 (the octahedron, where every codegree is 2). So small n tells us
nothing about the asymptotics. Even strict inequality F_r(n) > F_{r-1}(n) fails for small n.

## Proved local facts (elementary, checked by hand)
Let H be F_{r-1}-extremal on n vertices with m edges.
1. **Deleting v without a cascade.** Delete v together with the link edges of v whose codegree is 1. Those edges lay
   only in the triangle with v, so no other edge loses a triangle. The loss is
   L(v) = deg v + e1(v) <= (r+1)deg(v)/2, and sum_v e1(v) = #(codegree-1 edges) <= m.
2. **Attaching a vertex to S.** Add a vertex adjacent to S, where H[S] has all induced degrees in [1,r]. This gives
   an F_r graph with |S| more edges. Cloning u, i.e. S = N(u), is the special case.
3. **Swap.** Combining 1 and 2: F_r(n) - F_{r-1}(n) >= max|S| - min_v L(v) - O(r). This is the known condition
   Delta - (r+1)delta/2 -> infinity (math0).
4. **Single-edge additions.** A non-edge xy with codegree in [1,r] can be added. A family of such non-edges can be added
   together if every H-edge gains at most one triangle (for example a vertex-disjoint matching whose endpoints form an
   independent set).
5. **Gadgets on far-apart sets.** Let B be an independent set of H whose pairs have codegree 0. Any [1,r]-graph placed
   on B can be added, because no mixed triangles appear. For example, three vertices at pairwise distance >= 3 give
   +3. An edge ab and a vertex c at distance >= 3 from both a and b give +2.

## Attacks and where they die
A. **Vertex swap (delete v, attach a new vertex to S).** Needs |S| > (3m/n)(1+eps) in the worst case
   (r=2, all codegrees 1). One neighbourhood gives only about 2m/n. If H is pseudorandom with density p = d/n and
   d = n^{1-o(1)}, then any [1,r]-induced set outside one neighbourhood has size <= O(1/p) = n^{o(1)} << d. Also
   two neighbourhoods have about d^3/n >> d edges between them. **Dead for pseudorandom extremisers.** A gain must come
   from global changes, not from swapping O(1) vertices.
B. **Adding non-edges with codegree in [1,r], or gadgets on distance-3 sets (facts 4 and 5).** This works unless every
   non-edge has codegree 0 or >= r+1 and the distance->=3 graph is triangle-free, among other conditions. Nothing
   excludes extremisers in which every pair at distance 2 has >= r+1 common neighbours. Behrend-type graphs do have
   codegree-1 pairs (for example the extreme difference of B), but extremisers are unknown.
   **Even F_r(n) > F_{r-1}(n) for all large n is not proved here.** Proving it would be a modest partial result.
   The step to get past: show an extremiser cannot have "all distance-2 codegrees >= r+1" together with the swap
   inequalities deg u <= deg v + e1(v) for all non-adjacent u, v (this inequality holds whenever the gap is 0).
C. **Disjoint gadget plus increments, F_r(n) >= F_{r-1}(n-k) + F_r(k).** Needs F(n) - F(n-k) << k^{2-o(1)}. Deletion
   only bounds this by about k(r+1)F/n, so the method is circular. It works only where F is irregular, which is
   juanfran's interval result. Dead for all n.
D. **Union with a random permuted copy, H ∪ sigma(H).** Mixed triangles number about d^3 >> nd. Dead.
E. **Ratio question.** Both directions need comparisons up to a factor 1+o(1), or a constant factor, between
   (6,3)-scale quantities known only up to n^{o(1)}. Disproof would need, from every F_{r-1} graph on n vertices,
   an F_r graph with (1+c) times as many edges on the same n vertices. Random unions fail (D). No idea found.

## A candidate family of rigid graphs, a warning for attack B
Start from a linear triangle graph H, in which every edge lies in exactly one triangle. Blow each vertex up into 2
non-adjacent twins. Every edge then has codegree exactly 2, so the blow-up is an F_2 graph on 2n vertices with 4m edges.
Non-edges in the blow-up have codegree 2*cod_H, and twin pairs have codegree 2*deg. If every distance-2 pair of H has
codegree >= 2, then every non-edge of the blow-up has codegree 0 or >= 4. In that case no single edge can be added in
the F_3 world. The smallest example is the octahedron = K_{2,2,2}, where F_3(6) = F_2(6) = 12.
In general, F_{2s}(2n) >= 4 F_s(n) by the same blow-up. This is not useful for consecutive thresholds.
The point: arguments that only add edges to an F_{r-1} graph must also deal with graphs of this kind.

## Best next ideas
- Strictness (gap >= 1, then gap >= C for all large n) via fact 5 plus fact 4. The aim is to prove that an extremiser
  in which every distance-2 pair has codegree >= r+1 is impossible, perhaps by counting paths of length 2 against the
  swap inequality from attack B.
- A global operation for r=2: replace a structured family of triangles by K4s or octahedra, using F_1 extremality.
