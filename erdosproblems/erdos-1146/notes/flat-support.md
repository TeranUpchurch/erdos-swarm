# A connected lift of the transport into integer coordinates

Research draft for Teran Upchurch with OpenAI Codex. This combines the strict cut bound of [tight flow](tight-flow.md) with linear optimization. The original height function is unchanged. Only the demand is perturbed to ensure connectivity.

Let $G$ have $N\ge2$ points and $f$ maximize integer variance with all forward increments at most one. Use the tight edges $x\to x+s$ with increment exactly one. Choose any ordering of the nonzero labels, a root $o$, and $0<\epsilon<1/N$. There exists a nonnegative flow with incoming minus outgoing demand
$$
 h_\epsilon(x)=f(x)-\overline f+\epsilon(1_{x=o}-1/N)
$$
and the following properties.

* Its positive edges form a connected undirected graph. All permutations of each positive directed path are positive and have the same product of weights.
* There is an injective map $P:G\to\mathbb Z^S$, $P(o)=0$, such that on every positive edge of label $s$ the increment is the coordinate vector $e_s$. In particular all undirected walks between the same endpoints have identical signed counts for every label. The identities $\sum_s P_s(x)=f(x)-f(o)$ and $\sum_s sP_s(x)=x-o$ in the appropriate groups hold.
* On **every tight edge** the vector increment is at least $e_s$ in lexicographic order, including the unused edges. This assertion does not apply to nontight edges.
* On the positive graph the coordinate functions are mutually orthogonal in the weighted edge inner product. In fact
$$
 \sum_{x,t} w_t(x)\Delta_t P_i(x)\Delta_t P_j(x)
 =1_{i=j}\sum_x w_i(x)
 =1_{i=j}\sum_x h_\epsilon(x)P_i(x).
$$

## Construction

Every nonempty proper subset has nonzero total demand. The unperturbed sum is a multiple of $1/N$ and the perturbation on a proper nonempty subset has nonzero magnitude below $1/N$. Each nontrivial successor-closed set retains positive demand by the strict cut bound, since its original demand is at least $(N-1)/(2N)$ and the change is at most $\epsilon(N-1)/N$. The convex argument in tight flow gives a positive feasible flow. Every feasible support is connected, because an isolated component would have zero total demand.

Maximize the vector of total label weights lexicographically on the compact feasible polytope, in the prescribed priority order. The total flow is fixed by pairing the demand with $f$. Among maximizers minimize the strictly convex entropy objective of [prescribed flow totals](flow-marginals.md). This minimizer is positive on every edge used by any maximizer by taking a small mixture with a witness. On a positive two-step path with distinct labels, commuting the labels gives a tight alternative path. Reroute a small amount onto it. This preserves both demand and label totals, so both alternatives are positive. Entropy stationarity along the rerouting gives equality of the two weight products. Repeated labels cause no issue. Adjacent switches suffice for every permutation.

On a closed walk of positive edges traversed in either direction, a sufficiently small signed circulation can be added **or** subtracted. Any nonzero vector of signed counts would therefore improve the objective in one direction. This proves path independence and defines $P$ by summing signed counts along a walk from $o$. The reconstruction formulas follow by summing along that walk and give injectivity. For an unused tight edge $x\to y$, add flow there and subtract the signed flow along any positive-support walk from $x$ to $y$. This one-sided adjustment is feasible at small magnitude, so $e_s-(P(y)-P(x))$ cannot be lexicographically positive. The edge inner product formula follows by substitution and summation by parts.

## Every initial group of labels gives an exact quotient

Delete the edges of the first $j$ labels from the positive graph. The first $j$ coordinates of $P$ are constant on each remaining component. A tight edge of one of the deleted labels cannot have both ends in the same component by the lexicographic bound. Nor can any directed tight path containing such a label, by summing the inequalities. Thus all such paths strictly increase the lexicographic vector on components. At the first label alone the potential rises by exactly one on its positive edges and is constant on all other positive edges.

The construction does not assert that all tight edges are positive. A missing tight edge may jump forward in an earlier coordinate while decreasing later ones. Also, connectivity need not survive the limit $\epsilon\to0$. The original commutator calculation uses the perturbed height difference $j+\epsilon(1_{y=o}-1_{x=o})$ on paths of length $j$, so the corresponding squared-norm estimate has upper bound $(j+\epsilon)\|T\|^2$.

A full proof still needs to exclude connected lifts of this kind with large variance. A spanning tree alone would admit such coordinates. The extra conditions are closure of the directed paths under permutations, the lexicographic constraints on omitted tight edges, and the fact that one can choose the priorities in advance.
