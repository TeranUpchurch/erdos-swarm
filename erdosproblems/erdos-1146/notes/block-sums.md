# Simultaneous completion of partial sums

Research draft for Teran Upchurch with OpenAI Codex. This extends [a common position](common-position.md) to arbitrary length blocks. It gives a statement about all feasible sums at an endpoint, rather than the distribution of one chosen word.

For $1\le m<j$ and $v\in L_j$ define
$$
 D_m(v)=\{h\in mS:v-h\in L_{j-m}\}.
$$
At depth $m$ use the same definition with $L_0=X$. These are precisely the sums of feasible initial blocks of length $m$. In fact every expression of a given feasible sum by $m$ steps can be used, and no shorter expression exists. Put $W(v)=\sum_{h\in D_m(v)} w_h$ for arbitrary fixed positive weights.

There is a stochastic kernel $P(v,y)$ from $L_j$ to $L_m$, supported on $v-y\in(j-m)S$, satisfying
$$
 \sum_{v\in L_j} P(v,y)\frac{W(v)}{W(y)}\le c^{j-m}.
$$
Indeed, for each $h$ choose one ordered representation, put its successive letters first in the appropriate nodes of the priority tree, and route down to depth $m$ preserving that prefix. The column sums are at most $c^{j-m}$. Average at each source with probabilities $w_h/W(v)$ as in the first-letter proof. Every $D_m(y)$ on a used edge is a subset of $D_m(v)$ by appending the removed steps.

Consequently for $j\mu=o(1)$, outside an $O(j^2\mu\epsilon/\eta)$ fraction of $L_j$, there exists a single $r\in(j-m)S$ such that
$$
 \sum_{\substack{h\in D_m(v)\\v-h-r\in X}}w_h\ge(1-\eta)W(v).
$$
The bound follows by summing the column inequality, subtracting $|L_j|$ and applying [sharp-prefix.md](sharp-prefix.md). This is uniform for each chosen $m$ and weights. The exception and the common completion can depend on these choices. Weighting by the number of ordered representations of $h$ counts words rather than distinct sums.

## All boundary predecessors of a point

For $m=j-1$ and equal weights, the partial sums correspond bijectively to the points
$$
 B_v=E\cap(v-(j-1)S).
$$
For a typical endpoint, a **single** label $r$ works as an incoming label for at least a $1-\eta$ fraction of $B_v$. This says nothing about most choices of $r$.

## Simultaneous tests with one kernel

The weighted kernel has ordinary column sums at most $c^{j-m}$ as well. For any $H\subseteq mS$ call a point a hit when its feasible set meets $H$. Only a hit can send to a hit. Let $u_i$ be the ambient density of hits on layer $i$. The mass in ambient units sent from hits to misses is bounded by
$$
 c^{j-m}(\ell_m-u_m)-(\ell_j-u_j)
 \le c^{j-m}\ell_m-\ell_j,
$$
where the last inequality uses the prefix bound $u_j\le c^{j-m}u_m$. This holds for every test with the same kernel, though losses for different tests can be on different edges. It also holds for any other downward kernel with this support and column bound.

## Two independent blocks

Take $m$ and $j-m$ and apply the result in both directions. The bipartite graph with parts $D_m(v),D_{j-m}(v)$ and edges $h+r\in v-X$ has a vertex on each side adjacent to almost all the opposite weight. For any choice of $h,r$ on those sides with $h+r\in(j-1)S$, there is no edge, since $v$ is at depth $j$. For instance if two chosen expressions share a label whose double is allowed, they cannot be adjacent. The near-universal vertices need not be adjacent to each other. Inferring large edge density from just those two vertices would be invalid.
