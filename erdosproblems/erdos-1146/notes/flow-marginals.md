# Prescribing how much flow each label carries

Research draft for Teran Upchurch with OpenAI Codex. The [pointwise argument](local-flow.md) applies after prescribing the total weight of each label and even the weight in each connected piece of its support. The input flow may have been chosen by linear programming, without any product rule.

Use [the variance maximizer](tight-flow.md) and its tight graph. A feasible flow is nonnegative on tight edges and has incoming minus outgoing weight equal to the centered height $h$. For label $s$ put $B_s=\{x:f(x+s)=f(x)+1\}$. Partition $B_s$ into connected components in the undirected graph of tight edges with both ends in $B_s$. Use the pair consisting of the label and component of the tail as the class of an edge.

**Claim.** Given any feasible flow, there is another with identical totals in every class, satisfying the weight product rule on every tight square, the commutator identities and the pointwise bounds for individual labels and incompatible families. In particular if $2s\in S$, **every** feasible flow carries at most $|C|/2$ weight on the $s$-edges out of each component $C$ of $B_s$.

## Reweighting

First suppose the prescribed totals admit a strictly positive feasible flow. On the polytope with these totals minimize $\sum_e w_e(\log w_e-1)$, with zero contribution at zero. Compactness follows from the fixed total weight. A minimizer is positive, since moving from a point with zero entries toward the positive witness has derivative tending to negative infinity. Its gradient is orthogonal to the kernel of the equality constraints, so it lies in the span of their rows. Thus on tight edges
$$
 w_s(x)=c_{s,C}\exp(v_{x+s}-v_x),\quad x\in C
$$
with positive constants $c_{s,C}$. Around any tight square with steps $s,t$, the two tails of the $s$-edges are joined within $B_s$ by a $t$-edge. The same holds with the roles exchanged. Consequently the products agree. This suffices for all commutation calculations, including the displacement estimate for a fixed **word** with weight given by its actual product. Distinct multisets of letters giving the same displacement need not have equal products.

In the general case mix the input with a fraction tending to zero of the positive flow from tight flow. Take a convergent subsequence of the reweighted flows. The product equalities, divergence, class totals in the limit, and all upper bounds on individual labels and incompatible families pass by continuity. No division by a limiting zero weight is needed.

## Further cut restrictions

Each $C$ is closed under tight predecessors. Following any incoming edge by the $s$-edge and commuting shows the predecessor also belongs to $B_s$, in the same component. Dually $C+s$ is closed under tight successors by the same argument. Writing $p=|C|/N$, optimality under raising $C$ or lowering $C+s$ by one gives
$$
 -\tfrac12(1+p)\le |C|^{-1}\sum_C h\le-\tfrac12(1-p).
$$
Here the average height is exactly one greater on the translated set. In particular when $2s\in S$ the two sets are disjoint, and the total flow out of $C$ across its cut is between $(1-p)|C|/2$ and $(1+p)|C|/2$. In fact one can obtain the component cap directly. The requested edges are bounded by both the flow out of $C$ and that into $C+s$. These two cut capacities sum to $|C|$, so the smaller is at most $|C|/2$. The reweighting argument is useful for retaining every component total while also obtaining the pointwise inequalities on a single representative.

An isolated vertex in $B_s$ has no tight predecessor, its translate has no tight successor, and its centered height is within $1/(2N)$ of $-1/2$. Thus if no vertex has such a height, every active label belongs to at least one complete tight square at each active tail. These constraints do not yet force an order-independent bound on total weight.
