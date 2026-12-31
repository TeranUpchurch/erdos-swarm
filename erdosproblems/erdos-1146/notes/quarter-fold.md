# A quarter-turn rounding rule for the reflected graph

Research draft for Teran Upchurch with OpenAI Codex. Use [the half-density graph](half-graph.md) with one step and write $\alpha(N)$ for its largest independent density at order $N$. Let $N=4Q=2D$. Take an independent set $A$ on $\mathbb Z/N$ and let $n_i$ count the classes modulo $Q$ with exactly $i$ elements in $A$.

There is a set independent at order $D$ of cardinality at least
$$
 \tfrac12 |A|+(n_3-n_1)/2 .
 \tag{1}
$$
Thus a strict increase in the independence ratio requires more one-point than three-point classes in every maximizer. The difference in densities is bounded by $(n_1-n_3)/N$.

## Proof

Call a class modulo $D$ full when both lifts belong to $A$. Take every full class. From a singleton class with lift $x\in A$ also take the class if $x+Q\in A$. These selections are compatible. Indeed if two selected classes have sum plus one equal to some $s\in S(D)$ modulo $D$, the actual sum plus one modulo $N$ must equal $s$ or $s+D$, using representatives $0\le s<D$. The first is impossible. With a full class one can change the lift to obtain the first case. With two singletons one can instead add $Q$ to both lifts, again obtaining the first case. This includes the diagonal.

Within a four-point class the counts retained for occupancies $0,1,2,3,4$ are respectively $0,0,1,2,2$. For two opposite points one has a full class, and for adjacent points one has exactly one forward pair. With three points the singleton has both quarter-turn partners. This proves (1).

Furthermore a class modulo $Q$ and its reflection $-1-x$ cannot both be occupied. The four shifts $0,Q,2Q,3Q$ are all available. For $Q$ even, if $e$ is the number of pairs of reflected classes both empty, this gives
$$
 N/2-|A|=4e+3n_1+2n_2+n_3.
$$
In particular the cost of the possible loss in (1) is at most one third of the original density deficit. This alone gives a factor of $4/3$ on the deficit when passing to the smaller order. Iterating a fixed factor does not prove the desired uniform bound.

## The remaining conflict graph

Keep the singleton lifts as vertices and join $x,y$ if $x+y+1\equiv D+s\bmod N$ for $0\le s<D$ smooth or zero. Any independent subset may be retained together with every full class. There are no labels $0,D/2,D/8$ for $D\ge8$, by the duplicate lifts in [mixed pairs](mixed-pairs.md). Vertices in three-point classes have no neighbors except in one-point classes. In fact they have both quarter-turn partners, and any vertex with at least one partner would give a forbidden pair by shifting both lifts the same way. After removing the vertices in one-point classes the remainder is bipartite, with the two types of adjacent pairs distinguished by the available direction of the quarter turn. The unresolved issue is controlling those removed vertices in a maximizing set.
