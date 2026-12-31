# Matchings forced by global maximality

Working draft for Teran Upchurch with OpenAI Codex on Erdős #1146. This adds a necessary condition to [quarter-turn rounding](quarter-fold.md). Use a maximum independent set $A$ in the [reflected graph](half-graph.md) of order $N=2D$, with edges $x+y+1\in S(N)$ and loops included.

Write $F$ for full classes modulo $D$, $U$ for singleton classes and $a_i$ for the unique lift in $A$ of $i\in U$. Put $H$ on $U$ with an edge for
$$
 i+j+1\in S(N)\bmod D .
$$
Use **all projected labels**, including the large steps above $D$. An edge means precisely that $a_i+D$ conflicts with $a_j$. No two original lifts conflict, and adding $D$ to both preserves this. No lift of a full class conflicts with a lift of a singleton. Even a loop in $H$ just gives an edge between two distinct lifts.

## Exact matching and a weighted obstruction

There is a permutation $\pi$ of $U$ with $i\sim\pi(i)$ in $H$ for every $i$. Indeed for any $T\subseteq U$ add $a_i+D$ for $i\in T$ and delete $a_j$ for $j\in N_H(T)$. The additions are mutually compatible and avoid all remaining originals. Thus $|N_H(T)|\ge |T|$ by maximal cardinality. Apply Hall's theorem to the two copies of $U$. This argument would fail for a merely inclusion-maximal set.

For any real weights $w_i$ with $w_i+w_j\le1$ on the edges we therefore have $\sum_U w_i\le |U|/2$. The value $1/2$ everywhere is optimal for the fractional independent set problem. Let $\tau(H)$ be the fewest vertices whose removal makes $H$ bipartite, removing loops as well. Rounding an independent side in each remaining component gives
$$
 \alpha(N)-\alpha(D)\le
 \frac{|U|-2\operatorname{ind}(H)}{N}\le\frac{\tau(H)}{N},
$$
where $\alpha$ is a density and $\operatorname{ind}$ is a count. Indeed take all full classes and any independent subset of the singletons. This works for every projected step, hence for the smaller family. Bipartite components cost nothing, since the matching also implies their sides are balanced.

## What the quarter turns add

For $N$ divisible by four, use $n_j$ from the quarter-turn note. Among the singleton classes exactly $n_3$ have both quarter-turn partners and exactly $n_1$ have neither. The others come in forward and backward pairs. Every neighbor of a vertex with both partners has neither, because sharing a direction would give an edge between actual members of $A$. Thus the permutation injects the $n_3$ vertices into the $n_1$ vertices. In particular $n_1\ge n_3$ for every maximum set, a conclusion that need not hold for a general independent set.

More precisely choose an injection from the two-partner vertices to their neighbors. If $n_1=n_3$, the remaining singletons after removing both groups are bipartite and one can keep all two-partner vertices and one direction from every adjacent pair. This achieves density at least $\alpha(N)$ on the quotient. If $n_1>n_3$, it suffices to recover half of the unmatched zero-partner vertices without paying for their neighbors. The matching itself does not give this.

## Separation of the odd labels

Since $D$ is even, deleting all vertices incident to a same-parity edge leaves a bipartite graph. Such edges must come from powers of three. For $0\le j\le\lfloor\log_3 N\rfloor$, write $C_j$ for the set of lifts $a_i$ with $a_i+D$ conflicting via $3^j$ with an original singleton. Then
$$
 \alpha(N)-\alpha(D)\le \frac{|\bigcup_j C_j|}{N}.
$$
For each $j$, this is a reflection test on the same set of singleton lifts, namely $C_j=B\cap(3^j-1-D-B)$ for $B=\{a_i:i\in U\}$. It would suffice to prove a summable bound on the cost of deleting just enough same-parity conflicts along the dyadic sequence. Counting all their endpoints may overestimate that cost.

## Strict Hall after a second optimization

Among all maximum sets choose one minimizing $|U|$. If $|N_H(T)|=|T|$, the exchange above preserves cardinality. It doubles the vertices in $T\setminus N_H(T)$ and empties those in $N_H(T)\setminus T$. All other classes retain their occupancy. Thus $T=N_H(T)$, a union of whole connected components. In particular every nonempty proper subset of a connected component has strictly more neighbors than its size within that component.

This implies that every component contains an odd cycle, counting loops, and **each edge is available in a matching**. To prescribe the image of a source along that edge, remove the source and its chosen target from the two copies. All nonempty source subsets in the remaining component had at least one spare neighbor by the strict inequality. Hall still applies. Averaging such permutations and their inverses yields a symmetric stochastic matrix positive on every edge and zero elsewhere. The signless quadratic form $\sum_{i,j}P_{ij}(v_i+v_j)^2$ is positive definite, since a null vector would have to alternate on a component containing an odd cycle. There is no uniform eigenvalue estimate from that fact alone.

For the finite verification, fix a matching with inverse $m$. From each $x$ close the singleton $\{x\}$ under the transitions $i\mapsto m(j)$ for all $j\in N_H(i)$. A closed set $T$ has $m(N_H(T))\subseteq T$ and therefore equality in Hall. The test verifies that each resulting closure contains every neighbor of its members. Conversely this checks all tight sets because any such set is closed and contains the closure of each of its points.

| Order | Maximum size | Number of maxima | Fewest singletons | Maxima attaining that minimum |
|---:|---:|---:|---:|---:|
| 8 | 1 | 4 | 1 | 4 |
| 16 | 3 | 4 | 1 | 2 |
| 32 | 5 | 38 | 1 | 8 |
| 64 | 11 | 80 | 1 | 12 |
| 128 | 24 | 20 | 16 | 4 |

The jump at 128 rules out a rule that every maximum size can be achieved using at most one singleton. The test in [check_deck.py](check_deck.py) first finds the optimum, then collects all optima, then checks the minimum-singleton property.
