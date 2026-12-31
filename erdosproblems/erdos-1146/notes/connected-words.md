# Connectivity by changing one letter at a time

Working draft for Teran Upchurch with OpenAI Codex. This strengthens [the full lattice conclusion](all-labels.md) and uses [reverse supply](sharp-prefix.md). It controls actual paths in a graph of representations.

For $v\in L_j$ make a graph $\mathcal W(v)$ with one vertex per **ordered** length-$j$ word $w$ over $S$ satisfying $v-\sum w\in X$. Join words differing in just one position. The starting point in $X$ may change. There are no free permutation moves. Write $K(v)$ for the number of connected components. Then
$$
 \frac1M\sum_{v\in L_j}(K(v)-1)\le c^{j-1}\epsilon-\ell_j.
$$
Thus for $j\mu=o(1)$ the fraction of endpoints with a disconnected graph is $O(j^2\mu\epsilon)$. This requires only minimality on the current group.

## Transport components instead of endpoints

Order words lexicographically with a fixed alphabet order. For each component at $v\in L_{i+1}$ choose its first word, written $p a$ where $p$ has length $i$. Let $h=\sum p$, $e=v-h\in E$. Route one unit by the reverse assignment from $e$ to its predecessors $u\in X$ of capacity $c$. For each positive entry put $s=e-u\in S$ and $y=u+h=v-s$. The point $y$ lies on $L_i$ because a shorter word would shorten the distance to $v$. Send this mass to the component of $p$ at $y$.

The word $p s$ is in the original component at $v$ since only the final letter changed. Every path in the image component at $y$ can be extended throughout by appending $s$, giving a path at $v$ starting from $p s$. If the image component had a word before $p$, appending $s$ would contradict the original choice. Thus $p$ is determined by the image component.

For a fixed receiving component at $y$, all contributing flows therefore have the same $h$ and $u$. A given $e$ determines $v=e+h$, and only one component there can contribute through that $e$, since all words with prefix $p$ at $v$ are mutually adjacent or identical. The load is at most $c$ by the base assignment. The component count grows by at most this factor. At depth one all words for a point form a clique. Iteration and subtraction of the endpoint count prove the claim.

## Consequences

For a connected graph, every label can occur in the first position by commutativity. Project paths onto this position. Whenever it changes from $s$ to $t$, the two words have the same suffix, so their count vectors differ by a single coordinate exchange. The resulting exchanges connect the labels and generate the full zero-sum lattice. This proves the conclusion of the earlier note constructively along paths.

The proof also works when only words whose **first** letter belongs to a prescribed set $H$ are retained, with zero components for empty graphs. At depth one the count is then $|E\cap(X+H)|$. Subtracting the number of endpoints with at least one such word gives the same upper bound on excess components by applying the prefix bound to the complementary event (no representation hitting $H$). The exception may depend on $H$.

These replacements need not preserve the starting point. Many starting points can lie in $X$, and the proof gives no diameter bound independent of the group. A contradiction specific to the smooth shifts is still needed.
