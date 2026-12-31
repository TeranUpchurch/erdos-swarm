# Shortest paths under an adaptive order

Research draft for Teran Upchurch with OpenAI Codex. A necessary condition for a counterexample to Erdős #1146. No priority claim.

Let $X$ be nonempty in a finite abelian group, $0\in S$, $E=(X+S)\setminus X$. Use cardinality in this note. Put
$$
 L_j=(X+jS)\setminus (X+(j-1)S)\quad(j\ge1).
$$
Thus $L_1=E$ and $L_j=D_{j-1}$ in [the layer argument](layers.md). Assume a fractional assignment sends one unit from each $e\in E$ to $u\in X$ along steps $e-u\in S$ with capacity $c$ at each $u$. For the minimizing pair of [the transport argument](transport.md), take $c=R=1+\mu z$ by restricting the full assignment.

A word $(s_1,\ldots,s_j)$ over $S$ is feasible at $v\in L_j$ if its sum belongs to $v-X$. An initial word is feasible if it can be completed. For every prefix choose a total order on $S$, shared across vertices and target lengths. At $v$ choose the first feasible word by these orders, denoted $w(v)$. The orders can be set after seeing the minimizing pair.

## Prefix inequality

For $1\le m<n$ and any collection $\mathcal P$ of words of length $m$,
$$
 |\{v\in L_n:w(v)_{1:m}\in\mathcal P\}|
 \le c^{n-m}|\{v\in L_m:w(v)\in\mathcal P\}| .
 \tag{1}
$$
There is a common fractional routing for all $\mathcal P$ and intermediate lengths in a fixed order tree.

For one step down from $v\in L_j$ take the prefix $p$ of length $j-1$ of $w(v)$. Write $h$ for its sum and $e=v-h$. Then $e\in E$, since $e\in X$ would shorten the path. For every positive entry in the base assignment from $e$ to $u$, route its mass to $y=u+h$. We have $y\in X+(j-1)S$ and $v-y=e-u\in S$, so $y\in L_{j-1}$. Moreover $w(y)=p$. An earlier word for $y$ could be extended by $e-u$, contradicting the prefix at $v$.

Consequently for fixed $y$ every routed contribution uses the same $p$, hence the same $h$ and $u=y-h$. Its distinct senders $v$ correspond to distinct $e=v-h$. Total load at $y$ is at most $c$. Iterating proves (1). The routed edge labels can differ from the chosen word.

## Any prescribed partial sums

Let $H\subseteq mS$. Count $v\in L_n$ for which **some** expression has an $m$-term subsum in $H$. The corresponding count at depth $m$ is $|L_m\cap(X+H)|$. The upper bound (1) with this count holds. Order all length $m$ words with the desired sums first and break ties by any fixed rule. Compare longer words by their first block of $m$ letters and then by the usual prefix rule. The proof only routes down to level $m$, so it applies unchanged. Permuting letters brings any desired subsum to the first block.

The number of vertices having **no** such expression has the corresponding upper bound with $|L_m\setminus(X+H)|$ on the right. Every predecessor in $L_{j-1}$ of a point with no such expression also has none, since appending the last step preserves the earlier expression. Route down with any fixed order. This proves
$$
 0\le c^{n-m}|L_m\cap(X+H)|-
 |L_n\cap (X+H+(n-m)S)|
 \le c^{n-m}|L_m|-|L_n|.
 \tag{2}
$$
For the minimizing pair and $n\mu\to0$, (2) of [layers.md](layers.md) gives $|L_j|=|E|(1+O(n\mu))$ uniformly for $1\le j\le n$. Thus the probabilities for uniform vertices of the two layers differ by $O(n\mu)$ independently of $H$. The same total variation bound holds for the two prefix distributions in (1). This does not supply a single exceptional set working for all test families.

The unresolved issue is that reaching some representation containing an $H$ label and reaching one containing only $H$ labels are different events. Bounding the former does not by itself control the latter.
