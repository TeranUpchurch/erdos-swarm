# Mandatory shifts at arbitrary endpoints

Draft for Teran Upchurch with OpenAI Codex. A consequence of [sharp-prefix.md](sharp-prefix.md) and the degree estimate (7) of [transport.md](transport.md). This is a statement about all representations of a point by shortest words starting somewhere in $X$. Their initial points need not agree.

Let $T=\{s\in S:2s\bmod M\in S\}$. For $v\in L_j$ let $F(v)$ be the set of labels in $T$ occurring in **every** length-$j$ representation of $v$ from $X$. Then for any record pair with $\mu\le1/32$,
$$
 M^{-1}\sum_{v\in L_j}|F(v)|\le c^{j-1} M^{-1}\#\{e\in E:|I(e)|=1\}
 \ll c^{j-1}\mu\epsilon^2 ,
$$
where $c=(R+\mu\epsilon)/R'$ and $I(e)=\{s\in S:e-s\in X\}$. In particular for $j\mu=o(1)$ all but $O(\mu\epsilon)$ of the layer as a fraction of its size have no mandatory label in $T$. The bound is uniform in depth in this range and pays no factor for the number of smooth shifts. A label one wants to avoid may depend on the endpoint.

## Proof and a stronger weighted inequality

For fixed $s\in T$ let $b_j(s)$ be the ambient density of endpoints in $L_j$ requiring $s$. Order shortest words with $s$ first in the first position, using common priorities thereafter. At any such endpoint on $L_{j+1}$, $j\ge1$, the chosen prefix of length $j$ begins with $s$. In the routing of the prefix proof, every possible image $y\in L_j$ has that prefix as its chosen word. The removed step $t$ cannot equal $s$, since two copies would compress to one allowed step. If $y$ had a representation avoiding $s$, appending $t$ would contradict necessity at the original endpoint. So every image still requires $s$.

Group sources by their chosen prefix $w$ of length $j$. The translated source subset of $E$ of density $t_w$ has all reverse neighbors, after translating back, among the targets still requiring $s$ with chosen word $w$. If those targets have ambient density $b_w$, then $R't_w\le R b_w+\mu t_w b_w$ by reverse supply. The targets for different words are disjoint. Thus
$$
 b_{j+1}(s)\le c\,b_j(s),\qquad
 R'b_{j+1}(s)\le R b_j(s)+\mu b_{j+1}(s)b_j(s).
$$
For the first inequality use $t_w\le\epsilon$ before summing. Both bounds can be summed against any nonnegative weights on $s$. The routing can differ for each $s$ because the inequalities are on deterministic counts. At depth one the events are disjoint and require a singleton incoming set. Apply (7) with $D=1$ and use the layer comparison to conclude.

## Scope

The proof works unchanged for a fixed group of labels $H$ with $H+H\subseteq S$, requiring at least one member in every word. Give that group first priority. No two members can occur together, so the removed step lies outside $H$. For disjoint groups the depth-one events are again disjoint, and for uniformly bounded group size the same degree bound applies. The argument does not show that all labels in a long list can be avoided simultaneously. A family of words can have empty common intersection and still be hit by two labels.
