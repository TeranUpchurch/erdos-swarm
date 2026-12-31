# A relative bound on the labels used by a boundary flow

Working draft for Teran Upchurch with OpenAI Codex. Necessary condition only. This argument uses a global minimizing pair, a hypothesis absent from [the local obstruction](cross-classes.md). It strengthens the first-to-second layer estimates of [transport.md](transport.md) for rare labels and groups of labels.

Use the notation there. All masses are normalized by the group order. Suppose $\mu\le1/32$ is a record. Put $L=(Y+S)\setminus Y$, $T=S\cap[0,M/2]$ in standard representatives, $\rho=R/R'$, and choose $C\ge4$ with $C\mu\epsilon\le1/4$. Let $\lambda=\rho-C\mu\epsilon$.

There is a flow from $E$ to $L$ by steps in $S$ sending **exactly** $\lambda$ per source with capacity one per destination. Outside a single subset of $E$ of relative size at most $20/C$, all its edges use $T$. Let $p_s$ be the fraction of the total mass using label $s$. For the very same flow,
$$
 p_s\le \frac{C+2}{\lambda}\mu\,m_X(s) \qquad (s\in T).
 \tag{1}
$$
Thus, for example, $C=80$ works and $\sum_{s\in T}m_X(s)\ge 3\lambda/(328\mu)$. The bound depends on the actual translation loss, which can be much smaller than $\epsilon$. The estimate on each $p_s$ does not require a record once exact supply is ensured.

## Supply and the doubling cutoff

Write $N_F(U)=(U+F)\cap L$, and use lower case for normalized sizes. Applying (5) in the transport note to $X\cup U,Y\cup N_S(U)$ gives
$$
 n_S(U)\ge Ru/(R'+\mu u)\ge(\rho-2\mu\epsilon)u\ge\lambda u.
$$
Hall's flow theorem therefore gives exact supply. Among such flows minimize the mass using $S\setminus T$. Start with every source using a positive amount of such mass. From reached sources follow all $T$ edges forward, and from reached destinations follow every positive flow edge backwards. Call the resulting source set $A$.

Every reached destination must be full. Otherwise take a simple alternating path from a starting source to a spare destination, cancel some expensive flow at that source, and reroute it along the path by increasing forward edges and decreasing backward edges. Supply is unchanged and the cost strictly decreases. Every unit supplying a reached destination comes from $A$. Consequently $n_T(A)\le\lambda |A|_0$. The deck projection estimate in the transport note gives $n_T(A)\ge\rho |A|_0-20\mu\epsilon^2$. Together these give $|A|_0\le20\epsilon/C$. The same proof works with any restricted family for which a uniform additive Hall deficit is known, changing the constant accordingly.

## One estimate for all tests

For any $H\subseteq S$ write $A_H=(X+H)\cap E$, $B_H=(Y+H)\cap L$, of sizes $a,b$. The union estimate (6) of the transport note with $H\cup\{0\}$ yields
$$
 b\le \rho a+\mu ab/R'\le(\rho+2\mu\epsilon)a,
$$
since $b\le|L|_0\le2\epsilon$. Every edge leaving $A_H$ enters $B_H$ by commutativity. Thus for the flow measure $\pi$,
$$
 \pi\{e\notin A_H,\ l\in B_H\}\le b-\lambda a\le(C+2)\mu\epsilon a.
 \tag{2}
$$
This is where exact supply is essential. A missing mass bound alone would contribute an additive error. For $s\in T$, an edge $e\to e+s$ forces $e-s\notin X$ since $2s\in S$, and its destination lies in $B_{\{s\}}$. Now (1) follows from (2) by division by $\lambda\epsilon$.

There is also a test on a collection $H\subseteq T$ such that $H+H\subseteq S$. Every edge with label in $H$ starts outside $A_H$ and ends in $B_H$. Hence
$$
 \sum_{s\in H}p_s\le ((C+2)/\lambda)\mu |(X+H)\setminus X|_0 .
$$
Overlapping incoming sets are counted just once. More generally if $I(e)=\{s\in S:e-s\in X\}$ and $s$ is the label sampled along a flow edge, (2) bounds the probability of $s\in H,\ I(e)\cap H=\varnothing$ by $((C+2)/\lambda)\mu a$ for **any** $H\subseteq S$.

## Remaining issue

The inequality controls the distribution of edges chosen by the flow. It gives no lower bound on usage of a particular available edge. The number of smooth shifts grows with $k$, and the sum of the translation losses has no known upper bound here that contradicts (1). The clique test also cannot group arbitrary exponent pairs, since most sums of two smooth numbers need not be smooth.
