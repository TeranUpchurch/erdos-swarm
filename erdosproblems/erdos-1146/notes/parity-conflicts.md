# Parity reduction and odd cycles in the forbidden-sum problem

Research draft for Teran Upchurch with OpenAI Codex. Let $M=2^k$ and use $W_M,\Gamma_M$ from [forbidden-sums.md](forbidden-sums.md). This is a necessary obstruction at any scale where $W_{2M}>2W_M$.

Write a maximizing set at order $2M$ as $2U\cup(2V+1)$. For $\delta_j=(3^j+1)/2$ and every $j\ge0$,
$$
 (U+V+1)\cap\Gamma_M=\varnothing,\qquad
 (U+U+1)\cap(M+\delta_j+\Gamma_M)=\varnothing,\qquad
 (V+V+1)\cap(M+\delta_j-1+\Gamma_M)=\varnothing .
$$
Indeed $2\Gamma_M\subseteq\Gamma_{2M}$ and $2M+3^j$ is an additional generator. Doubling the displayed possible forbidden equations gives exactly the forbidden sums at the larger order, using the appropriate parity of the two elements.

Make a graph in each of $U,V$ by joining $x,y$ if $x+y+1\in\Gamma_M$, allowing loops. Include no edges between the two copies. Every member of $U\cap V$ is isolated in both graphs by the first identity. The common elements can be counted twice by taking them in two separate smaller-order sets.

## A bound on the increase

Delete $\tau$ vertices in total from the graphs to make them bipartite, including removal of loops. Restore any deleted isolated copies from the overlap. Assign those copies to opposite colors. The two color classes are now sets admissible at order $M$ with combined size at least $W_{2M}-\tau$. Hence
$$
 W_{2M}-2W_M\le\tau.
$$
A summable upper bound for $\tau/M$ along dyadic levels would suffice for uniform expansion.

## Only top elements can participate

For any $s\in\Gamma_M$ the set of elements of $\Gamma_M$ that cease to belong after subtracting $s$ is its Apéry set with respect to $s$. Thus every edge sum in $U$ lies in the intersection of the Apéry sets for $M+1$ and $M+2$ (use $j=0,1$). In $V$ the corresponding three moduli are $M,M+1,M+4$ (use $j=0,1,2$). If $x$ is incident to an edge and $x+s$ belongs to the same side, the sum with the other endpoint violates the relevant identity. The same holds for $x+as$ with any positive integer $a$ since $(a-1)s\in\Gamma_M$. Thus nonisolated vertices must be top representatives simultaneously for the indicated moduli. In particular there are at most $M+1$ on the first side and $M$ on the second.

## Removing short odd cycles at summable cost

In these graphs all vertices are at most $(k+1)M$ by the diagonal test at order $2M$. An edge sum is thus at most $(2k+3)M$ and uses at most $2k+3$ generators, from a pool of $O(k^2)$ integers. For the following argument restrict first to vertices at most $rM$ for some $1\le r\le k$. A cycle of odd length $l$ with consecutive edge sums $s_1,\ldots,s_l$ gives
$$
 2x+1=s_1-s_2+s_3-\cdots+s_l
$$
at its initial vertex. Each $s_i$ is a sum of at most $2r+1$ generators from the pool. Thus all vertices of all odd cycles of length at most $g$ in the restricted graphs number at most $(C k^2)^{(2r+1)g+1}$ for an absolute $C$, by counting signed lists. This includes loops. In particular for $g=\lfloor c k/(r\log k)\rfloor$ with sufficiently small absolute $c$, deleting at most $O(\sqrt M)$ vertices suffices to exclude such short odd cycles for large $k$. The normalized cost is summable.

This last statement only handles the restricted height range and only short odd cycles. It does not bound the cost of making the graph bipartite. The two limitations matter because neither high odd girth nor the bound on the number of top representatives yields a summable estimate on its own.

## A genuine obstruction for arbitrary admissible inputs

There are admissible inputs at every large dyadic order for which even the bounded-height graph requires $\gg M/k$ deletions to become bipartite. Hence the desired summable estimate cannot hold for arbitrary inputs. These examples are not claimed to maximize size.

Take $R=\lfloor M/16\rfloor$ and
$$
 U=\{M/2+1+3z: -R\le z\le R\},\quad V=\varnothing,\quad A=2U.
$$
The pair sums plus one are $2M+5+6(z+w)$, positive and below $4M$. A member of $\Gamma_{2M}$ in that range and above or equal to $2M$ would have to be a single generator. The offset $5+6(z+w)$, if positive, is odd and congruent to two modulo three. It cannot be a power of three. Thus the set is admissible, even downward closed since every point is below $2M$.

In the smaller conflict graph an edge is present whenever $z+w+1$ is positive smooth, because the sum at that order is $M+3(z+w+1)$. In particular $z\mapsto-z$ is an edge and so is $z\mapsto 2^i-1-z$ for each $i\ge0$ when the endpoints lie in the interval. Composing the latter reflections for $i$ and $i+1$ gives translation by $2^i$ in two steps.

Suppose $b$ vertices have been deleted and the rest properly two-colored. Extend the signs arbitrarily to the deleted vertices. On $I=[-m,m]$ with $m=\lfloor R/8\rfloor$, the sign sum has absolute value at most $2b$, by reflection about zero. For every integer offset $|u|\le 2m$, use binary expansion to walk from $z$ to $z+u$ in at most $2(k+1)$ steps of paired reflections, reversing each pair for subtraction. For $z,z+u\in I$ the intermediate paired endpoints stay between them and the intermediate reflection points have magnitude at most $m+4m+1\le R$. At each time the position is an injective affine function of $z$ for fixed $u$. At most $(2k+3)b$ starting points for this offset can therefore have opposite signs at the two ends.

Summing over offsets bounds the number of ordered opposite-sign pairs in $I$ by $(4m+1)(2k+3)b$. If $b<|I|/4$ the sign sum gives at least $3|I|^2/8$ such pairs. In either case $b\gg M/k$. Moreover, after deleting the $O(\sqrt M)$ vertices in short odd cycles from the preceding argument, the remaining graph still needs $\gg M/k$ further deletions. Thus long odd cycles really can matter.

## A stronger lower bound by a common path

In fact $b\gg M h_{k-6}$ for all sufficiently large $k$. Take $P=M/64$ and consider $P$ consecutive integers $I=[-P/2,P/2)$ as representatives modulo $P$. For every $z\in I$ and every positive smooth $s\le P$ the path
$$
 z,\quad -z,\quad z+1,\quad -z-1,\quad z+s
$$
has successive edge labels (sum plus one in the $z$ coordinates) $1,2,1,s$. For a wrapped endpoint $y=z+s-P\in I$, append the reverse of the same path from $y$ to $y+P$ with label $P$ in the last step. All intermediate points lie within $[-R,R]$.

Remove from $I$ all $z$ for which any of $z,-z,z+1,-z-1,z+P$ was deleted. At most $5b$ representatives are removed. For **every** smooth shift through $P$ between two surviving representatives, the entire even path survives, since the intermediate points depend only on its endpoints modulo $P$. Hence both ends have the same sign. The two sign classes among the survivors are balanced up to $O(b+1)$ by reflection, allowing the one unpaired endpoint of $I$. If $b$ is a sufficiently small fraction of $P$, both have density at least $1/4$ in the original interval. Either sign class then has cyclic gain at most $5b/P$ under all shifts through $P$. This proves the claim, with the other case following from $h_{k-6}\le2$.
