# Restricting a long path by paying for exceptional points once

Working proof for Teran Upchurch with OpenAI Codex. This improves the necessary path condition for Erdős #1146. There is no contradiction yet.

Use [the layer notation](layers.md) and [the transport setup](transport.md). Sizes in intermediate inequalities are normalized by $|G|$. Let $S$ contain zero in a finite abelian group $G$. The pair $X,Z$ minimizes $\mu=\epsilon/(xz)$ for $S$ with positive densities on both sides and $E=G\setminus(X\cup Z)$ of density $\epsilon$. Write $Y=X\cup E=X+S$, $R=1+\mu z$. Let $T\subseteq S$ contain zero.

## A transport lemma

Suppose for every $B\subseteq E$,
$$
 |(B-T)\cap X|_0\ge \lambda |B|_0-\delta .
 \tag{1}
$$
Let $c>R$ with $c\lambda>1$. There is an exceptional set $C\subseteq E$ of density at most $c\delta/(c\lambda-1)$ with the following property. For every $r\ge1$ one can transport one unit from each point of $D_r$ backwards through the layers
$$
 D_i=(X+(i+1)S)\setminus (X+iS),\quad 0\le i\le r,
$$
down to $D_0=E$. A point of $D_i$ receives at most $c^{r-i}$ units. **Every transported path ending outside $C$ uses only steps of $T$**, although shortestness is computed using all of $S$.

### Base assignment

Send a unit from each $e\in E$ to vertices $u\in X$ with $e-u\in S$, with receiving capacity $c$ per vertex. Feasibility even with capacity $R$ follows by restricting the full transport in [transport.md](transport.md) to $E$. Charge cost $w(s)=0$ on $T$ and $1$ on $S\setminus T$. Choose a flow $\pi$ of minimum total cost. By finite linear programming duality there are prices $b_u\ge0$ on $X$ and $a_e$ on $E$, with
$$
 a_e\le b_u+w(e-u)
$$
on allowed pairs. Equality holds on each used pair and each $u$ with $b_u>0$ receives exactly $c$. Indeed the dual objective is $\sum_e a_e-c\sum_u b_u$, and the assertions are complementary slackness. Each $a_e\ge0$ because some pair is used at $e$.

Take $C=\{e:a_e>0\}$, $V=\{u:b_u>0\}$. Then $(C-T)\cap X\subseteq V$. Every unit arriving in $V$ comes from $C$. Consequently
$$
 c(\lambda |C|_0-\delta)\le c|V|_0\le |C|_0.
$$
This proves the claimed exceptional set bound. Any $e$ paying positive cost on any used edge belongs to $C$.

### Lifting one layer

For each $i\ge1$ fix a total order on the elements of $iS$. For $v\in D_i$ choose the $h\in iS$ minimizing
$$
 (a_{v-h},h)\quad\text{lexicographically over all } h \text{ with } v-h\in E .
$$
There is at least one choice. Express $v$ as a point of $X$ plus $i+1$ steps, retaining the first step at the point of $X$. The result after that step cannot be in $X$ by $v\notin X+iS$.

Write $e=v-h$. Send the unit at $v$ according to $\pi(e,u)$ to $y=u+h$. This gives $y\in D_{i-1}$ since $y\in X+iS$ and $v=y+(e-u)$ is outside $X+iS$. Crucially, **all positive contributions into a fixed $y$ use the same $h$**. To see this, set $s=e-u$. For every $h'\in iS$ with $y-h'\in X$, we have $v-h'=y-h'+s\in Y$. Also $v-h'\notin X$, hence $v-h'\in E$. Thus
$$
 b_{y-h}+w(s)=a_{v-h}\le a_{v-h'}\le b_{y-h'}+w(s).
$$
Equality of the two $b$ values forces equality throughout, so the same tie rule applies. Consequently $h$ is the lexicographic minimizer of $(b_{y-h'},h')$ over that list, which depends on $y$ alone. The total mass at $y$ is therefore bounded by the receiving capacity $c$ at $y-h$ of the base assignment.

### Why the exception is charged only once

Iterate these kernels, obtaining the stated capacity by induction. If a path uses $s\notin T$ on its step down from $v\in D_i$, the selected $a_{v-h}$ is at least one. By minimality **every** $e'\in E$ with $v-e'\in iS$ has positive price. In particular the endpoint of that path in $E$ belongs to $C$. This proves the lemma. There is no union bound over the layers.

## Consequence for the actual shifts

Use $d,b,a,K,T$ of [layers.md](layers.md) at a record tending to zero, so $T$ avoids growing strips along all three edges of the exponent triangle. In (1) take $\lambda=\rho^{-1}$, $\delta=O(\mu K^2\epsilon^2)$. Indeed (5) of that note applied to the reflected pair at layer zero gives the lower bound even when arrivals are restricted to $D_{-1}\subseteq X$. Take $c=1+3\mu$. Then $c>R$ and $c\lambda-1\gg\mu$. It follows that $|C|_0=O(K^2\epsilon^2)$. The reflected construction gives the analogous statement on the other side.

Suppose $r\mu\to0$. By (2) in the layer note, $|D_r|_0=\epsilon(1+O(r\mu))$, and likewise for $D_{-r}$. Retain only the lifted paths ending outside the exceptional sets and scale by $c^{-r}$. Each vertex has capacity one and on each side we now have mass at least
$$
 \epsilon(1-O(r\mu+K^2\epsilon)).
$$
The two resulting distributions on $E$ have common mass at least the same bound after adjustment of the absolute constant, because both are bounded by one per vertex. Join subflows realizing their common mass. Integral vertex flow yields at least
$$
 \big(1-O(r\mu+K^2\epsilon)\big)|E|
$$
vertex-disjoint paths of length $2r$ through distinct midpoints in $E$ using $T$, where $|E|$ here is cardinality. They are shortest for $S$ by the layer inclusion. Thus the improved range $r=o(1/\mu)$ holds even with all three restrictions. The conditions on $T$ ensure the subset sum and permutation conclusions of [paths.md](paths.md).

## Comparing entire neighborhoods

There is also a conclusion for every integer $j\ge1$, without the condition $j\mu\to0$. Write $jT$ for sums of $j$ permitted steps, allowing zero. Then
$$
 |(X+jS)\setminus(X+jT)|_0
 \le |C|_0\sum_{i=0}^{j-1}c^i .
$$
Indeed a point in $D_i$ with a lifted path to an endpoint $e\notin C$ can be reached from $X$ by $i+1$ steps in $T$. For the first step use the base assignment at $e$, which also uses only $T$. Therefore every point of $D_i$ missed by $X+jT$, $i<j$, sends its full unit into $C$, whose total receiving capacity at that depth is $c^i|C|_0$ in normalized units. At depth zero use the base assignment alone. Sum over the disjoint layers.

For each fixed $A>0$ and all $1\le j\le A/\mu$, the bound is $O_A(K^2\epsilon^2/\mu)=o(1)$ with the parameters above. The estimate concerns the original set $X$ and is uniform in the indicated range of depths.

This is a constraint on what a failure would have to produce. The number of available smooth shifts can still greatly exceed the forced path length.
