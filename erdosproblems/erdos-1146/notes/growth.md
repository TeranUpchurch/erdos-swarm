# Many distinct predecessors at every depth

Working research note for Teran Upchurch with OpenAI Codex. This gives a necessary condition for failure of Erdős #1146. It does not resolve the question.

Take a sequence of record pairs with $\mu\to0$, writing $G=\mathbb Z/2^k$, $N=2^k$, $S,X,Y,E,\rho,\epsilon$ as in [transport.md](transport.md). Use $L_j=(X+jS)\setminus (X+(j-1)S)$ for $j\ge1$. Thus $L_1=E$. Write $|V|_0=|V|/N$. Fix a restricted shift family $T$ as in [layers.md](layers.md), and use its parameter $K$. In particular every $t\in T$ satisfies $2t\in S$ and $K=\mu^{-o(1)}$. The same argument works for $T=S\cap[0,N/2]$ with $K=O(1)$ by taking just the deck projection, or by using a smaller fixed family in the transport.

For $v\in L_j$ define
$$
 A_j(v)=\#\{h\in jT:v-h\in X\},\qquad
 B_j(v)=\#\{g\in (j-1)T:v-g\in E\}.
$$
Each sum residue is counted once regardless of its number of representations. Suppose $r\mu=o(1)$, $q\ge1$ and
$$
 q\mu\epsilon\,r(K+r)^2=o(1).
 \tag{1}
$$
Then uniformly for $1\le j\le r$ all but a vanishing fraction of the vertices of $L_j$ have $A_j(v)>q^j$. In particular, for each fixed $j$ and $\eta\in(0,2)$ the number of distinct predecessors exceeds $\mu^{-(2-\eta)j}$ almost everywhere. One can also take $r=\lfloor\mu^{-1/2}\rfloor$, $q=\mu^{-1/3}$. Reflection gives the corresponding assertion from the other side.

## New sums on a forward step

Let $v\in L_j$, $w=v+t\in L_{j+1}$ where $t\in T$. Consider
$$
 C_j(w)=\{h\in jT:w-h\in Y\}.
$$
This contains the $A_j(v)$ sums, because $X+t\subseteq Y$. It also contains $g+t$ for all $g$ counted by $B_j(v)$. These additional sums are distinct and disjoint from the first collection. If $v-g-t\in X$ then $w=(v-g-t)+2t+g\in X+jS$, which contradicts $w\in L_{j+1}$. Finally $B_{j+1}(w)\ge A_j(v)$, since $w-h\in Y$ cannot lie in $X$ when $h\in jT$.

## Cost of detecting new sums

For a test set $H\subseteq jT$ let $U=L_j\cap(X+H)$ and $V=L_{j+1}\cap(Y+H)$, with densities $u,v'$. Write $P=X+(j-1)S$ and $Q=P+S$. Enlarge $(P,Q)$ by adjoining $(X+h,Y+h)$ for each $h\in H$. The added sets are exactly $U,V$. By the marginal bound used in (6) of [transport.md](transport.md),
$$
 v'\le\rho u+\mu uv'/R'\le\rho u+O(\mu\epsilon^2),
$$
since the layer densities are $O(\epsilon)$ by (2) of [layers.md](layers.md).

By (5) of [layers.md](layers.md) and the bipartite flow theorem, there is a transport $\pi_j$ from $L_j$ to $L_{j+1}$ with steps in $T$, starting capacity $\rho$ per vertex and ending capacity one per vertex. Its total unused starting mass in normalized units is at most $\delta_j=O(\mu\epsilon^2(K+j)^2)$. Every edge from $U$ goes into $V$, so the mass from $L_j\setminus U$ into $V$ is $O(\delta_j)$, enlarging the implied constant if necessary.

Independently include each member of $jT$ in $H$ with probability $1-e^{-p}$ for any $p>0$. The disjoint collections above imply that the probability an edge contributes to this last mass is at least $e^{-p A_j(v)}(1-e^{-p B_j(v)})$. Adding the unused starting capacity proves
$$
 \frac1N\sum_{v\in L_j}e^{-p A_j(v)}(1-e^{-p B_j(v)})\ll\mu\epsilon^2(K+j)^2 .
 \tag{2}
$$

## Iteration

Write $F_j(p)=N^{-1}\sum_{v\in L_j}e^{-p A_j(v)}$, and define $G_j$ with $B_j$ instead. For $q\ge1$,
$$
 e^{-p A}\le e^{-qp B}+q e^{-p A}(1-e^{-p B}).
$$
Indeed $1-u^q\le q(1-u)$ for $0\le u\le1$. Thus $F_j(p)\le G_j(qp)+O(q\mu\epsilon^2(K+j)^2)$.

For $j>1$ the unused **ending** capacity of $\pi_{j-1}$ is also $O(\mu\epsilon^2(K+j)^2)$. To see this, subtract the two relations (2) of [layers.md](layers.md) at consecutive indices to obtain $||L_j|_0-\rho |L_{j-1}|_0|\ll\mu j^2\epsilon^2$. Now $B_j(w)\ge A_{j-1}(v)$ on each transported edge implies $G_j(p)\le\rho F_{j-1}(p)+O(\mu\epsilon^2(K+j)^2)$. Since $B_1=1$, $G_1(p)=\epsilon e^{-p}$. As $\rho=1+O(\mu)$, iteration yields
$$
 F_j(p)\ll\epsilon e^{-q^j p}+q\mu\epsilon^2 j(K+j)^2.
$$

To pass the threshold in the statement, apply the last inequality with $q$ replaced by $Dq$ for some $D\to\infty$ so slowly that (1) still holds, and take $p=q^{-j}$. Every vertex with $A_j\le q^j$ contributes at least $e^{-1}/N$. As $|L_j|_0\sim\epsilon$, the assertion follows.

## Why this leaves a gap

The size of $jT$ can still accommodate this count. In fact $jT$ contains all sums of $j$ distinct members of $2^d3^a\{1,2,\ldots,2^{k-d-b}\}$ where the members selected inside braces are powers of two. Their sums are distinct modulo $2^k$ by binary uniqueness and invertibility of $3^a$ after dividing out $2^d$. There are $\binom{k-d-b+1}{j}$ of them. Since $1/\mu=k^{o(1)}$ by the Davis estimate, this supply exceeds the displayed fixed-power targets even at $j=\lfloor\mu^{-1/2}\rfloor$. To get a contradiction one needs to use where those sums land relative to $X$, or an independent argument.
