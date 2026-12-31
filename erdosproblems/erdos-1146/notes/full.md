# Full transport with strictly positive restricted shifts

Research draft for Teran Upchurch with OpenAI Codex. This is a necessary condition for a hypothetical counterexample to Erdős #1146. It supersedes the neighborhood comparison at the end of [lift.md](lift.md).

## Result

Use the minimizing record pair of [transport.md](transport.md). Write $N=2^k$, $G=\mathbb Z/N$, $Y=X+S$, $Z=G\setminus Y$, $E=Y\setminus X$, and let $x,z,\epsilon$ be the densities of $X,Z,E$. Use normalized size $|\cdot|_0$. Put $\mu=\epsilon/(xz)$ and $R=1+\mu z$. We consider records tending to zero.

Choose $d,b\ge1$, $d+b<k$, $a\ge0$, $3^a<2^b$. Define
$$
 T^+=\{2^{d+i}3^{a+j}:i,j\ge0,\ 2^i3^j\le2^{k-d-b}\}.
$$
Crucially $0\notin T^+$. Set $K=1+h_d^{-1}+h_b^{-1}$ as in [layers.md](layers.md), and assume $K\sqrt\mu=o(1)$. This covers $a=d=\lceil\mu^{-C}\rceil$, $b=3d$ for **any** fixed $C>0$ by [Davis's estimate](https://itsdavis.com/solved-conjectures/results/erdos-1146-expansion/subspace/). For each fixed $A>0$,
$$
 \sup_{1\le j\le A/\mu}
 |(X+jS)\setminus(X+jT^+)|_0\ll_A K^2\epsilon^2.
 \tag{1}
$$
The sums on the right of the set difference use **exactly** $j$ strictly positive restricted steps. In particular they must realize nearly all of $X$ itself. The error is $o(\epsilon)$ throughout this range. In the polynomial choice above, the integer sums are at most $jN(3/8)^d$ and divisible by $2^d3^a$.

## Profiles and a bound for a deficient set

For $U\subseteq G$ let $B_U(c,t)$ be the fraction of fibers in class $c$ with occupancy by $U$ exceeding $t$, using the classes modulo $2^d$ and fibers modulo $2^{k-b}$ from [layers.md](layers.md). Average uniformly over classes and $0<t<1$. We use $\mathbb E B_U=|U|_0$. By (3) in that note at the first two levels,
$$
 \|B_X-x\|_2+\|B_Y-(1-z)\|_2\ll K\epsilon .
 \tag{2}
$$

If $U+T^+\subseteq W$, then
$$
 |W|_0-|U|_0\ge\mu\,\mathbb E B_U(1-B_W).
 \tag{3}
$$
Indeed within every class the projected family after dividing by $2^d$ consists of the smaller smooth shifts multiplied by the unit $3^a$. The positive step $2^{k-b}3^a$ projects to zero. Thus the entire smaller problem is present at each threshold, including zero. Apply the record property to the projected input and the complement of the projected output at that threshold. Empty sides give the same inequality directly.

For any $B\subseteq Y$, put $V=X\cap(B-T^+)$, $\beta=|B|_0$, $v=|V|_0$. The inclusion $(X\setminus V)+T^+\subseteq Y\setminus B$ holds. With $D=B_X-B_{X\setminus V}$ we have $0\le D\le1$ and $\mathbb E D=v$. By (3),
$$
 \epsilon-\beta+v
 \ge \mu\,\mathbb E (B_X-D)(1-B_Y)
 \ge \mu\left(\mathbb E B_X(1-B_Y)-v\right).
$$
Put $\sigma=\epsilon-\mu\mathbb E B_X(1-B_Y)$. This is nonnegative by (3) and equals $\mu\operatorname{Cov}(B_X,B_Y)$, so (2) gives $\sigma\ll\mu K^2\epsilon^2$. Hence
$$
 \beta\le (1+\mu)v+\sigma .
 \tag{4}
$$
In particular if $\beta\ge (1+2\mu)v$, then $v\le\sigma/\mu$ and $\beta\le (1+2\mu)\sigma/\mu$.

## One exceptional set for whole neighborhoods

Transport one unit from **every point of $Y$** to $X$ with receiving capacity $c=1+2\mu$. Allowed steps are all of $S$. This is feasible by minimality, as in [transport.md](transport.md). Minimize the cost with zero charge for $T^+$ and charge one otherwise, including charge one for staying still. Take dual prices $a_y$ on $Y$ and $b_u\ge0$ on $X$ with $a_y\le b_u+w(y-u)$, where $w$ is the charge. There is equality on used edges, and vertices with $b_u>0$ receive $c$ units. Let $C=\{y:a_y>0\}$. All $a_y$ are nonnegative by saturation of the outgoing demands.

Every $u\in X\cap(C-T^+)$ has positive price. Every vertex of positive receiving price is supplied entirely from $C$. Thus $|C|_0\ge c|X\cap(C-T^+)|_0$, and (4) gives
$$
 |C|_0\ll K^2\epsilon^2.
$$

Write $P_i=X+iS$. For each $v\in P_i$, $i\ge2$, choose $h\in(i-1)S$ with $v-h\in Y$ minimizing $(a_{v-h},h)$ lexicographically, breaking ties by a common order. Route from $v$ to $u+h\in P_{i-1}$ by the assignment of $v-h$ to $u$. For fixed destination $p=u+h$ the chosen $h$ minimizes $(b_{p-h},h)$ over $h$ with $p-h\in X$. Indeed each alternative $h'$ has $v-h'=p-h'+(v-p)\in Y$, and
$$
 b_{p-h}+w(v-p)=a_{v-h}\le a_{v-h'}\le b_{p-h'}+w(v-p).
$$
The tie rule therefore agrees. As in [lift.md](lift.md), this bounds the load by $c$.

If a routed path uses an excluded step at this layer, every representation $v=y+h'$ with $y\in Y$, $h'\in(i-1)S$ has $a_y\ge1$. In particular the point where the path subsequently reaches $P_1=Y$ lies in $C$. An excluded step on the last assignment from $Y$ to $X$ also requires that point to be in $C$. Hence every point of $P_j$ missed by $X+jT^+$ sends its whole unit through $C$ at level one. The load there is at most $c^{j-1}$ per point. Thus
$$
 |P_j\setminus(X+jT^+)|_0\le c^{j-1}|C|_0 .
$$
Since $c\le1+2\mu$, this proves (1). The use of full neighborhoods here avoids summing an error over the separate layers.

## Several different families

More generally let the $j$ steps have prescribed families $T_i^+$ from a finite menu, each satisfying the hypotheses. Use the full assignment corresponding to $T_i^+$ when routing down from $P_i$. If any step fails its restriction, the point at level one must lie in the union of the corresponding exceptional sets. This follows because the remaining route always uses $(i-1)$ members of $S$, regardless of which assignments were chosen. Thus for $j\le A/\mu$,
$$
 |P_j\setminus(X+T_1^++\dots+T_j^+)|_0
 \ll_A\epsilon^2\sum_{\text{distinct families }T^+} K(T^+)^2 .
$$
There is no factor for how often a family is used. For nested choices one may instead use a single smaller family if it meets the hypotheses.

## Remaining gap

A density-$x$ set can admit many nearby predecessors. The estimate alone does not exclude such configurations, and there is no upper bound here on how many distinct restricted representations they can support.
