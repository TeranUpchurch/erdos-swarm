# Long shortest paths through a hypothetical small boundary

Working note for Teran Upchurch with OpenAI Codex. This is a necessary condition for failure of Erdős #1146. The argument uses the record setup of [projection.md](projection.md), [Davis's cyclic reduction](https://itsdavis.com/solved-conjectures/docs/erdos-essential-component-research/), the minimal growth argument of Petridis and finite directed vertex separation.

Let $M=2^k$, $k\ge8$, and write $S$ for zero and the residues of $2^i3^j\le M$. Use a record minimizing pair $X,Z$ with $(X+S)\cap Z=\varnothing$, remainder $E$, respective densities $x,z,\epsilon$ and $\mu=\epsilon/(xz)\le 1/32$. Put $q=2^{\lfloor\log_2 k\rfloor}$.

## Claim

Let $r\ge1$, $b\ge0$ be integers, $r\mu\le1/4$, $2^b q<M$, and set

$$
 T=\{0\}\cup\{s=2^i3^j:q\mid s,\ s\le M/2^b\}.
$$

There are at least
$$
 (1-20\mu r^2-2\mu rb)|E|
$$
pairwise vertex-disjoint paths of length $2r$ using $T$, each running through a different point of $E$ at time $r$. Each path is shortest between its endpoints even using all of $S$. Its first $r$ vertices are in $X$ and its last $r$ vertices are in $Z$.

In particular take $r=\lfloor\mu^{-1/3}\rfloor$ and $b=\lceil\log_2(4r)\rceil$. These parameters fit for all sufficiently small records because $\mu\ge1/k$. Indeed a uniformly random translation moves an expected fraction $x(1-x)\ge xz$ of $X$ out of $X$, while any translation is a sum of at most $k$ powers of two and moves at most $k\epsilon$ out. For this choice all but $O(\mu^{1/3})$ of the boundary as a fraction of $|E|$ has such paths.

## The two interior sets

Write $|A|_0=|A|/M$ and $jS$ for sums of $j$ shifts, with $0S=\{0\}$. A minimizing pair has $X+S=X\cup E$ and $Z-S=Z\cup E$, since otherwise one side could be enlarged. Every $U\subseteq X$ satisfies
$$
 |U+S|_0\ge (1+\mu z)|U|_0,
$$
by pairing $U$ with the complement of $U+S$, which contains $Z$. Equality holds for $U=X$. Put $K=1+\mu z$. It follows that for any finite set $C$,
$$
 |X+C+S|\le K|X+C|.
$$
To see this, add translates $X+c$ one at a time. If the part already covered is $U+c$ with $U\subseteq X$, then $U+c+S$ has already been covered on the sumset side. The newly contributed points there number at most $K(|X|-|U|)$. Summing proves the assertion. Likewise the factor for $Z$ and $-S$ is $1+\mu x$.

Take
$$
 A=G\setminus(Z-rS),\qquad B=G\setminus(X+rS),\qquad G=\mathbb Z/M\mathbb Z .
$$
Then $A\subseteq X$, $B\subseteq Z$ and
$$
 |X\setminus A|_0,\ |Z\setminus B|_0
 \le \epsilon\sum_{j=1}^{r-1}(1+\mu)^j
 \le (r-1)\epsilon+\mu r(r-1)\epsilon .
$$
Here the growth estimate is iterated, and $(1+\mu)^j\le1+2j\mu$ for $j\mu\le1/4$. Thus the fraction outside $A\cup B$ is at most $(2r-1+2\mu r^2)\epsilon$.

Every path from $A$ to $B$ using $S$ has length at least $2r$. Indeed the vertex at step $r$ of a length $2r$ path lies outside $Z$ and outside $X$ by the definitions. On a shorter path some edge would run from $X$ directly to $Z$, since all vertices at distance at most $r$ from the start avoid $Z$ and all those at distance at most $r$ from the end avoid $X$. More precisely, vertices within $r-1$ steps of the start belong to $X$, since every point outside $X$ reaches $Z$ in at most one step. The reversed assertion holds at the end. These facts also give the claimed pattern at equality.

## Lower bound for a separator using only T

Let $D$ be a smallest vertex separator from $A$ to $B$ for increments in $T$, allowing endpoints to be removed. Write $d=|D|_0\le\epsilon$ since $E$ works. Let $U$ consist of all points reachable from $A\setminus D$ without visiting $D$, and $V=G\setminus(U\cup D)$. Then $(U+T)\cap V=\varnothing$, $A\setminus D\subseteq U$ and $B\setminus D\subseteq V$.

In each class $i$ modulo $q$, project onto residues modulo $M/2^b$ within that class. The fibers have size $2^b$ and the projected group in that class, after division by $q$, has order $M/(q2^b)$. For any set $H$, write $H_i(t)$ for the fraction of fibers in class $i$ whose occupancy by $H$ exceeds $t$. At thresholds $t,1-t$ the projected sets for $U,V$ are separated by the entire smaller shift family, because two subsets of a fiber with fractions summing to more than one must intersect after translation. The record inequality in the smaller group also holds if either set is empty. Integrating over $0<t<1$ and averaging over classes yields
$$
 d\ge \mu\,\mathbb E_i\int U_i(t)V_i(1-t)\,dt.
$$
The product integral decreases by at most $|X\setminus U|_0+|Z\setminus V|_0$ when passing from $X,Z$ to $U,V$. This follows by nesting the threshold sets for the intersections. The decrease is at most $4(r-1)\epsilon+2d$ by the interior estimates.

Write $x_i,z_i$ for the fractions in class $i$. For $H=X,Z$ let $p$ be occupancy on a uniformly random fiber. Translating by a uniform multiple of $M/2^b$ gives
$$
 \mathbb E p(1-p)\le b\epsilon/2,
$$
since each of its $b$ binary digits is used with probability $1/2$ and the individual translations move at most $\epsilon$ out of $H$. For $Z$ use that moving out by $s$ or $-s$ costs the same. Consequently
$$
 \mathbb E_i\int |X_i(t)-x_i|^2\,dt\le
 \mathbb E_i\int |X_i(t)-x_i|\,dt\le 2\mathbb E p(1-p)\le b\epsilon
$$
by averaging $|1_{p>t}-p|$ within the class. The same bound holds for $Z$. Cauchy–Schwarz on the centered terms and the variance estimate in (4) of [projection.md](projection.md) give
$$
 \mathbb E_i\int X_i(t) Z_i(1-t)\,dt
 \ge \mathbb E_i x_i z_i-b\epsilon
 \ge xz-25\epsilon^2-b\epsilon.
$$
Together these bounds imply $d\ge (1-\mu(b+5r))\epsilon$.

## From the separator to shortest paths

By directed vertex max-flow/min-cut there are $dM$ vertex-disjoint $T$ paths. Equivalently split each vertex into an input and output linked by a capacity-one edge and use capacity $M+1$ for all other edges including the source and sink links. Integral flow gives the paths. Trim each path to its last visit to $A$ before the first visit to $B$. All internal vertices are now outside $A\cup B$. Each path requires at least $2r-1$ internal vertices, and each path longer than $2r$ requires at least $2r$. Hence the number of paths of length exactly $2r$, divided by $M$, is at least
$$
 2rd-(2r-1+2\mu r^2)\epsilon
 \ge(1-12\mu r^2-2\mu rb)\epsilon .
$$
This implies the stated bound.

## Consequences of the actual generators

When $2^b\ge4r$ the integer sum of all steps is at most $M/2$. Any rearrangement remains a shortest path and has its midpoint in $E$. No subset of the steps can be replaced even modulo $M$ by a shorter sum of shifts. Thus all $2r$ steps are different, and no ratio of a larger to a smaller step is $2,3$ or $8$, since in those cases the pair has a smooth sum. For any step $s$ and any midpoint there is a rearrangement putting $s$ immediately before or after the midpoint, possibly at a different point of $E$. The original midpoint has at least $r$ distinct incoming shifts from $X$ and $r$ distinct outgoing shifts into $Z$ by permuting each half separately.

All subset sums of the $2r$ steps are distinct modulo $M$. Equality with different cardinalities would shorten the path. For equal cardinalities, cancel the common terms and replace one nonempty subcollection by the other. This gives a repeated step, which can be compressed by doubling. In particular there are $\binom{2r}{r}$ distinct midpoints per path. Their average multiplicity over $E$ is at least
$$
 (1-20\mu r^2-2\mu rb)\binom{2r}{r}.
$$
Whenever two reordered paths meet at a midpoint, either first half can be joined to either second half. The resulting path is again shortest since it goes from $A$ to $B$. Thus the same restrictions on sums hold across those halves.

The argument requires many paths with disjoint vertices. Existence of individual arbitrarily long shortest paths is automatic by counting, so that fact alone cannot give a contradiction.

## Simultaneous removal of all three edges of the exponent triangle

The following strengthens the restriction on the steps. For $j\ge1$ let $h_j$ be the minimum boundary divided by density times complementary density in the full problem modulo $2^j$. Choose positive integers $d,b$ with $d+b<k$ and any integer $a\ge0$ with $3^a\le2^b$. In the path statement replace $T$ by

$$
 T' = 2^d3^a\bigl(\{0\}\cup\{2^u3^v\le2^{k-d-b}:u,v\ge0\}\bigr).
$$

Every step is now divisible by both $2^d$ and $3^a$ and is at most $M3^a/2^b$. The number of disjoint shortest paths of length $2r$ through distinct boundary points is at least
$$
 \left(1-12\mu r^2-2\mu r(h_d^{-1}+2h_b^{-1})\right)|E|.
 \tag{5}
$$

To verify this, use classes modulo $2^d$ and fibers of size $2^b$ as before. In the smaller projected group, multiplication by $3^a$ is an automorphism. The same record bound therefore applies to the projected shifts. The only differences are the two estimates for loss when thresholding.

* For $X$, the occupied fractions $x_i$ in the classes modulo $2^d$ have variance at most $\epsilon/h_d$. Indeed, the fraction occupied by $X+S$ in each class is at least the maximum of $x_{i-s}$ over all the smaller shifts $s\in S_d$. Integrating the smaller expansion inequality over thresholds gives $\epsilon\ge h_d\mathbb E_{i,j}|x_i-x_j|/2\ge h_d\operatorname{Var}(x_i)$ for independent uniform classes. For $Z$ use negation to obtain the same estimate. This costs at most $\epsilon/h_d$ in the covariance.
* Within each fiber, shifts divisible by $2^{k-b}$ give the entire problem modulo $2^b$. Hence $\mathbb E p(1-p)\le\epsilon/h_b$ for either $X$ or $Z$. The centered threshold product then costs at most $2\epsilon/h_b$.

The separator density is at least $\epsilon(1-\mu(4r+h_d^{-1}+2h_b^{-1}))$. Inserting it in the internal vertex count proves (5).

In particular, [Davis's bound](https://itsdavis.com/solved-conjectures/results/erdos-1146-expansion/subspace/) or [Lopez's effective version](https://github.com/Javilop/erdos-1146-digit-changes) gives $h_j^{-1}=j^{o(1)}$. If records approach zero then $1/\mu\le 1/h_k=k^{o(1)}$, since the density of $Z$ is at most $1-x$. Thus for **any fixed** $C>0$ we can take
$$
 d=a=\lceil\mu^{-C}\rceil,\qquad b=3d,\qquad r=\lfloor\mu^{-1/3}\rfloor.
$$
The proportion lost in (5) is $O(\mu^{1/3})$. The maximum step is at most $M(3/8)^d$, so all the distinctness and midpoint conclusions apply. This removes strips of arbitrary fixed polynomial width in $1/\mu$ along all three edges at once. It does not remove strips of width proportional to $k$.
