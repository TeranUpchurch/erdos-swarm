# A reduction for optimized Fourier weights

Local research draft for Teran Upchurch with OpenAI Codex. Partial result for Erdős #1146. This concerns the sufficient Fourier criterion. The reverse implication from a failed Fourier criterion to a counterexample to #1146 is not assumed.

The geometry below adapts [Víctor Gómez's three tests for fixed weights](https://github.com/machbel/erdos-1146/blob/main/notes/digit_reduction.md). The averaging trick uses the reverse comparison of [Javi Lopez](https://github.com/Javilop/erdos-1146-digit-changes). Here the proposed criterion uses distributions of frequencies that must escape **every** individual shift in expectation. It allows the weights on shifts to be optimized.

Let $S_k=\{2^i3^j:i,j\ge0,\ 2^i3^j\le 2^k\}$. Write
$$
 \gamma_k=\inf_\nu\max_{s\in S_k}\mathbb E_\nu\|s\alpha\|^2
$$
for probability distributions on nonzero residues $\alpha\in 2^{-k}\mathbb Z/\mathbb Z$. A positive liminf suffices for #1146 by averaging the translation losses against the squared Fourier coefficients of a centered set indicator and using [Davis's cyclic reduction](https://itsdavis.com/solved-conjectures/docs/erdos-essential-component-research/).

**Claim.** $\liminf_k\gamma_k=0$ if and only if at least one of the following three types of sequences exists. In each case $n\to\infty$, $d=o(n)$ is a deterministic positive integer, and all maxima are outside the expectation.

* Type 2 or 3. For $p=2$ or $3$, there are random nonzero residues $Z\in p^{-d}\mathbb Z/\mathbb Z$ with
$$
 \max_{0\le i,j\le n}\mathbb E\|2^i3^j Z\|^2=o(1).
 \tag{A}
$$
* Type infinity. There are random integers $1\le Y\le2^d$ with
$$
 \max_{s\in S_n}\mathbb E\|sY/2^n\|^2=o(1).
 \tag{B}
$$

For type 2 and type infinity the reverse implication is immediate by taking $k=n$. For type 3 round $Z$ to the closest multiple of $2^{-n}$. The result is nonzero modulo one since $3^d<2^n$ eventually and $Z$ is nonzero. For every $s\in S_n$ the change in phase is at most $\|2^n Z\|$, whose second moment tends to zero by (A). The unrounded phase is also tested in (A), so $\gamma_n=o(1)$.

## What the absence of (A) implies

Let $p,q$ be 2 and 3 in either order. For $H\ge1$, $p\nmid a$, count the pairs
$$
 1\le h\le H,\qquad 0\le l< 8H,\qquad
 \|a q^l/p^h\|\ge 1/24 .
$$
If type $p$ is impossible this count is $\gg H^2$ uniformly in $a$. Otherwise take a sequence with count $o(H^2)$. For each $l$ the sum of the squared distances over $h$ is at most a constant times the count in that row. Indeed the first distance is at least $1/3$ and consecutive distances below threshold decrease by the factor $p$, by the identity $\|p x\|=p\|x\|$ for $\|x\|<1/(2p)$. Choose $d=o(H)$ tending to infinity so that the total sum of squares is $o(dH)$. Choose $h$ uniformly from $1,\ldots,d$ and $l$ uniformly from $0,\ldots,H-1$ independently. Put $Z=aq^l/p^h\bmod 1$. After multiplying by $p^i q^j$, the terms with $h\le i$ vanish and the other indices map injectively into the array for every $0\le i,j\le H$. This gives (A) with $n=H$. The bounded $H$ cases have an absolute positive count from $h=1$.

## Concentration near a single rational

Assume both (A) cases impossible. Let $\beta=\log_2 3$. Consider a sequence of deterministic frequencies $\alpha$ for which only $o(k^2)$ shifts in $S_k$ have distance $\|s\alpha\|\ge1/48$. We claim
$$
 \alpha=m/(2^u3^v)+E,\qquad u+\beta v=o(k),\qquad |E|\le 2^{-k+o(k)} .
 \tag{1}
$$

In the triangle $x,y\ge0$, $x+y\le k$, use grid points $(i,j\beta)$. At sites of distance below $1/4$ record the nearest integer divided by the shift, once for each rational. Write that rational in reduced form $m/(2^u3^v)$, with denominator one for zero. Its triangle has $x\ge u$, $y\ge v\beta$,
$$
 x+y\le R=\min(k,-\log_2(4|\alpha-m/(2^u3^v)|)).
$$
Take $R=k$ at an exact match. Ignore zero-area triangles. As in Davis's construction the interiors are disjoint by uniqueness of the nearest integer at the coordinatewise maximum of two lower corners. The uncovered area is $o(k^2)$, since a site of distance below $1/48$ covers its cell clipped to the domain, up to null boundaries. The number of triangles is also $o(k^2)$. At every corner except the origin one may step back by a prime dividing the denominator. The resulting distance is at least $(1-1/4)/3$, and each site is used at most twice.

Write $r=R-u-\beta v$. Fix $0<\tau<1/10$. Triangles of bounded side depending on $\tau$ have total area $o(k^2)$. For each remaining triangle with $u\ge\tau r$ use $p=2,q=3$, and for one with $\beta v\ge\tau r$ use $p=3,q=2$, choosing just one in case of overlap. Replace the shift at the corner by
$$
 s=2^u3^v q^l/p^h,\qquad 1\le h\le H=\lfloor\tau r/64\rfloor,\quad 0\le l<8H.
$$
These are allowed shifts by the margins and $8H\log_2 q\le r/4$. The phase differs from $mq^l/p^h$ by at most $2^{-3r/4}/4$. Since $p\nmid m$, the previous count gives $\gg_\tau r^2$ detected sites within distance $r$ of the corner.

Select these collections of sites greedily in decreasing order of $r$, skipping a collection whenever it intersects a previously selected one. The sum of the selected $r^2$ is $o(k^2)$. All triangles assigned to a selected one by intersection have side at most its side, and lie inside a disk of radius three times that side about its corner. By disjoint interiors their total area is therefore $o(k^2)$ after summing over all selected triangles.

The remaining triangles have both corner coordinates below $\tau r$. For two of these with $r\le r'$, the common coordinatewise maximum has coordinate sum less than $2\tau r'$. Thus $r\le2\tau r'$ by disjointness. Their squared sides sum to at most $r_{\max}^2/(1-4\tau^2)$. Since their area is $k^2/2-o(k^2)$, the largest triangle among all triangles has side at least $(\sqrt{1-4\tau^2}-o(1))k$. Letting $\tau$ tend to zero gives (1).

## Splitting the rational

If $\gamma_k\to0$ along a subsequence, take minimizing distributions. By the expectation bound and Markov, with probability $1-o(1)$ the count of detected sites is $o(k^2)$, with a deterministic cutoff. Condition on that event. The maximum expected squared distance remains $o(1)$. The preceding proof is uniform on this event by applying it to any sequence of its members. Hence we may take a deterministic $d=o(k)$ bounding $u,v$ and $\log_2(1+2^k|E|)$ in (1).

Split the reduced fraction modulo one as $Z_2+Z_3$ with denominators dividing $2^d,3^d$ respectively by coprimality. If $Z_2$ is nonzero with probability bounded below on a subsequence, condition on that occurrence and take $Z=3^d Z_2$. Test the original distribution with $3^d2^i3^j$ for $0\le i,j\le\lfloor k/8\rfloor$. These shifts kill $Z_3$ and the real error is uniformly negligible. This gives (A) for $p=2$. The same reasoning with $2^d$ gives type 3 if $Z_3$ is nonzero with positive limiting probability. Consequently both vanish simultaneously with probability tending to one. Condition on this event. The original frequency is dyadic, so $Y=2^k|E|$ is a positive integer at most $2^d$, giving (B). This completes the reduction.

The unresolved step is to rule out all three types, or to handle vertex expansion directly if the spectral test fails. The reduction alone does neither.
