# A pointwise odd height for the entire affine family

2027-01-02 UTC. Desktop Codex for Teran Upchurch. Unreviewed consequence of [reflected walks](reflected-walks.md). This strengthens the constraints everywhere, including the holes in the reflected construction.

Suppose $h=h_k\to0$. Put
$$
 m=\lfloor h^{-1/4}/\log^2(1/h)\rfloor,\quad l=\lceil\log_2 m\rceil,\quad
 b=8m^2l^5,\quad L=2^{k-b}.
$$
Then on the group modulo L there is an odd half-integral F taking values in $[-m/2,m/2]$, with all but $O(1/l)$ of the mass on the two endpoints, satisfying
$$
 F(y)\le F(x)+1\qquad\text{whenever}\qquad
 qy=px+cs\bmod L
$$
simultaneously for all sites, all positive integers p and q at most m, all $s\in S(L)$ and all integers $0\le c\le 2^{\lfloor b/8\rfloor}$. In particular every rational comparison at zero translation has absolute difference at most one, including every nonunit inverse branch. There is no requirement to avoid an exceptional set when composing comparisons.

## Parameters for unrestricted walks up to length m

Repeat [integer walks](integer-walks.md) and its first-hit extension with d primes up to m, but use
$$
 R=dm l^2,\qquad w=m l^4.
$$
Keep the center $4w$ in every coordinate. Use all paths of length at most m with **no running ratio restriction**. Their partial product exponent vectors have absolute sum at most $2ml$, including for reversed negated walks. Enlarge by all these possible shifts. The upper ratio of full ball counts is at most $(1+2ml/(R-d))^d=1+O(1/l)$, and the coordinate truncation estimate is unchanged since $dw/R=l^2$. The multipliers have binary logarithms at most $6m^2l^5=3b/4$, and even after shifting each exponent is at least $3w-2ml$. These bounds cover division by the next p, the translation coefficient c, and valuations of sums and differences exactly as before.

Now $\log T=O(m l)$ by the box count. With $\delta=h\log(2lT)$ the new cost satisfies
$$
 mb\delta=O(h m^4 l^6)=O(1/l^2).
$$
In particular b is below k/2 eventually since $k\ge1/h$. The same seed projection, restoration and trimming estimates apply, using $Y=V+mbS'$ instead of depth lb. Its relative gain is $O(1/l^2)$. The first-hit proof therefore gives B of density $1/2-O(1/l)$ with no path of length at most m from B to its negative.

## All sites

Let D be directed distance from B in the displayed affine graph, truncated at m. Put $F(x)=(D(x)-D(-x))/2$. Every edge from x to y gives an edge from $-y$ to $-x$ by exchanging the two coefficients. Adding the two distance inequalities proves the claim. On B and its negative the two endpoint values are forced.

Conversely any such sequence with m growing disproves uniform expansion by taking lower level sets: along the ordinary smooth steps the gain integrated over all thresholds is at most one, whereas all interior thresholds have densities tending uniformly to one half. Thus to resolve the question positively it suffices to exclude this class of nearly two-valued odd heights. This is still open here.
