# Exact reflected exclusions for all small integer coefficients

2027-01-02 UTC. Desktop Codex for Teran Upchurch. Unreviewed argument combining [integer walks](integer-walks.md) and the [reflected graph](half-graph.md). No contradiction is known.

Use h, m, l, b, L from integer walks. If $h_k\to0$, there are sets B modulo L of density $1/2-O(1/l)$ with **no** solution, even on the diagonal, of
$$
 p x+q y+\sum_{i=1}^l c_i s_i=0\bmod L,\qquad x,y\in B,
$$
for any $1\le p,q\le m$, any $0\le c_i\le 2^{\lfloor b/8\rfloor}$ and any $s_i\in S(L)$. In fact no permitted affine walk from B ends in $-B$, allowing these coefficients on its at most l nonzero translations. As in integer walks the running ratios have numerator and denominator at most m. Conversely the exclusions with p and q equal to one already give vanishing expansion, since $B+S(L)$ misses $-B$. Thus the enlarged reflected test is equivalent to failure along a sequence. The sign convention here uses reflection in zero and forward addition.

## The seed and its two tests

Write M for the multiplier family and T for its cardinality. Use the enlarged family M' of all products with positive ratios of numerator and denominator at most $m^2$. The same ball proof gives $|M'|/T=1+O(1/l)$ by using radius increment $4l$. The discarded fraction there is $O(1/l)$: the consecutive term comparison gives a geometric tail at least a factor of order $l^2$ per step below half the dimension, and the other error is $m\exp(-l^2/2)$. Actual exponents lie between $3w-4l$ and $5w+4l$, hence multipliers are below $2^{6ml^5}=2^{3b/4}$ for large l. This also bounds valuations of nonzero differences and sums by b.

Repeat the seed and projection construction with T replaced by lT only in the size request and thinning parameter. Write $\delta=h\log(2lT)$, so $lb\delta=O(\log l/l^2)$. This gives V of density u between $1/(8lT)$ and $3/(16lT)$ with $Y=V+lbS'$ of density $(1+O(lb\delta))u$. Trim V to W by keeping conditional densities modulo $2^b$ at most $2u$. The conditional deviation bound in integer walks shows the loss is $O(b\delta u)$. For uniform z let
$$
 C_z=\{x:\exists M_0\in M,\ z+M_0x\in W\},\qquad
 D_z=\{x:\exists M_1\in M',\ z+M_1 x\in Y\}.
$$
Then $C_z\subset D_z$. Every permitted walk from $C_z$ ends in $D_z$, even with running ratios up to $m^2$. Indeed the multiplier before division is divisible by the current p and, after division and multiplication by any allowed c, remains below $2^b$. Binary expansion uses at most b projected shifts per translation. If a walk goes from x to $-y$, reversing the order and negating all sites gives a walk from y to $-x$ with the same positive translations and swapped coefficients. Its running ratios are quotients of two original running ratios, hence allowed by the enlargement.

## First-hit rounding

Order all offsets z by a uniformly random permutation. At site x use the first test for which x or $-x$ lies in $D_z$. There is always such a test by nonemptiness. Keep x precisely if $x\in C_z$ and $-x\notin D_z$ at that first test.

If x and y are kept and x can reach $-y$, compare their first tests. When x is first or tied, its test puts $-y$ in D, contradicting the rule at y. If y is first, use the reversed negated walk. This proves exact exclusion, without multiplying a probability of error by the number of inverse branches.

For fixed x the chance of retention is
$$
 \frac{\Pr_z(x\in C_z,\ -x\notin D_z)}
 {\Pr_z(x\in D_z\text{ or }-x\in D_z)}.
$$
The denominator is at most $2|M'|\cdot |Y|/L=2Tu(1+O(1/l))$ uniformly. The numerator averaged over x is at least $Tu(1-O(1/l))$. To see this, inclusion-exclusion gives $\mathbb E |C_z|/L\ge T|W|/L-O(T^2u^2)$, while $\mathbb E|C_z\cap(-C_z)|/L=O(T^2u^2)$. The same double-test calculation uses differences for distinct tests and sums for opposite inputs, including equal multipliers in the latter case. Conditional W densities on the relevant classes are at most $2u$. Finally the expected density of $D_z\setminus C_z$ is at most $|M'|\cdot|Y|/L-\mathbb E|C_z|/L=O(Tu/l)$. This proves the numerator estimate. Some order therefore gives the claimed density, which cannot exceed one half by exclusion at zero.

[Finite check](check_reflected_walks.py) tests the rounding step on smaller families, including all inverse branches for coefficients one and two, the probability bound and 10,308 ordered pair tests. The remaining task is a uniform deficit from one half for the enlarged graph.
