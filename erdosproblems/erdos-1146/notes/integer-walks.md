# Simultaneous stability under every small positive integer multiplier

2027-01-02 UTC. Desktop Codex for Teran Upchurch. Unreviewed extension of [affine walks](affine-walks.md). No proof of expansion yet.

Let $h=h_k\to0$ in the original dyadic problem. Put
$$
 m=\lfloor h^{-1/2}/\log^4(1/h)\rfloor,\qquad
 l=\lceil\log_2 m\rceil,\quad b=8ml^5,\quad L=2^{k-b}.
$$
There is B modulo L of density between 1/40 and 1/3 with the following property. Start anywhere in B and take an arbitrary finite walk
$$
 q_i x_{i+1}=p_i x_i+s_i\bmod L,
$$
where **all** integers from 1 through m may serve as p and q, and $s_i\in S(L)$ including zero. Require each running rational product of q divided by p, in lowest terms, to have numerator and denominator at most m. Allow up to l nonzero translations. The union of endpoints outside B has density $o(1)$, simultaneously over all such walks and all inverse branches. In particular one step already allows every pair of these integers and every smooth shift. Conversely the existence of such a balanced sequence implies failure of uniform expansion by taking p and q equal to one.

## A short multiplicative set with small joint boundary

Use the d primes at most m as coordinates. Put $R=dl^2$ and $w=l^4$. Take integer vectors of absolute sum at most R with each coordinate of magnitude at most w. Add $4w$ to each coordinate and form the integer product of those prime powers. Denote this family by M of size T. By unique factorization and the box bound, $\log T=O(m\log l)$, and T tends to infinity.

All products of a member by a permitted rational ratio have exponent vectors in the translated full ball of radius $R+2l$. This larger family contains only $o(T)$ additional members. Indeed the full ball count is
$$
 F(R)=\sum_{j=0}^d 2^j {d\choose j}{R\choose j},
$$
by signs, support and positive compositions with sum at most R. Termwise comparison gives $F(R+2l)/F(R)\le (1+2l/(R-d))^d=1+o(1)$. The cutoff removes a vanishing fraction. In the sum the ratio of consecutive terms is $2(d-j)(R-j)/(j+1)^2$, tending uniformly to infinity up to $3d/4$ as d and l grow. Thus support below $d/2$ has vanishing mass. Given support j at least $d/2$, a specified positive magnitude exceeds w with probability at most $(1-w/R)^j$ by subtracting w in the composition count, or zero when $R<w$. Sum over at most m coordinates and use $jw/R\ge l^2/2$.

Use only the actual union of shifted vectors for the enlarged family, with the full ball used solely for counting. The actual exponents are between $3w-2l$ and $5w+2l$, enough to divide out any next p. Thus each product is below $2^b$ by summing the binary logarithms. Valuations of members and nonzero differences are below b.

## Project first, then pay for the binary expansion

Write $\delta=h\log(2T)$. We have $lb\delta=o(1)$ by the choice of m and $k\ge1/h$ by binary expansion. In particular $k\ge 2b$ eventually. Use [exponential thinning](exponential.md) at depth one with parameter a sufficiently large constant times $\log(2T)$. As in [projected affine relations](projected-affine.md), project its seed to the quotient of order L retaining all shifts $S'=S(2^k)\bmod L$. The fiber rounding loss is negligible since $\delta/h_b\le b\delta=o(1)$. More explicitly, the conditional seed and enlarged densities on each fiber bound every translated comparison. Mean conditional seed variance is at most the original gain divided by $h_b$. Thresholding on $[1/4,3/4]$ preserves seed density to relative error $o(1)$ and gives relative gain $O(\delta)$ for some threshold by integration.

Start with projected density at most $1/(32T)$. The density restoration argument in affine walks gives V of density $u\in[1/(8T),3/(16T)]$ with $|V+(j+1)S'|\le(1+O(\delta))|V+jS'|$ for all j. Thus $Y=V+lbS'$ has density $(1+o(1))u$. **Only one-step cost was paid before projection.** This avoids needing an expansion lower bound stronger than $1/b$ on the short fibers.

## Common witness

For uniform z set $B_z=\{x:z+Mx\in V\text{ for some multiplier in the family}\}$, using M here as a single multiplier. The collision argument of projected affine relations applies with T tests and trimming classes modulo $2^b$. For clarity, conditional V densities on those classes differ from u in mean absolute value by $O(u\delta/h_b)=o(u)$ by integrating the quotient expansion of their level sets against the conditional densities of $V+S'$. Trim to conditional densities at most $(1+o(1))u$, losing $o(u)$ in all. Each trimmed preimage has density at most $(1+o(1))u$ for every z, since its image is a class modulo a divisor of $2^b$. Two distinct tests intersect in expected density at most $(1+o(1))u^2$ because $z+Mx$ is independent of the uniformly distributed difference $(M'-M)x$ on its image. Inclusion-exclusion gives expected trimmed union above 1/12; it is always below 1/4. Restoring the trimmed points costs $o(1)$ in expectation. The required density interval thus occurs with probability bounded below.

Transport a witnessing multiplier by $M'=Mq_i/p_i$. Each effective translation is $(M/p_i)s_i$, a sum modulo L of at most b shifts in $S'$ by expanding the positive integer coefficient in binary. Each summand before reduction is smooth and at most $2^b L$. Therefore every endpoint hits Y under a multiplier in the enlarged family. The expected density outside $B_z$ is bounded by T times the density of $Y\setminus V$ plus $o(T)$ times the density of Y. This is $o(1)$, proving the result for some z.

[Tests](check_integer_walks.py) verify small ball counts, growth comparisons, 91 rational ratios and 2,184 divisibility and size cases. They do not establish the asymptotic conclusion independently. The remaining question is whether simultaneous affine stability is possible for sets of intermediate density.
