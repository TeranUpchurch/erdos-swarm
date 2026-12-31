# Combining multiplier tests before rounding

Research draft for Teran Upchurch with OpenAI Codex. This changes the hypotheses of [projected affine relations](projected-affine.md). No asymptotic expansion claim.

Let $h=h_k\to0$ be the minimum normalized expansion by $S(2^k)$, including zero. Take $1\le d\le b$ with $b+d<k$, $L=2^{k-b}$. It suffices that
$$
 h\le c_*\min(h_b,h_d)
$$
for an absolute sufficiently small constant $c_*>0$. Let $\mathcal M$ contain $T$ distinct positive integers below $2^d$. For a family of pairs $(p,q)$ of positive integers require $p\mid m$ for every $m\in\mathcal M$ and every pair. Assume all $mq/p$ belong to one outer family containing $\mathcal M$ of size at most $(1+\eta)T$. For each allowed $(p,q,s)$ require $(m/p)s$ modulo $L$ to be the projection of a sum of at most $r$ elements of $S(2^k)$ for every $m$. Assume $r\ge1$, $\eta+rh\log(2T)=o(1)$.

Then some $B\subset\mathbb Z/L$ of density between $1/10$ and $1/2$ has gain
$$
 O(\eta+rh\log(2T))
$$
under the union of all $qy=px+s$ from $x\in B$. Every branch counts. In particular the old condition $rh\log(2T)=o(\min(h_b,h_d))$ is unnecessary.

## First project the function

Use the distance from [vertex distance](vertex-distance.md) truncated at $R=\lfloor 1/(16h)\rfloor$. Divide by $R$ to get $g$ in $[0,1]$ of variance at least an absolute $v>0$, with forward increments at most $1/R$. Average over fibers modulo $L$ to obtain $g_0$. The same upper bound holds for projected shifts by the fiber bijection. On each fiber the shifts divisible by $L$ include the entire problem at order $2^b$ in fiber coordinates. Apply the incoming gradient estimate there with constant error $1/R$ to bound the lost variance by $O(h^2/h_b^2)$. The conditional mean of $g_0$ modulo $2^d$ likewise has variance $O(h^2/h_d^2)$ by projecting again and applying that estimate. One can cap each expansion constant at one since all are at most two by testing a half set.

Put $F=1+(\mathbb E g_0-g_0)/2$. Then $1/2\le F\le3/2$, $\mathbb EF=1$, and $\mathbb E F\log F\ge 4\lambda$ for an absolute $\lambda>0$ by the variance bound and convexity as in [exponential thinning](exponential.md). Choose $c_*$ small enough that the variance of its conditional mean modulo $2^d$ is at most $\lambda/4$. Also $F(w)\le e^{1/R} F(w+s')$ for any projected shift $s'$.

## A collision estimate allowing exponential growth

Use $n=\lceil C\log(2T)\rceil$ independent uniform offsets $u_i$ on the quotient and put $P(w)=\prod_i F(w+u_i)$. Write $C_F(z)=\mathbb E_w F(w)F(w+z)$. For $0\le j\le d$ and $z$ uniform on multiples of $2^j$,
$$
 \mathbb E C_F(z)^n\le \exp(n\lambda/4+O(n^2h^2))\le e^{n\lambda/2}.
$$
Indeed its conditional mean is the second moment of the conditional mean of $F$ modulo $2^j$, at most $1+\lambda/4$. Reveal the remaining bits as in the autocorrelation argument of exponential thinning. Each shell has squared Fourier mass $O(h^2)$ by the pure powers estimate applied to $R g_0$ on the quotient, which has the required increment bound. The sum of all shell masses is at most $1/4$. Thus the same conditional exponential moment estimate holds starting after bit $j$, using $\log u\le u-1$. The last inequality uses $nh=o(1)$.

Independently take uniform $z,x$ and write $P_m=P(z+mx)$. For distinct original labels $m,m'$,
$$
 \mathbb E P_m P_{m'}=\mathbb E_x C_F((m'-m)x)^n\le e^{n\lambda/2}
$$
because the binary valuation of their difference is below $d$. Yet $\mathbb E P_m=1$ and $\mathbb E[P_m1_{P_m<e^{2n\lambda}}]\le 1/8$ by Chebyshev under the product law tilted by $P_m$, taking $C$ sufficiently large. Each log factor is bounded and has tilted mean at least $4\lambda$.

Put $W(x)=\max_{m\in\mathcal M}P_m$. Keep the contribution of each label above the cutoff $e^{2n\lambda}$ only when no other label reaches the cutoff. The pair bound gives
$$
 T\ge\mathbb E W(x)\ge 7T/8-T(T-1)e^{-3n\lambda/2}\ge 3T/4
$$
after increasing $C$. Only the lower bound averages over $x$. For each fixed $x$, the expectation over offsets and $z$ is at most $T$.

## Rounding with independent trials

Let $W^+$ be the same maximum over the outer labels. For any allowed edge $x\to y$, $W(x)\le D W^+(y)$ with $D=e^{r/R}$ by multiplying the relation by $m/p$. With $M=D(3/2)^n$, take a threshold uniform on $[0,M]$ independent of all offsets, and take the strict upper level set of $W$. Its destinations outside itself lie in the difference between the upper level sets of $DW^+$ and $W$. For each point the expected difference is at most
$$
 ((D-1)T+D\eta T)/M,
$$
by bounding the excess maximum by the sum of extra labels. Each point is selected with probability at most $T/M$ and the average probability is at least $3T/(4M)$.

Increase $C$ so $M\ge100T$. Union $\lfloor M/(3T)\rfloor$ independent trials. Writing $u$ for the resulting density, the first two inclusion-exclusion terms give $\mathbb E u\ge (1/3-1/100)3/4-1/18>0.18$. To control the upper tail, two points in the same trial can be correlated. Instead impose a deterministic size bound on each trial as follows.

For a uniform independent pair $x,x'$ the expectation of $W(x)W(x')$ is at most $T^2 e^{n\lambda/2}$ by the same collision estimate, since $mx-m'x'$ is uniform on the multiples of $2^{\min(v_2(m),v_2(m'))}$ even for equal labels. Discard a trial if its threshold is below $e^{n\lambda}$ or its density exceeds $1/100$. The first discard costs at most
$$
 (T/8+T e^{-n\lambda})/M
$$
in expected density by splitting each label at $e^{2n\lambda}$. The second discard above that threshold costs at most
$$
 100 T^2 e^{n\lambda/2}\int_{e^{n\lambda}}^\infty t^{-2}\,dt/M\le T/(100M)
$$
by bounding density squared using the independent pair. Both discards preserve the upper bound on expected gain since the whole trial is discarded. Thus after increasing $C$ each retained trial (counting discards as empty) has expected density at least $0.60 T/M$.

Now stop adding trials when the density first reaches $1/10$. The unstopped union after the stated number of trials has expected density at least $(1/3-1/100)0.60-1/18>0.13$, hence reaches the target with probability bounded below. The stopped density on success is at most $0.11$. The gain is bounded by the sum of all trial gains, of expectation $O(\eta+rh\log(2T))$. Conditioning on success proves the assertion.

The construction still requires a separation from the two smaller expansion constants. It gives no uniform positive bound on $h$.
