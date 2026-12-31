# Exponentially small densities from small expansion

Research draft for Teran Upchurch with OpenAI Codex. This supersedes the polynomial range in [thinning.md](thinning.md). No solution claim.

Suppose the minimum normalized expansion at dyadic order $N=2^k$ under $S=S(N)$ is $h\to0$. Then for integers $r\to\infty$ with $rh\le1$, there exists a nonempty $A$ with
$$
 e^{-C r}\le |A|_0\le e^{-c r},\qquad
 |A+S|\le \exp(Crh)|A|
 \tag{1}
$$
for absolute positive constants $c,C$. Here $e$ denotes the base of natural logarithms. In fact at any prescribed integer depth $m\ge1$ with $mrh\le1$ the choice can be made with $|A+mS|\le\exp(Cmrh)|A|$. The choice is allowed to depend on the depth.

## A positive weight

Use the truncated directed distance of [vertex-distance.md](vertex-distance.md) from a union of translates with truncation $R=\lfloor1/(16h)\rfloor$. Only the unconditional construction in the section on large variance is used. It gives $0\le f\le R$, $\operatorname{Var} f\gg R^2$ and $f(w+s)\le f(w)+1$ for every $s\in S$.

All **pure powers of two** satisfy
$$
 \mathbb E_w|f(w+s)-f(w)|^2\ll1.
$$
Indeed for $s=2^{k-b}$, $1\le b\le k$, a negative jump has size at most $b$, since $-s$ is a sum of $b$ powers of two modulo $N$. For each $1\le l\le b$ put $g=(f(w)-f(w+s))_+$. The interval proof in [distance.md](distance.md) gives $\mathbb E[g\,1_{g>4l}]\le 2^{1-l}$ because the increments of lengths $2^i s$ for $i\le l$ are at most one, and their mean negative parts are at most one. Thus the contributions to $\mathbb E g^2$ from $4l<g\le4(l+1)$ sum to an absolute constant. The part up to four is bounded directly.

Define $F=1+(\mathbb E f-f)/(2R)$. It takes values in $[1/2,3/2]$, has mean one and variance bounded below. For all $s\in S$,
$$
 F(w)\le F(w+s)+1/(2R)\le \exp(1/R)F(w+s).
$$
For each nonzero frequency of exact 2-adic order $j$, translation by $2^{k-1-j}$ acts by $-1$. Parseval and the pure-power bound give
$$
 w_j=\sum_{v_2(a)=j}|\widehat F(a)|^2\ll h^2,\qquad
 \sum_{j=0}^{k-1} w_j=\operatorname{Var} F\le1/4.
$$

## Concentration of the autocorrelation

Write $C(z)=\mathbb E_y F(y)F(y+z)$. Its constant coefficient is 1. Reveal the bits of uniform $z$ starting with the least significant. The change of conditional expectation at the $i$th bit, counting from one, consists exactly of the terms at frequencies of order $k-i$, since the frequencies divisible by $2^{k-i}$ survive averaging over the remaining bits. This real martingale difference has absolute value at most $w_{k-i}$. Its two conditional values are opposite, so its conditional exponential moment at $r$ is at most $\exp(r^2w_{k-i}^2/2)$ by the series for $\cosh$. Iterating and using $\log u\le u-1$ gives
$$
 \mathbb E_z C(z)^r\le\mathbb E_z\exp(r(C(z)-1))
 \le \exp(O(r^2 h^2)).
 \tag{2}
$$
In particular the right side is bounded for the whole range $rh\le1$. This argument addresses the high-moment obstruction in [thinning.md](thinning.md).

## Products and a level set

For independent uniform $u_1,\ldots,u_r$ set $P(y)=\prod_i F(y+u_i)$ and $Z=\mathbb E_y P(y)$. Then $\mathbb E Z=1$ and $\mathbb E Z^2=\mathbb E_z C(z)^r\ll1$. Cauchy–Schwarz gives $\Pr(Z\ge1/2)\gg1$. Under the probability measure with density $P(y)$ on the joint space of $y,u_1,\ldots,u_r$, the $y+u_i$ are independent with common density $F$ relative to uniform. The mean of each $\log F(y+u_i)$ in this law is $\mathbb E F\log F\gg1$, since $t\log t-(t-1)\ge(t-1)^2/3$ on $[1/2,3/2]$. The variance is bounded. For some fixed $c_0>0$, Chebyshev therefore gives
$$
 \mathbb E_{u_1,\ldots,u_r}\mathbb E_y[P(y)1_{\log P(y)<2c_0r}]=O(1/r).
$$
By Markov, choose translates with $1/2\le Z\le C_0$ for an absolute constant $C_0$, and with at least $1/4$ of unnormalized mass at $\log P\ge2c_0r$.

Write $A_t=\{P>t\}$, $T=\exp(c_0r)$, $D=\exp(mr/R)$. Then $A_t+mS\subseteq A_{t/D}$. Put $I=\int_T^\infty |A_t|_0\,dt$. We have $I\ge(1-e^{-c_0r})/4$ by the high mass just proved. Also
$$
 \int_T^\infty (|A_t+mS|_0-|A_t|_0)\,dt
 \le (D-1)Z
$$
by integration over all positive thresholds of the nonnegative difference $|A_{t/D}|_0-|A_t|_0$. The contribution to $I$ from thresholds with $|A_t|_0<3^{-r}$ is at most $(3/2)^r3^{-r}=2^{-r}$. Every threshold above $T$ has density at most $C_0/T$. Thus averaging over the remaining thresholds yields (1) since $D-1=O(mrh)$ for $mrh\le1$.

## Missing step

For a full positive answer it would suffice to rule out the small-set behavior (1) along every sequence $h\to0$, for example by an expansion bound at densities exponentially small in $1/h$ that contradicts (1). A lower bound stated solely in terms of the ambient order could still be too weak if $k$ is very large compared with $1/h$.
