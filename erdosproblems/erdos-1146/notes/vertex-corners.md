# Localizing a common boundary near rational frequencies

Working draft on Erdős #1146 for Teran Upchurch with OpenAI Codex. This is a direct argument about vertex expansion, independent of the square-root transfer. It gives a dichotomy with an unresolved case of frequency mass spread across scales.

Put $N=2^k$, $S(M)=\{0\}\cup\{2^a3^b\le M:a,b\ge0\}$ and use normalized sizes. Suppose $Y=X+S(N)$ in $\mathbb Z/N$, $x=|X|_0\in(0,1)$, $v=x(1-x)$, $\epsilon=|Y|_0-x$, $h=\epsilon/v$. Write $\nu$ for the probability distribution of squared nonconstant Fourier coefficients of $1_X$, divided by $v$. Frequencies $\alpha$ have denominator dividing $N$.

## Two simpler families of vertex problems

For $p=2,3$ let $H_p(d,n)$ be the minimum normalized expansion on $\mathbb Z/p^d$ under $S(p^d 2^n)$. Let $H_\infty(d,n)$ be the infimum of normalized expansion on $\mathbb R/\mathbb Z$ under $2^{-n}S(2^n)$ over sets which are unions of at most $2^d$ arcs. The normalization of the gain is by the input density times its complement. In every case $d,n$ are positive integers.

A sequence with $n\to\infty$, $d=o(n)$ and $H_p(d,n)\to0$ for any one of these three places gives arbitrarily small normalized expansion in the original dyadic problem.

* For a prime use a random window of length $2^n$ with step one in the group of order $p^d$. Take as input the original set on that window, and as output the union of the two successive windows of the original enlarged set. Modulo the window length this includes the required shifts. Its mean excess is at most twice the original excess, since translation by $2^n$ is allowed. The density in any window differs from the global density by at most $p^d/2^n$ by complete periods. Thus the variance of these densities is at most $(p^d/2^n)\min(x,1-x)$, by multiplying the discrepancy by the density or its complement and averaging. The mean normalizing denominator is $(1-o(1))v$. This proves the assertion by averaging, including if some windows are empty or full.
* For the real place take a uniformly translated grid with $2^n$ points. The enlarged set restricted to this grid already includes every shift on the grid. The density discrepancy is at most $2^{d+1-n}$ by counting endpoints. The same variance argument applies.

This concerns exactly the common union of shifts. A small value of an averaged Fourier cost alone would not justify either construction.

## Prime windows

Let $L=p^d$, $R=2^n$, and $m$ smooth with $mLR\le N$. Put
$$
 A(m,L,R)=\{\alpha:\ \|m\alpha-a/L\|\le 1/(4LR)
                 \text{ for some }a\not\equiv0\bmod L\}.
$$
Then
$$
 H_p(d,n)\,\nu(A(m,L,R))\le 16h. \tag{1}
$$

Use (1b) of [progressions.md](progressions.md) with $J=R$. Its proof works unchanged for any smooth $L$ since $mLR$ is allowed. With $D_u(t)=u^{-1}\sum_{j=0}^{u-1}e^{2\pi i jt}$, the variance difference there is
$$
 v\int |D_R(Lm\alpha)|^2(1-|D_L(m\alpha)|^2)\,d\nu(\alpha).
$$
On the indicated event the first factor is at least $4/\pi^2$ by the sine formula. Also $\|m\alpha\|\ge3/(4L)$, so $|D_L(m\alpha)|\le2/3$. This proves (1). In particular we do not charge a separate error for every shift.

## Real windows

For $n\le k$, $1\le d\le n-4$, put $L=2^n$ and
$$
 A_\infty(d,n)=\{\alpha:1/L\le\|\alpha\|\le2^d/L\}.
$$
Then
$$
 H_\infty(d+2,n)\,\nu(A_\infty(d,n))\le 64h. \tag{2}
$$

For uniform $w$ form step functions $f_w,g_w$ on the circle. On $[j/L,(j+1)/L)$ they have values $1_X(w+j)$ and $\max(1_Y(w+j),1_Y(w+j+L))$, respectively. We have $f_w(t)\le g_w(t+s/L)$ for all $s\in S(L)$, and the mean integrated difference is at most $2\epsilon$ by the one-period wrap calculation. Convolve both functions with the positive Fejér kernel whose multiplier is $(1-|a|/2^{d+2})_+$ at integer $a$. Denote the results $F_w,G_w$. Both the inclusion inequalities and the mean difference bound persist.

For a uniform threshold $u$ the strict superlevel sets of $F_w$ have at most $2^{d+2}$ arcs up to null sets by the degree bound on a trigonometric polynomial, including constant cases. If $b(u)$ is their density, then
$$
 \int_0^1 b(u)(1-b(u))\,du
 =\tfrac12\int\!\!\int|F_w(t)-F_w(t')|\,dt\,dt'
 \ge \operatorname{Var}_t F_w(t).
$$
The corresponding output threshold includes every required shift of the input. Thus $2\epsilon\ge H_\infty(d+2,n)\mathbb E_w\operatorname{Var}_t F_w(t)$.

To bound this last variance, for every integer $a\ne0$ the mean squared coefficient of $f_w$ at $a$ is
$$
 \left(\frac{\sin(\pi a/L)}{\pi a/L}\right)^2
 \sum_\alpha|\widehat{1_X}(\alpha)|^2 |D_L(\alpha-a/L)|^2.
$$
This follows by integration over the cells and orthogonality in $w$. For each $\alpha$ of interest use a nearest integer $a$ to $L$ times its centered representative. It is nonzero and $|a|\le 2^d$. The cell factor and the squared $D_L$ factor are each at least $4/\pi^2$ and the squared Fejér multiplier is at least $9/16$. Summing nonnegative contributions proves (2).

## A consequence at every large scale of the digit triangles

Suppose none of the three families has a sequence of small expansion as above. Then there are constants $c>0$, $0<\delta<1/100$ and $n_0$ so all three constants are at least $c$ for $n\ge n_0$, $1\le d\le\delta n$. Otherwise take the ratio bound and gain bound tending to zero together and pass to a fixed place.

Use the triangles for $\alpha$ in [corners.md](corners.md), with coordinates $(i,\beta j)$ for $\beta=\log_2 3$. Their reduced rationals are $a/(2^u3^v)$ and their sides are $r$. For dyadic $B$ sufficiently large in terms of $\delta,n_0$, the expected area of triangles of side in $[B,2B)$ is
$$
 O_{c,\delta}(h k^2). \tag{3}
$$

First take triangles with $u>0$. Put $n=\lfloor B/2\rfloor$, $d=\lfloor\delta n\rfloor$. Round $u$ up to the nearest multiple $U$ of $d$ and $v$ up to the nearest multiple $V$ of $d$ (use the same value at equality). For $m=2^{U-d}3^V$ we have $m2^d2^n\le 2^k$ since $U+\beta V+n\le u+\beta v+B$. The rational multiplied by $m$ has exact denominator $2^{u-U+d}$, between 2 and $2^d$. The error after multiplication is at most
$$
 2^{U-d+\beta V-u-\beta v-r}/4\le 1/(4\cdot2^d2^n).
$$
Thus this frequency belongs to (1) for a window determined just by $(U,V)$. There are $O_\delta((k/B)^2)$ choices for $B\le k$. No two such triangles for one frequency use the same rounded pair, since their lower corners would differ by at most $d$ and $\beta d$ in their two coordinates, forcing intersecting interiors. The bound follows by summing (1) and multiplying by the maximum area $2B^2$.

If $u=0$, $v>0$ use $m=2^U3^{V-d}$ and $L=3^d$ instead. The identical estimate uses $U+\beta V+n\le u+\beta v+B$ and the exact denominator $3^{v-V+d}$. This again yields the claimed bound.

For the origin, if present, $r=-\log_2(4\|\alpha\|)$ since $\alpha$ is a nonzero dyadic frequency. Split $[B,2B)$ into $O_\delta(1)$ subintervals of width at most $\delta B/4$. For one with upper endpoint $t$ choose $n'=\min(k,\lceil t+2\rceil)$ and $d'=\lceil\delta B/4\rceil+2$. Then $1\le 2^{n'}\|\alpha\|\le 2^{d'}$ by the dyadic lower bound and the formula for $r$. For a nonempty subinterval $n'\ge B$ and $d'+2\le\delta n'$ for sufficiently large $B$. Apply (2) and sum.

## Limitation

This rules out a positive proportion of the total expected area in any one large dyadic band as $h\to0$, unless one of the three simpler vertex problems has small expansion. It does not rule out $O(h)$ of the total area in each of order $1/h$ or more bands. The fixed bands of bounded side have expected area $O_B(h k^2+1)$ by counting predecessors at triangle corners as in the digit argument. Closing the logarithmic loss across bands, and deciding the three simpler problems, remain open in this argument.
