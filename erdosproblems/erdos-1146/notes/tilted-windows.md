# Projection with bounded additive error in standard deviation

Research draft for Teran Upchurch with OpenAI Codex. This revisits [progression windows](progressions.md) with a potential that pays for wrap. It avoids multiplying the short-window bound by a fixed factor.

Write $N=2^k$ and let $V_k$ be the supremum of the standard deviation of real functions on this group satisfying
$$
 f(x+s)-f(x)\le1+s/N
$$
for every positive smooth $s\le N$. The representative of the step in the displayed interval matters. Boundedness of $V_k$ is equivalent to a positive uniform expansion constant. In one direction use the balanced distance of [vertex-distance.md](vertex-distance.md). In the other direction the incoming gradient estimate of that note applies with constant error two.

Let $L=2^d$, $1\le d<k$, and $m$ be a positive smooth step with $mL\le N/2$. Assume either that $m$ is a power of two or that $N/(mL)\ge k^6$. For any admissible $f$ we have
$$
 \left(\mathbb E_w\operatorname{Var}_{0\le i<L} f(w+mi)\right)^{1/2}
 \le V_d+C
 \tag{1}
$$
with absolute $C$. The proof below first treats $m$ a power of two and then gives the general error term.

## A one-sided correction

Put $u=mL$ and
$$
 h(x)=\min_{a\ge0}\{ f(x+au)+a/2\}.
$$
Here $a$ ranges over integers. Translation preserves the upper bounds on the increments of $f$, hence also those of their minimum. Moreover $h(x)\le h(x+u)+1/2$. On $0\le i<L$ set
$$
 g_w(i)=h(w+mi)+i/(2L).
$$
A step $s$ of the smaller problem costs at most $1+ms/N$ before wrapping. The backward correction costs $1/2$ if there is a wrap, exactly offset by the change of the linear term apart from $s/(2L)$. Thus $g_w(i+s\bmod L)-g_w(i)\le1+s/L$ for every such step, including $L$. The linear allowance in the definition of $V$ is what gives coefficient one in (1).

## Uniform correction cost on dyadic strides

For now let $u$ be a power of two of order $2^b$ in the group. The minimum can be restricted to $a<2^b$. For $2^{l-1}\le a\le 2^l$ with $1\le l\le b$, the interval from $x+au$ to $x+2^lu$ has cost at most $2l$ by binary expansion. Therefore
$$
 0\le f(x)-h(x)\le\sum_{l=1}^b
 (G_l(x)+2l-2^{l-2})_+,\qquad
 G_l=(f(x)-f(x+2^lu))_+.
$$
Each $G_l$ has an absolute exponential tail. Indeed the stride $s=2^lu$ doubles through its order $2^{b-l}$, so $G_l\le 2(b-l)$ by representing the negative step. In any block of $2^t$ increments along $s$, mark drops exceeding $8t$. Between them the total rise is at most $2t$ per gap. As in [distance.md](distance.md), for $1\le t\le b-l$ averaging gives $\mathbb E[G_l1_{G_l>8t}]\le4\cdot2^{-t}$. Above this range the tail vanishes. Hence the sum of the $L^2$ norms on the right is absolutely bounded. Averaging over $w,i$ and using the triangle inequality after conditional centering proves (1) on these strides.

## Other smooth strides

For arbitrary $m$, the order of $u$ may exceed the range of available doublings. This affects the tail argument. One always has $\operatorname{osc} f\le 2k$ by binary expansion. If $N/u\ge k^6$ then the correction still costs $O(1)$ in $L^2$. Indeed restrict to $a\le4k$ and $l\le\lceil\log_2(4k)\rceil$. In the preceding estimate the tail for $G_l$ is controlled through $t_l=\lfloor\log_2(N/(2^lu))\rfloor$. The part above $8t_l$ has squared norm at most $8k\,2^{-t_l}\ll k^2 u/N$ by the first-moment bound. Summing these norms costs $O(k\log(2k)\sqrt{u/N})$. The remaining truncated terms obey the same exponential bounds. This proves (1) with that buffer. For small buffers and general strides only a weaker estimate follows from this calculation.

## A consequence for the variance sequence

Take $m=1$. The mean of $f(w+i)$ over $0\le i<L$ differs by at most two between consecutive blocks going forward, but no such statement is needed. Instead split $x=i+La$ into the low $d$ bits and the remaining bits. Averaging $f(w+i+La)$ over $i$ gives a function of $a$ admissible for $V_{k-d}$ since all steps multiplied by $L$ are available and $Ls/N=s/2^{k-d}$. Total variance, averaged over $w$, gives
$$
 V_k^2\le V_{k-d}^2+(V_d+C)^2.
$$
This estimate is still consistent with unbounded, slowly growing $V_k$.

## Removing the cutoff altogether

Let $U_d$ denote the same supremum as $V_d$ but require $f(x+s)-f(x)\le1+s/2^d$ for **every** positive smooth integer $s$, with its unreduced value in the allowance. Uniform boundedness of the $U_d$ is still equivalent to uniform expansion.

Indeed $U_d\le V_d$. For the other direction, if expansion fails, take the balanced distance $f$ with range in $[0,r]$, variance $\gg r^2$, $r\to\infty$ on orders $N=2^k$. It has increments at most one for all smooth shifts through $N$. Choose $b=\lceil\log_2(2r)\rceil$ and $L=2^{k-b}$. This is possible since $r\ll k$ by binary expansion. Define $h$ and $g_w$ exactly as above with $m=1$. The correction costs $O(1)$ in root mean square. For $s\le N$ the number of wraps on the smaller group can exceed one. Each costs $1/2$ and is canceled by the linear term, leaving an increment at most $1+s/(2L)$. For $s>N$ the full range of $g_w$ is at most $r+1/2$, already less than $1+s/L$. Thus all these functions qualify for $U_{k-b}$.

For the averaged original short windows the variance not captured is at most $V_b^2\le4b^2$ by the preceding decomposition and binary expansion. Hence $U_{k-b}\ge(\operatorname{Var}f-4b^2)^{1/2}-O(1)\gg r$. This proves the equivalence. On the integer line $F(x)=g(x\bmod L)-x/L$ now satisfies $F(x+L)=F(x)-1$ and $F(x+s)\le F(x)+1$ at all smooth scales. Conversely these two line conditions give an admissible $g$ by undoing the slope.
