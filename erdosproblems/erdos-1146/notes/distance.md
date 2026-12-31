# Directed distances and a square-root transfer

Research draft for Teran Upchurch with OpenAI Codex. Partial result for Erdős #1146. This argument is independent of the proposed triangle estimates. It does not remove the remaining arithmetic obstruction.

For $k\ge1$ put $G=\mathbb Z/2^k$, let $S$ be zero together with the smooth shifts up to $2^k$, and let $h_k$ be the minimum of
$$
 (|X+S|_0-x)/(x(1-x)),\qquad x=|X|_0\in(0,1),
$$
using normalized cardinalities. Let $\gamma_t$ denote the minimum over distributions on nonzero frequencies modulo $2^t$ of the maximum expected squared distance $\mathbb E\|s\alpha\|^2$ over the smooth shifts up to $2^t$, as in [corners.md](corners.md).

**Claim.** For all sufficiently large $k$,
$$
 h_k\gg\sqrt{\min_{k-\lceil\log_2 k\rceil\le t\le k}\gamma_t}.
 \tag{1}
$$
More precisely when $h_k$ is small we need only $t=k-\lceil\log_2\lfloor 1/(8h_k)\rfloor\rceil$. This gives a stronger dependence on the input lower bound than the direct indicator argument in [transfer.md](transfer.md).

## Truncation

Take a minimizing $X$ and put $v=x(1-x)$ and $h=h_k$. For any nonempty $U\subseteq X$,
$|U+S|\ge(1+h(1-x))|U|$, with equality at $X$. Hence for $P_j=X+jS$,
$$
 |P_j|_0\le (1+h(1-x))^j x.
$$
Indeed, as in the growth argument of Petridis, add translates of $X$ one at a time. A previously covered portion $U$ of each translate, shifted back, has already contributed $U+S$ to the enlarged union. Thus the ratio of new contributions is at most $1+h(1-x)$. Iterate. Also $h\ge1/k$ since any translation is a sum of at most $k$ powers of two, and over a uniform translation the expected density lost by $X$ is $v$.

Assume $h$ is sufficiently small and put $r=\lfloor1/(8h)\rfloor$, $b=\lceil\log_2 r\rceil$. Then $|P_r|_0\le x+v/4$ by $e^{u}\le1+2u$ for $0\le u\le1/8$. Use
$$
 f(w)=\min\big(\{j\ge0:w\in P_j\}\cup\{r\}\big),
 \qquad D_s(w)=f(w+s)-f(w).
$$
It takes values 0 on $X$ and $r$ outside $P_r$, giving $\operatorname{Var} f\ge 3vr^2/4$ by the independent-copy formula. For $s\in S$, $D_s\le1$. Its positive set lies in $P_{r-1}$ and its translate by $s$ misses $X$. Thus
$$
 \mathbb E(D_s)_-=\mathbb E(D_s)_+\le\min(5x/4,1-x)\le3v.
 \tag{2}
$$
Here and below $w$ is uniform, and the negative part is nonnegative. In particular $\mathbb E D_s^2\le6rv$ for all $s$.

## Overlapping intervals

For every smooth $s\le 2^{k-b}$, all $2^l s$ with $0\le l\le b$ are in $S$. Put $g=(D_s)_-$. For $1\le l\le b$ and $m=2^l$ we claim
$$
 \mathbb E[g\,1_{g>4l}]\le 6v/m.
 \tag{3}
$$
Inspect an interval of $m$ successive increments $D_s(w+js)$, $0\le j<m$. Mark those with $g>4l$. If there are $a\ge1$ marks, the unmarked gaps consist of at most $a+1$ intervals, each of length less than $2^l$. Each such gap has total increment at most $l$ by expressing its length in binary and using $D_{2^i s}\le1$. Consequently
$$
 D_{ms}(w)\le (a+1)l-\sum_{\rm marked}g
 \le -\tfrac12\sum_{\rm marked}g.
$$
The bound $\sum_{\rm marked}g\le2(D_{ms})_-$ holds also when no mark occurs. Average over $w$ and use (2). No independence or disjointness between the intervals from different $w$ is needed.

For $g\le4$ the second moment costs at most $4\mathbb E g$. For $4l<g\le4(l+1)$, $1\le l<b$, it costs at most $24(l+1)2^{-l}v$. Beyond $4b$ it costs at most $6r2^{-b}v$. Adding the positive part gives
$$
 \mathbb E D_s^2\le100v\qquad (s\le 2^{k-b},\ s\text{ smooth}).
 \tag{4}
$$
Indeed $12+24\sum_{l\ge1}(l+1)2^{-l}+6+3=93$.

## Rounding and the excluded shifts

Normalize the squared Fourier coefficients of $f$ at the nonconstant characters to a probability distribution on $\alpha=j/2^k\bmod 1$. By Parseval and $4\sin^2(\pi u)\ge16\|u\|^2$,
$$
 \mathbb E_\alpha\|s\alpha\|^2
 \le\frac{\mathbb E_w D_s^2}{16\operatorname{Var} f}.
$$
This is $O(1/r^2)$ for all smooth $s\le2^{k-b}$ and $O(1/r)$ for the rest.

Let $t=k-b$. Round $\alpha$ to a closest multiple $\alpha'$ of $2^{-t}$ on the circle. For any $s\le2^t$,
$$
 \|s\alpha'\|\le\|s\alpha\|+\|2^t\alpha\|.
$$
Both terms for a smooth $s$ have second moment $O(1/r^2)$. If the rounding gives zero, the centered representative has absolute value at most $2^{-t-1}$ and at least $2^{-k}$. For some $t\le i<k$ one then has $\|2^i\alpha\|\ge1/4$ by successive doubling. By (2) and the union bound the excluded probability is $O(b/r)=o(1)$. Conditioning on a nonzero result proves $\gamma_t\ll 1/r^2\ll h^2$. This gives (1), since when $h$ is bounded below the assertion is automatic from $\gamma_t\le1/4$.

A different proof of the last exclusion uses the small integer numerator $|j|\le2^{b-1}$ and a test $2^{k-1-v_2(j)}$ giving distance $1/2$.

## What remains

In particular, any sequence with $h_k\to0$ produces a frequency distribution on a nearby smaller group with maximum mean square $O(h_k^2)$. A lower bound on $\gamma_t$ of the form $\exp(-C D(t))$ still leads to a decaying bound, with the constant in the exponent halved. The estimate alone gives no positive liminf.
