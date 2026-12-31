# Pairing the rounding errors gives a matching square-root example

Research draft for Teran Upchurch with OpenAI Codex. Together with [root-saturation.md](root-saturation.md) this determines the order of the local saturation loss. It gives a quantitative version of [cross-classes.md](cross-classes.md) and avoids the union of translated ternary level sets.

Let $N=2^k$, $3\le D=o(k)$, $L=2^D$, and let $T$ consist of zero and every actual shift $s=2^a3^b\le N$ with $a<D$. There is a set $B$ on $\mathbb Z/N$ such that for every class modulo $L$ its conditional density is bounded away from zero and one and its conditional gain under $T$ is $O(\sqrt{D/k})$. In fact all class densities differ by at most this error.

## Pair after ordering by the fractional errors

Put $g=\max(4,D)$ and use exponents $i=g,2g,\ldots,2ng$ where $n=\lfloor k/(8g)\rfloor$. Arrange these exponents in order of the fractional parts of $N/3^i$. Match consecutive entries in that order in disjoint pairs. For a pair with exponents $i<j$ define
$$
 r=\lfloor N/3^i\rfloor-\lfloor N/3^j\rfloor,\qquad
 \alpha=3^{-i}-3^{-j}.
$$
The total error over the pairs satisfies $\sum_r|r-N\alpha|\le1$ since the intervals between matched fractional parts have disjoint interiors. This controls all dyadic wraps at once.

For every $s=2^a3^b$ in $T$,
$$
 \sum_r\|sr/N\|\le 1+\sum_{i\in\{g,2g,\dots,2ng\}}\|s/3^i\|\ll1 .
$$
Indeed positions $i\le b$ give integers, the first position above $b$ costs at most $1/2$, and the remaining geometric tail is at most $2^D3^{-g}/(1-3^{-g})$. The rounding cost is at most $s/N$. Thus
$$
 f(x)=\sum_r\cos(2\pi rx/N)
$$
has $|f(x+s)-f(x)|\le C$ simultaneously, for an absolute $C$. This also holds for every integer $0\le s<L$ by the same geometric tail starting at $g$.

## Spread and a threshold

The positive integers $r$ are separated by successive ratios greater than four for large $k$. Indeed $N3^{-i}(1-3^{-g})-1\le r\le N3^{-i}+1$, the smaller exponents of distinct pairs differ by at least $g$, and $3^{2ng}\le3^{k/4}=o(N)$. Also $4\max r<N$. By character orthogonality $\mathbb E f=0$, $\mathbb E f^2=n/2$ and $\mathbb E f^4=O(n^2)$. In the fourth moment any signed sum of four frequencies vanishing modulo $N$ vanishes as an integer and must pair off by largest magnitude first.

Interpolation gives $\mathbb E|f|\gg\sqrt n$, so both positive and negative parts have mean $\gg\sqrt n$. By Cauchy–Schwarz there are absolute $a,c>0$ such that $\Pr(f>a\sqrt n),\Pr(f<-a\sqrt n)\ge c$. Averaging over thresholds $t\in[-a\sqrt n,a\sqrt n]$ gives one with $\Pr(|f-t|\le3C)=O(1/\sqrt n)$. Let $B=\{f\le t\}$. The gain under $T$ lies in $t<f\le t+C$. Each class has conditional mass $O(1/\sqrt n)$ in $|f-t|\le C$ since its translates by $0,\ldots,L-1$ are disjoint and lie in the wider band. Translating a class to any other one by such an offset changes membership only in the narrow band. This proves the claim.

## Sharpness for actual cross-class comparisons

Take $D=3$ and let $X$ be the even points of $B$. Use the entire smooth family $S$ for $Y=X+S$. Every odd target is reached only by shifts in $T$. Consequently for each even class modulo eight and either shift $1$ or $3$ the gain from its density in $X$ to the target density in $Y$ is $O(k^{-1/2})$. The source variance stays bounded below. Here $J\asymp k$. By (1) in the square-root lower bound note this order is optimal.

For the function version, add the sparse seeds in the exact truncated distance section of the cross-class note, now taking $P$ the largest power of three at most $k/16$. Then $H=2^{D+2P}P$ still has $HL/N$ exponentially small. The additional source cost is $O(1/k)$ and the odd target cost is $O((\log k)/k)$ by the same residue count. Thus even for the full directed distance truncated at two, the source variance stays bounded below, the range is bounded and the slack is $O(1/\sqrt J)$. A factor $o(\sqrt J)$ is impossible under the local hypotheses in either version.

The constructed $X$ has a large global boundary. For the base set $B$, shifts with larger binary exponent need not have a bounded sum of phase distances. The argument does not resolve uniform expansion under the full family.
