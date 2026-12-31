# Transfer and constraints on a thin family of frequencies

Local research draft for Teran Upchurch with OpenAI Codex. Conditional on the derivation in [packing.md](packing.md) and [averaging.md](averaging.md). Partial result only.

Use $\gamma_k$ from [corners.md](corners.md) and, for large $t$, write
$$
 D(t)=\frac{\log t\log\log\log t}{\log\log t}.
$$
Extend this to a positive nondecreasing function at small $t$. The following bounds use absolute constants.

## Consequence for the actual cyclic shifts

The grouping from [Davis](https://itsdavis.com/solved-conjectures/results/erdos-1146-expansion/) and [Lopez](https://github.com/Javilop/erdos-1146-digit-changes) gives
$$
 \gamma_k\ge \exp(-C D(k)).
$$
To see this directly, take the frequency $\alpha=a/2^e$ with odd $a$ and $1\le e\le k$. For the last 512 possible exponents put one unit of weight on $2^{e-1}$ for each such exponent. Otherwise assign $e$ to the largest power of two $H$ at most $\min(e,(k-e)/512)$. In each group use the union of
$$
 \{2^{e-h}3^l:1\le h\le H,\quad 0\le l<\lceil512H/\log_2 3\rceil\}
$$
over the group's exponents. These are allowed shifts. There are $O(H^2)$ distinct shifts because either $e<2H$ or $k-e<1024H$. Assign each shift in that group weight $1/\min_a F(H,a)$, the minimum taken over odd numerators. Add weights from different groups. For every nonzero frequency the weighted sum of squared distances is at least $1/24^2$ by the definition of $F$. By [averaging.md](averaging.md) the total weight is $O((1+\log k)\exp(C_0 D(k)))$ and the logarithm can be absorbed by increasing $C_0$. Normalize, then average against an arbitrary frequency distribution.

For $X$ of density $\beta\in(0,1)$ on the group of order $2^k$, normalize the squared nonconstant Fourier coefficients of its indicator by their sum $\beta(1-\beta)$. Applying $\gamma_k$ to that distribution and using Parseval gives
$$
 \frac{|(X+S_k)\cup X|-|X|}{2^k}
 \ge 8\gamma_k\beta(1-\beta).
$$
Indeed $|(X+s)\setminus X|/2^k$ is half the squared normalized $L^2$ translation difference, and $4\sin^2(\pi t)\ge16\|t\|^2$. This still falls short of a uniform constant.

## Each possible failure must avoid short exponents

Let $\Delta$ denote the maximum in either (A) or (B) of the [three-case reduction](corners.md). For (A) write $e$ for the exact denominator exponent of $Z$. For (B) use $e=1+\lfloor\log_2 Y\rfloor$. For $1\le r\le n/4$,
$$
 \Pr(e\le r)\le 4\Delta/\gamma_{2r}\le 4\Delta\exp(C D(2r)).
 \tag{1}
$$
For (A) round to a multiple of $2^{-2r}$ on the indicated event. Since $3^r<2^{2r}$ the result is nonzero modulo one. For each $s\in S_{2r}$ use
$$
 \|s\operatorname{round}(2^{2r}Z)/2^{2r}\|
 \le \|sZ\|+\|2^{2r}Z\|.
$$
Both terms are tested, so conditioning and squaring gives (1). For (B) just take the shifts $2^{n-2r} S_{2r}$. Thus if $\Delta\to0$, the exponent $e$ exceeds every fixed power of $1/\Delta$ with probability tending to one, using $D(t)=o(\log t)$ and (1) at $r=\lfloor n/4\rfloor$ first.

There is also a bound in terms of $n$ for (A). Let $q$ be the other prime. If $p^e\le n$ then at least half the time indices $0,\ldots,n-1$ lie in complete periods of $q^j Z$. For $p=3$ the orbit contains all units, and for $p=2$, $e\ge3$, the orbit together with its negative contains all units. Indeed $v_3(2^{2t}-1)=1+v_3(t)$ and $v_2(3^{2t}-1)=3+v_2(t)$ for $t\ge1$ by the binomial theorem or lifting the exponent. At 2 the powers of 3 are $1,3$ modulo 8, so their negatives are disjoint. The smaller orders are direct. The cosine average over the units modulo $p^e$ is zero for $e\ge2$ by subtracting the sum over multiples of $p$ from the full sum, and is negative for $e=1$. Since $1-\cos(2\pi t)\le2\pi^2\|t\|^2$, averaging over time gives
$$
 \Pr(p^e\le n)\le 4\pi^2\Delta.
$$
This does not control the full interval between $\log_p n$ and $o(n)$.

## A further restriction if the digit estimates have positive density

Suppose for this paragraph that the two deterministic arrays in the proof of [corners.md](corners.md) have uniform positive detection density. This is an additional hypothesis. Then any failure of type (A) must spread the exponents across many scales. In fact
$$
 \sup_{1\le r\le n/8}\Pr(r\le e<2r)\ll\Delta.
$$
For each such exponent average over $0\le i<2r$ and $0\le j<8r$ in $p^i q^j$. The exponents $i=e-h$, $1\le h\le r$, test the whole array of height $r$ with the given odd or prime-to-three numerator. The conditional mean for each such frequency is therefore bounded below by a constant. The assumed upper bound on each individual shift proves the assertion.

The same concentration restriction holds for type (B) with $1\le r\le n/8$. For $r\le e<2r$, restrict to $2^{n-8r} S_{8r}$ and the frequency $Y/2^{8r}$. The average over these shifts is bounded below uniformly. Otherwise along $r\to\infty$ the rational approximation (1) of the corners note would apply with $k=8r$. Since $2^{-7r-1}\le Y/2^{8r}<2^{-6r}$ the approximating rational of denominator $2^{o(r)}$ must be zero, yet the allowed error is $2^{-8r+o(r)}$. For bounded $r$ positivity follows by the shift 1 in $S_{8r}$ and finiteness.

These bounds do not exclude a distribution spread over arbitrarily many scales.
