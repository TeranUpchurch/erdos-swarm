# Averaging out a direction in the three cases

Local research draft for Teran Upchurch with OpenAI Codex. This simplifies the tests in [corners.md](corners.md). It leaves a one-index minimax question for each place.

Use the same support restrictions with $d=o(n)$. For $p=2,3$ and $q$ the other prime, replace (A) by
$$
 \max_{0\le l\le d}\frac1n\sum_{j=0}^{n-1}
        \mathbb E \|p^l q^j Z\|^2=o(1).
 \tag{2}
$$
For the real case write $\beta=\log_2 3$, $u_j=3^j2^{-\lceil j\beta\rceil}$. Replace (B) by
$$
 \max_{0\le l\le d}\frac1n\sum_{j=0}^{n-1}
        \mathbb E \|2^{-l}u_jY\|^2=o(1).
 \tag{3}
$$
The following equivalences concern existence of sequences, allowing a change in $n$ by a constant factor. The law being tested need not be the same law as in the original conditions.

For (2) necessity follows by averaging. Conversely choose $J$ independently uniformly in $0,\ldots,m-1$, $m=\lfloor n/2\rfloor$, and use $Z'=q^JZ$ modulo one. It is still nonzero since $q$ is a unit. For any $0\le j,l\le m$ with $l\le d$, its expected distance squared after the shift is at most $n/m$ times the maximum in (2), by containment of the time interval in $[0,n)$. For $l>d$ the phase is integral. This gives (A).

For (3) necessity follows from (B) by taking the first $\lfloor n/4\rfloor$ time indices, since $s=3^j 2^{n-\lceil j\beta\rceil-l}\in S_n$ throughout this range for $0\le l\le d$ and all sufficiently large $n$.

For the converse let $\Delta$ denote the maximum in (3). The same averaged bound, up to an absolute factor, holds for every $l>d$. Indeed $Y\le2^d$, so $2^{-d-1}u_jY\le1/2$. If $2^{-d}u_jY$ is close to 1, dividing by 2 need not preserve a small distance. We handle this endpoint as follows.

For $n\ge2$, at least a fixed positive proportion of $0\le j<n$ have $u_j$ between $1/2$ and $7/8$. In fact if $u_j>7/8$ then $u_{j+1}=3u_j/4\le3/4$ since the exponent ceiling increases by two. At these sites $\|2^{-d}u_jY\|\ge2^{-d}Y/14$ for every $Y$. Consequently $\mathbb E(2^{-d}Y)^2\ll\Delta$, which proves the bound for all $l>d$.

Now choose $J$ as for (2) and use $Y'$ equal to a nearest integer to $u_JY$. Since $1/2<u_J\le1$ this lies in $[1,2^d]$. The mean square rounding error is at most $(n/m)\Delta$ by $l=0$. For $s\in S_m$ write $s/2^m=u_j2^{-l}$ with $j\le m$ and $l\ge0$. The ceiling identity gives
$$
 u_j u_J=2^{-c} u_{j+J},\qquad
 c=\lceil j\beta\rceil+\lceil J\beta\rceil-\lceil(j+J)\beta\rceil\in\{0,1\}.
$$
The unrounded mean squared distance is bounded by adding the two time sums for $l$ and $l+1$, since $c$ may depend on $J$. Thus it is $O(\Delta)$ uniformly in $s$. Rounding increases the estimate by at most a constant factor using $(x+y)^2\le2x^2+2y^2$. This proves (B).

## Form of the remaining problem

All three tests can now be written with a random starting point and a sequence of $d+1$ states. For (2) the successive states are $p^l Z$ modulo one and the cost of a state $z$ is the time average of $\|q^j z\|^2$. For (3) they are $2^{-l}Y$ in the real line and the cost at $y$ is the time average of $\|u_j y\|^2$. A lower bound on the maximum expected cost must use the same index $l$ for all outcomes. Allowing that index to depend on the sampled starting point would lose precisely the minimax restriction.
