# Each one of the three auxiliary problems controls variance spread

Research draft for Teran Upchurch with OpenAI Codex. This strengthens [vertex distance](vertex-distance.md) by replacing its joint hypothesis by any one of three separate hypotheses. The argument uses no digit triangles. It still has a logarithmic loss.

Use the auxiliary expansion minima $H_2(d,n),H_3(d,n),H_\infty(d,n)$ of [vertex corners](vertex-corners.md). For any **one** choice $p\in\{2,3,\infty\}$ assume that $H_p(d,n)\ge c>0$ when $n\ge n_0$ and $1\le d\le\delta n$ for some fixed $\delta>0$. Then
$$
 h_k\gg_{c,\delta,n_0}(1+\log k)^{-1/2}.
$$
Consequently if $h_k\sqrt{\log k}\to0$ on a subsequence, **all three** places admit sequences with $d=o(n)$ and vanishing expansion. The existence statements need not use the same parameters. This improves the earlier conclusion that at least one place would fail.

## A common input

Take the balanced distance $f$ on $N=2^k$ of range $[0,R]$, $R=\lfloor1/(16h_k)\rfloor$, variance $\gg R^2$ and forward increments at most one by smooth shifts through $N$. We can assume $R$ sufficiently large. All pure binary increments have second moment $O(1)$ by [exponential thinning](exponential.md). At any smooth shift $s\le N/R$ the same bound holds by [the marked-interval argument](distance.md) using $\lfloor\log_2 R\rfloor$ doublings. Indeed the mean negative part is at most one, the tail first moments at thresholds $4l$ are at most $2^{1-l}$ through that depth, and the residual second moment costs $O(R2^{-\lfloor\log_2 R\rfloor})$.

## Either finite prime

For $p=2$ take $P=2^k$, $a=k$. For $p=3$ take $P=3^a$ the largest such power at most $N/R$. It exists since $R\le k$ by binary expansion. Use a uniform starting point $w$ and $g_w(i)=f(w+i)$ on $0\le i<P$, interpreted cyclically. At destination $i$ every smooth step through $P$ has incoming increment bounded by
$$
 e_w(i)=1+|f(w+i+P)-f(w+i)|.
$$
A wrapped step uses the forward inequality at $w+i+P$. Thus $\mathbb E_{w,i}e_w(i)^2=O(1)$ by the common input.

The average variance of $g_w$ is $\gg R^2$. This is immediate for $P=N$. Otherwise by orthogonality it equals
$$
 \sum_{\alpha\ne0}|\widehat f(\alpha)|^2(1-|D_P(\alpha)|^2),\qquad
 D_P(t)=P^{-1}\sum_{i<P} e^{2\pi i it}
$$
where the sum starts at zero in the definition of $D_P$. For $\|\alpha\|\ge1/P$ the absolute value is at most $1/2$. The part $0<\|\alpha\|<1/P$ has mass $O(\log(2R))$. Indeed $P>N/(3R)$, so the centered nonzero integer numerators have size below $3R$. Split into $O(\log(2R))$ binary valuation classes. Each class has mass $O(1)$ by Parseval using the pure binary step acting by $-1$ on it.

Now reveal the base-$p$ digits of $i$ from least significant to most significant. After $l$ digits write $u=a-l$ for the remaining length. For $u$ above a fixed large cutoff reveal a block of $d=\lfloor\epsilon u\rfloor$ more digits, with $\epsilon>0$ sufficiently small in terms of $\delta$. Use $n=u-d$ so $d\le\delta n$, $n\ge n_0$ and $p^d2^n\le p^u$. Within any fixed prefix the conditional means of $g_w$ after the block, as a function on $\mathbb Z/p^d$, obey the same incoming inequality for the shifts through $p^d2^n$ with error the corresponding conditional mean of $e_w$. Indeed multiply each shift by $p^l$ and average over the remaining digits using the fiber bijection. By the incoming gradient estimate of vertex distance, the mean squared martingale increment for this block is $O_c(\mathbb E_i e_w(i)^2)$, by Jensen and averaging over prefixes. Reflection gives the same expansion constant for the reversed steps. Finish the bounded remainder by single digits, using the positive expansion of the fixed prime cycle under the step one. The number of blocks is $O_{\delta,n_0}(1+\log k)$ because the remaining length decreases geometrically. Orthogonality and averaging over $w$ prove the claim for this prime.

## The real place alone

For $L=2^n$ form the real step function on cells of length $1/L$ with values $f(w+i)$. The incoming error on cell $i$ is $1+|f(w+i+L)-f(w+i)|$, now with bounded second moment even at the largest scales because $L$ is a pure binary power. Smooth both functions by the positive Fejér kernel of degree below $2^{d+2}$ from vertex corners. The incoming estimate and its application to the smoothed functions in vertex distance give mean variance $O_c(1)$ when $n\ge n_0$ and $d+2\le\delta n$. Indeed the required sublevel and difference sets have at most $2^{d+2}$ arcs by the polynomial degree. The Fourier calculation in vertex corners then gives
$$
 \sum_{2^{-n}\le\|\alpha\|\le 2^{d-n}}|\widehat f(\alpha)|^2\ll_c1
 \quad(1\le d\le n-4).
$$
Start at $n=k$, use $d=\lfloor\epsilon n\rfloor$ for sufficiently small fixed $\epsilon$, then replace $n$ by $n-d$. After $O_{\delta,n_0}(1+\log k)$ bands the remaining frequencies have distance from zero bounded below by a fixed positive constant. Their mass is bounded by Parseval for step one. This proves the assertion without either prime hypothesis.

## What is still missing

The block estimates can each be of constant size. Orthogonality alone cannot exclude the accumulation of variance on a growing number of blocks. Even the individual auxiliary hypotheses are unproved here. A positive solution would require more than the displayed conditional rate.
