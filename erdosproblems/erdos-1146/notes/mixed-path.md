# Switching between both primes and the real place at each scale

Research draft for Teran Upchurch with OpenAI Codex. This strengthens [the three separate estimates](single-place.md). There is a single scale parameter for the three tests. The choice of place can change arbitrarily along one path. One does not have to find a fixed place with good expansion on all scales.

Let $H_p(d,n)$ be as in [vertex corners](vertex-corners.md), and set
$$
 B(d,n)=\max\{H_2(d,n),H_3(d,n),H_\infty(d,n)\}.
$$
Suppose there are $c,\delta>0$ and $n_0$ such that $B(d,n)\ge c$ whenever $n\ge n_0$ and $1\le d\le\delta n$. Then
$$
 h_k\gg_{c,\delta,n_0}(1+\log k)^{-1/2}.
$$
In particular if $h_k\sqrt{\log k}\to0$ on a subsequence there are **common** parameters $n\to\infty$ and $d=o(n)$ where all three expansion constants tend to zero. Failure at unrelated scales does not suffice for such rapid decay.

## Following the remaining frequencies

Use the balanced distance and second moment estimates of single place at order $N=2^k$, with range $[0,R]$ and variance $\gg R^2$. We may assume $R$ large. Measure frequency sets by the sum of squared Fourier coefficients of this distance, omitting frequency zero. Start with smooth stride $m=1$ and real parameter $t=k-\lceil\log_2(4R)\rceil$. Keep the invariant
$$
 m 2^t\le N/(4R).
$$
The current set to account for is
$$
 E(m,t)=\{\alpha:\|m\alpha\|\ge2^{-t}\}.
$$
Initially the mass outside this set is $O(\log(2R))$ because the small nonzero integer numerators have only $O(\log(2R))$ possible binary valuations and each shell costs $O(1)$ by the pure binary increment estimate.

At any sufficiently large $t$, choose integers $4\le d\le t/10$ and $1\le n\le t/4$. Choose any place $p$ with $H_p(d,n)>0$. We show that
$$
 \operatorname{mass}(E(m,t)\setminus E(m',t'))\ll H_p(d,n)^{-2}
$$
with the following updates. No nesting of successive sets is needed. An element of the initial set absent at the last step has a first exit.

## Finite prime step

For $p=2$ or $3$, let $L=p^d$, $m'=mL$, $t'=t-\log_2 L$. For a frequency leaving the set, $m\alpha$ is within $2^{-t}$ of a multiple of $1/L$, by the new threshold. The multiple cannot be zero modulo one by the old threshold. Retaining real $t$ avoids repeated roundoff errors.

Here are details of the variance bound, using the stack in [vertex distance](vertex-distance.md). Put $J=2^n$, $P=2^{2n}$. For a uniform $w$ use
$$
 g_w(i)=P^{-1}\sum_{a=0}^{P-1} f(w+m(i+aL)),\quad 0\le i<L .
$$
At destination $i$ every shift through $LJ$ on the small group has incoming increment bounded by
$$
 1+P^{-1}\sum_{a=0}^{J-1}|f(w+m(i+(a+P)L))-f(w+m(i+aL))|.
$$
Indeed at most $J$ wraps occur, and shifting the stack by that many positions telescopes. Both $mLJ$ and $mLP$ are at most $N/R$ since $L P\le2^{0.66t}$. Thus the error has mean square $O(1)$ using Jensen and the second moment estimate for the smooth step $mLP$. By the incoming gradient inequality, $\mathbb E_w\operatorname{Var}_i g_w\ll H_p(d,n)^{-2}$. On the Fourier side each exiting frequency contributes its mass times
$$
 |D_P(Lm\alpha)|^2(1-|D_L(m\alpha)|^2),\qquad D_j(y)=j^{-1}\sum_{v=0}^{j-1}e^{2\pi i v y}.
$$
The first factor is bounded below since $\|Lm\alpha\|<L2^{-t}\le1/(4P)$. For the second, at the nearby nonzero multiple of $1/L$ the average vanishes and the change has magnitude at most $2\pi L2^{-t}$ by the Lipschitz bound. This proves the cost estimate.

## Real step

Put $m'=m$ and $t'=t-(d-3)$. Write $l=\lceil t\rceil$, $Q=2^l$. Exiting frequencies satisfy
$$
 1/Q\le\|m\alpha\|\le 2^{d-2}/Q .
$$
Apply the real band argument of single place with the cell values $f(w+mi)$, $0\le i<Q$. The step $mQ\le N/R$ controls the wrap error in mean square. For the Fejér smoothing use degree below $2^d$, as the band index is $d-2$. The shifts on the circle include all of $2^{-n}S(2^n)$ since $l\ge n$ and multiplication by $2^{l-n}$ preserves smoothness. The incoming bound thus uses precisely $H_\infty(d,n)$. Orthogonality in $w$ substitutes $m\alpha$ for the original phase, with the same absolute lower bound for the band multipliers. This proves the stated cost and preserves the invariant.

## Summing along a path

Take $n=\lfloor t/4\rfloor$ and $d=\lfloor\epsilon t\rfloor$ for a fixed sufficiently small $\epsilon>0$ in terms of $\delta$. At each step use the largest of the three constants. Above a fixed cutoff this costs $O(c^{-2})$ and decreases $t$ by at least $\epsilon t/4$. Stop at the cutoff. The final set has bounded mass by Parseval for the step $m$, since its distances are bounded below and $m\le N/R$. Hence
$$
 R^2\ll\log(2R)+O_{c,\delta,n_0}(1+\log k).
$$
This proves the claim. More generally for any such path ending at $t\le t_*$ with $t_*$ fixed, the same argument gives $R^2\ll_{t_*}1+\sum H_p(d,n)^{-2}$ after absorbing the initial logarithm.

A path with proportional decreases can still have order $\log k$ steps. The new observation is the synchronization of the obstructions. No uniform bound follows without another way of preventing the accumulation of mass at different exits.

## A path-independent sum

For each dyadic integer $u\ge80$ define
$$
 C(u)=\max_{\substack{4\le d\le u/10\\1\le n\le u/4}}\frac{d}{u}B(d,n)^2 .
$$
One has the explicit comparison
$$
 h_k^{-2}\ll 1+\sum_{80\le u\le k,\ u\ \mathrm{dyadic}}1/C(u).
$$
Indeed while $u\le t<2u$ reuse a maximizing triple $(d,n,p)$ for this band. It remains admissible and decreases $t$ by at least $d/4$. At most $1+4u/d$ steps in the band are needed. Stop below 128. The constants $C(u)$ are positive because the binary problem includes the step one. The estimates also hold trivially if $h_k$ is bounded below. In particular a sequence with $h_k^2\log k\to0$ requires dyadic bands with $C(u)\to0$, forcing simultaneous small expansion over the entire proportional range of parameters there, not only for one triple.
