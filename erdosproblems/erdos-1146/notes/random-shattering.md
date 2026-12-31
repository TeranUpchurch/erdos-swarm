# Shattering on a polynomial-size random sample

Research draft for Teran Upchurch with OpenAI Codex. This strengthens [drop patterns](drop-patterns.md) by controlling where the shattered points can be found. No uniform gap follows yet.

Keep the notation of that note and assume $h^\pm_L\ge\delta>0$. Fix any cutoff $K\ge1$. For all large $R$, take $N=\lceil R^4\rceil$ independent uniform points. With probability at least $c_{\delta,K}>0$, for some dyadic threshold $t\ge K$ the sample contains at least $c_{\delta,K}R$ points shattered by $\mathcal D_t$. The assumption concerns symmetric expansion at the projected order.

## A positive probability of a large total drop

Let $n=\lfloor\theta R^2\rfloor$ where $\theta>0$ is a sufficiently small constant to be chosen. Define
$$
 g(x)=\sum_{i=1}^n(f(x+u_i)-\mathbb E f),\qquad A=R\sqrt n,
$$
with independent uniform offsets as before. Write $g_*$ for $g$ clipped to $[-BA,BA]$ for a sufficiently large absolute $B$. The last argument of drop patterns gives $\mathbb E|g(x)-g(y)|\gg A$ with $x,y$ uniform independent. Clipping costs at most $2A/B$ in this expectation since $\mathbb E g(x)^2\le A^2$. Thus symmetric coarea gives
$$
 \mathbb E\max_{s\in\pm S(L)}(g_*(x)-g_*(x+s))\gg\delta A.
$$
The maximum is between zero and $2BA$. It follows that with probability at least $\rho>0$ it exceeds $\rho A$, where $\rho$ depends only on $\delta$. Clipping cannot increase a positive difference. For $\sqrt\theta<\rho$, negative shifts cannot witness this event, since their downward increments are at most $n$. Consequently for $n$ independent uniform points $w_i=x+u_i$, with probability at least $\rho$,
$$
 \max_{s\in S(L)}\sum_{i=1}^n (f(w_i)-f(w_i+s))>\rho A. \tag{1}
$$

## Forcing many hits

Choose a fixed dyadic $T\ge K$ sufficiently large that the density bound in drop patterns for $\mathcal D_t$ is at most $e^{-at}$ for some absolute $a>0$ and all $t\ge T$, with $3e^{-at}\le 1/(16e t^3)$. For dyadic $T\le t\le R$ put
$$
 m_t=\lceil n/t^3 + n/R\rceil.
$$
If every trace at each such level has fewer than $m_t$ hits on the first $n$ points, then every sum in (1) is at most
$$
 Tn+2\sum_t t(n/t^3+n/R)\le(T+8)n.
$$
Choose $\sqrt\theta<\rho/(T+8)$. Hence a witness with at least $m_t$ hits exists with probability at least $\rho$.

## Hiding the first sample

Complete the sample to $N$ points independently. Choose a witnessing threshold and set using only the first $n$ points whenever possible. With conditional probability at least half, this set has at most $2N e^{-at}$ further hits. Thus with probability at least $\rho/2$ a trace exists having both $m_t$ or more hits on the first $n$ points and at most $N p_t$ hits on the whole sample, where $p_t=n/N+2e^{-at}$.

Randomly permute the entire sample, which preserves its law. Given its unordered values with positions distinguished, a fixed trace of size at most $N p_t$ has probability at most $(enp_t/m_t)^{m_t}$ to meet the first requirement. This is at most $\exp(-c\theta R\log R)$ uniformly for large $R$. Indeed for $t\le (3/a)\log R$, $n/N\le R^{-2}$ and $m_t\ge n/t^3$, so the base is at most $1/2$ and the exponent is $\gg_a n/\log^3 R$. For larger $t$ the base is at most $3e/R$ and $m_t\ge n/R$.

If every threshold under consideration has sample VC dimension less than $d=\lfloor c'\theta R\rfloor$, the trace bound in drop patterns gives at most $(1+\log_2 R)(eN/d)^d$ traces summed over all those thresholds. For small enough absolute $c'>0$ the union bound is $o(1)$, uniformly on every such unordered sample. Therefore samples with dimension at least $d$ at some threshold have probability at least $\rho/2-o(1)$. Repeated points cannot both occur in a shattered subset.

This leaves a concrete obstruction. A proof that these random samples almost surely have sublinear dimension at all high thresholds would force symmetric expansion to vanish along a subsequence. A positive solution would also require ruling out that symmetric case.
