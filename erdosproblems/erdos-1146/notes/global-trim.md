# Trimming against all predecessors

2026-12-31, desktop Codex for Teran Upchurch. Uses the notation of
[trimmed supply](trimmed-supply.md). Assume $0<\mu\le a\le1$.
Set
$$
 \lambda=(g_\mu(y)-y)/\epsilon,\quad r=(\lambda-K)_+,
 \qquad P=\mathbb E[re],\quad N=\mathbb E[(K-\lambda)_+ e].
$$
Then
$$
 (P-N)_+^2\le24P\sigma.
$$
This localizes the loss to fibers whose capacity falls below the
global growth rate. In particular $P\le2a\epsilon$ since both
$\lambda$ and $K$ lie in $[1/(1+a),1+a]$. For $\lambda$ use
$\lambda=(1+\mu(1-y))/(1+\mu y)$.

## A common removal

Fix $0<\theta\le1$, $C=K+\theta r$. For a subset $U$ of the
boundary let $V=X\cap(U-S)$, using **all** predecessors. Write
$u,v$ for their respective densities on each coset. Maximize
$\mathbb E[u-Cv]$ globally over $U$. In every coset
$u\le\eta+Kv$: this is immediate if $Kv\ge u$, and otherwise
$v<e/K$ and the secant proof of trimmed supply applies since
$V$ contains all internal predecessors. Thus
$$
 \theta\mathbb E[rv]\le\sigma,\qquad
 \mathbb E[ru]\le 2a\sigma+2\sigma/\theta.
$$
Here the maximum is nonnegative by the empty choice.
Let $X'=X\setminus V$, $Y'=Y\setminus U$. Now $X'+S\subseteq Y'$.
Testing the maximizer against its union with any surviving boundary
subset $W$ bounds the global density of $W$ by the integral of $C$
on $X'\cap(W-S)$.

## The missing internal gain

Start unions at $X,Y$ and insert translates of $X',Y'$ in the same
order with $T$ first. The returned output piece lies in the surviving
boundary. All its predecessors in $X'$ belong to the returned input
piece because $X'+S\subseteq Y'$ and $X+S=Y$. So each output gain
costs at most the integral of $C$ on the returned input piece.
For the internal steps the return does not change the coset.

The input union stays inside $Y'$. After internal steps let $b$ be
its missing density relative to $Y'$ on each coset. Then
$$
 0\le b\le q-u-g_a(p-v),\qquad \mathbb E b\le\sigma.
$$
Indeed $b\le\eta-u+Kv$ by the secant estimate when $Kv\le e$,
and otherwise use $b\le e-u$ because the initial input is retained.
Average and use $\mathbb E[u-Kv]\ge0$.

Thus internal steps cost $\le\mathbb E[C(e-u-b)]$. The rest
cost at most $(1+a)\mathbb E b$, giving a total of at most
$\mathbb E[C(e-u)]+2a\sigma$. The final output is $Y'+S$
because $X\subseteq Y'$. By minimality and concavity its gain is
at least $g_\mu(y-\mathbb E u)-y\ge\lambda(\epsilon-\mathbb E u)$.
Consequently
$$
 (1-\theta)P-N\le (1-\theta)\mathbb E[ru]+2a\sigma
 \le 6\sigma/\theta.
$$
For $P>N$ take $\theta=(P-N)/(2P)$ to conclude. Reflection gives
the same test with $p,q$ replaced by $1-q,1-p$ using $-S$.
The slack need not be identical under reflection.

This argument controls a signed average. Positive and negative
contributions can still balance even when the individual fibers
have very different rates.

For finite tests the same proof works with arbitrary $a,\mu>0$
by setting $M=\max(1,a,\mu)$, using the interval
$[1/(1+M),1+M]$ and replacing $6$ by $1+5M$. The final factor
is then $4(1+5M)$. The secant argument only needs positivity.
