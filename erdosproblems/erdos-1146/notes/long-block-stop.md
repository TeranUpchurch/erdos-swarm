# Incomplete digit blocks with an adaptive stopping rule

2026-12-31, desktop Codex for Teran Upchurch. Extends
[block stopping](block-stop.md) using the level-set method of
[vertex distance](vertex-distance.md). No minimum assumption.

At any residue modulo $2^i$ split by another $b$ digits, where the
choice may depend on the residue. Continue until singletons.
The block steps are the smooth labels divisible by $2^i$ divided
by $2^i$ and projected modulo $2^b$, including zero. Write $p_j,q_j$
for the child densities of $X,Y=X+S$, $e_j=q_j-p_j$ and $p,q,e$
for their parent averages. Use any $0<h\le1$ such that every upper
threshold of $p_j$ of density $u$ grows by at least $hu(1-u)$
under these steps. In fact it suffices that the corresponding
$q_j$ threshold has density at least $u+hu(1-u)$, by translation
of the fibers. Thus one can use observed threshold gains. For a
constant profile use $h=1$.

Sample a uniform point **of the boundary** $Y\setminus X$. Define
$$
 C=\mathbb E_{\rm boundary}\sum_{\rm path} h^{-2}.
$$
With global input, exterior and boundary densities $x,z,\epsilon$,
$$
 xz\le 19\epsilon\sqrt C.
$$
In particular fixed blocks of expansion $h_i$ give a cost proportional
to $\sqrt{\sum_i h_i^{-2}}$ regardless of coverage of differences.
The cost only needs control on paths sampled from the boundary.
This does not provide a bound independent of the exponent.

## Local estimate

Let $H>0$, $V=\operatorname{Var}(p_j)$, and
$R=\mathbb E[e_j1_{e_j\ge H}]$. Write $B,Q$ for the input and
output tails on a uniformly chosen child. Then
$$
 hV/4\le h\int_0^1 B(1-B)|t-p|\,dt
 \le\int_0^1 (Q-B)|t-p|\,dt
 \le\sqrt{HeV}+He/2+R.
$$
Indeed for two independent child inputs the integral of $|t-p|$
between the two values is at least a quarter of their squared
difference. Averaging counts both orientations. The right integral
is the mean integral from $p_j$ to $q_j$. Bound it by $e_j$
on crossing children, and elsewhere by
$e_j|p_j-p|+e_j^2/2$ and use Cauchy-Schwarz.
Absorb $\sqrt{HeV}\le hV/8+2He/h$ to get
$V\le20He/h^2+8R/h$. The product loss is
$$
 p(1-q)-\mathbb E p_j(1-q_j)
 =V+\mathbb E[(p_j-p)e_j]
 \le V+\sqrt{HeV}+R
 \le31He/h^2+13R/h.
$$

## Paying once for a large jump

Follow a uniform point of the full group and stop as soon as the
conditional boundary density reaches $H$, or at a singleton.
The expected stopped product is at most $\epsilon/(4H)$ by the
boundary martingale and the product bound $1/4$. For the losses,
a parent of probability $w$ contributes $we$ times its cost,
equivalently $\epsilon$ times the probability of visiting that
parent under the boundary law. For the $R$ term the corresponding
probability is that of first crossing on its outgoing edge. Thus
the sum of $wR/h$ over visited parents is at most
$\epsilon\sqrt C$ by Cauchy-Schwarz, since at most one crossing
contributes per path. Telescoping gives
$$
 xz\le\epsilon(1/(4H)+31HC+13\sqrt C).
$$
Take $H=1/(10\sqrt C)$.

## Limitation of optimizing widths alone

For $xz>0$ put $\mu=\epsilon/(xz)$ for this particular input.
With observed threshold gains the unsplit cost is
$\max(1,(x(1-x)/\epsilon)^2)=\max(1,(x+1/\mu)^2)$.
The estimate above bounds any adaptive cost below by
$\max(1,1/(19\mu)^2)$. Consequently the optimal choice changes
the cost by at most an absolute factor. A uniform cost bound is
equivalent to the original target. One must exploit extra information
about the labels, not just optimize the partition.
