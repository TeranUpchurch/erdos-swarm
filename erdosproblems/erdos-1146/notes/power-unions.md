# Fractional powers from random unions

2026-12-31, desktop Codex for Teran Upchurch. Partial argument for #1146.
Uses [transport](transport.md), equations (5) and (6), and the coset
projection in [projection](projection.md). No smallness assumption on the
minimum odds parameter $\mu$ is needed here.

Take a minimizing pair $X,Y=X+S$, $Z=G\setminus Y$, with densities
$x,y,z$, $\epsilon=y-x=\mu xz>0$. For a subgroup $D$ write $p,q$
for the fractions of a uniform coset occupied by $X,Y$. Let $a>0$ be
any finite lower bound for the **odds** parameter on $D$ with steps
$S\cap D$. Thus $q\ge(1+a)p/(1+ap)$. Write $d=\max_{h\in D}m_X(h)$,
$K=(1+\mu z)/(1+\mu(x-d))$. In particular $K-1\le\mu z$.

For $0<r<1$ put $A_r(p)=\mathbb E(p^r-p)$. Then
$$
 A_r(q)\le K A_r(p),\qquad
 (ra/(1+a)+1-K) A_r(p)\le\epsilon.
$$

Indeed take $j$ independent uniform shifts in $D$. For every realization,
in each insertion after the first the increment in the first union is at
most $d$ by comparison with the first translate. The intersection argument
in (6) therefore bounds each second increment by $K$ times the first.
The expected union densities are $\mathbb E[1-(1-p)^j]$ and its analogue
for $q$. Mix these estimates with weights $(-1)^{j+1}\binom rj$ for
$j\ge1$. They are positive and sum to one by the binomial series and
monotone convergence at the endpoint. This gives the first inequality.
For the second use
$$
 q^r-p^r\ge p^r[(1-a(1-p)/(1+a))^{-r}-1]
 \ge ra p^r(1-p)/(1+a)\ge ra(p^r-p)/(1+a)
$$
and average.

Apply the result also to $Z$ with steps $-S$, output $G\setminus X$
by minimality. Denote its constant by $K_*$ (swap $x,z$ and use $m_Z$).
The subgroup odds bound is unchanged by negation. With $r=1/2$ and
$c=a/(2(1+a))$, when both denominators are positive we obtain
$$
 \sqrt{W_X}\le \sqrt2\,\epsilon\left[
 (c+1-K)^{-1}+K_*(c+1-K_*)^{-1}\right].
$$
Indeed the centered threshold indicator for a single $p$ has $L^2$
norm $\sqrt{p(1-p)}$, so the triangle inequality bounds $\sqrt{W_X}$
by its average. Pointwise this norm is at most $\sqrt2$ times
$\sqrt p+\sqrt{1-p}-1$ by rationalization. Use the first inequality
on the reflected output to control $A_{1/2}(1-p)$. Interchanging the
sides gives the companion bound for $W_Z$.

Thus for any fixed $\delta>0$, if $a\ge(2+\delta)\mu$ and $\mu$ is
sufficiently small depending on $\delta$, both variances are
$O_\delta((\epsilon/a)^2)$ for $a\le1$. This improves the sufficient
separation of scales in the older estimate for minimizers. For quotient
odds lower bound $b$, threshold projection gives
$\epsilon\ge b(xz-\sqrt{W_XW_Z})$ by Cauchy-Schwarz on the two centered
threshold functions (reflect the threshold for $Z$). The denominators
can still fail for very unequal sides at comparable scales. Even a
constant relative variance loss per doubling does not prove uniform expansion.

## Comparable scales with a sparse input

There is a different bound requiring no minimality. Assume finite positive
odds lower bounds $a,b$ for the subgroup and quotient respectively.
Choose $y<l<u<1$, and put
$$
 A=a(1-u)/(1+au),\quad B=b(1-y/l),\quad D=A+aB,\quad
 s=(A-B)/D,\quad T=\log(u/l).
$$
Then
$$
 \frac{\epsilon}{x}\ge B-\frac{D s}{\exp(sT)-1},
$$
where the subtracted term is $D/T$ at zero.

Indeed let $H(t)=\mathbb E\min(p,t)$ and $P(t)=\Pr(p>t)$.
Count the lengths of the intervals from $p$ to $q$, first below
$v=\min(1,(1+a)t)$, then above it. For $p\le t$ the interval below
$v$ has length at least $Ap$ by the subgroup bound. At each height
$w\ge v$, the output tail $Q(w)$ is at most $y/l$, so
$Q(w)-P(w)\ge bP(w)(1-Q(w))\ge BP(w)$ by projection.
Consequently for $l\le t\le u$,
$$
 \epsilon\ge A(H(t)-tP(t))+B(x-H(v))
 \ge Bx+(A-B)H(t)-D tP(t).
$$
Now $P=H'$ almost everywhere. Integrate the resulting lower bound
on $(t^{-s}H(t))'$ from $l$ to $u$, using $H(l)\ge0$ and $H(u)\le x$.
This gives the displayed bound for either sign of $s$.

In particular take both lower bounds equal to $m\le1$, let
$L=\log(1/y)$ tend to infinity, and set $l=yL^2,u=L^{-2}$.
Uniformly in $m$ this gives
$$
 \epsilon/x\ge m\left(1-\frac{1+m+o(1)}{L}\right)
$$
since $s=O(L^{-2})$, $D=m(1+m+O(L^{-2}))$ and
$T=L-4\log L$. Thus a fixed relative drop below both smaller odds
constants is impossible on a vanishing side (reflect if needed).
The estimate permits successive drops tending to zero and gives no
useful bound for balanced inputs.

The logarithmic order cannot be removed from these two constraints alone.
For $0<h<1$ take the continuous input tail
$P(t)=h(1-t)/(h+(1-h)t)$ on the unit interval and set
$q=(1+m)p/(1+mp)$. Then $Q(t)=(1+m)P(t)/(1+mP(t))$ exactly by
substitution. Here $x=h\log(1/h)/(1-h)^2-h/(1-h)$ and
$\int P^2\sim h$ by rescaling $t=hu$ and dominated convergence.
Thus $\epsilon=m(x-\int PQ)$ with $\int P^2\le\int PQ\le(1+m)\int P^2$.
Even normalizing by $xz$, the relative loss is of order $1/\log(1/h)$
as $h$ tends to zero, uniformly for $0<m\le1$. This is a relaxed
profile only. Realizing the two equalities with the same smooth shifts
would require additional structure.

## Two translates exclude that obstruction at a minimum

Return to a minimizing pair. Suppose $a,b\ge\mu$ and let
$U=\mathbb E p^2$, $V=\mathbb E q^2$. Then
$$
 (b-\mu)U\le (b+2\mu)xy,\qquad
 x(1-\mu z/a)\le(1+a)U.
$$
In particular
$$
 (1-\mu/b)(1-\mu z/a)\le 3(1+a)y.
$$
For $a=b=m\le1$ this gives $1-\mu/m\le\sqrt{6y}$.
The continuous profile above violates this for sufficiently small $h$.

To prove the first inequality use a union with a single uniform
translate in $D$. Its density increments $i,j$ on the two sides
have means $x-U,y-V$ and satisfy $0\le i\le x$, $0\le j\le y$.
By (5) of [transport](transport.md),
$$
 R'V-RU\le R'y-Rx+\mu\mathbb E ij\le 2\mu xy
$$
since $R=1+\mu z$, $R'=1+\mu x$, $Rx=y$. Thus
$V-U\le\mu U+2\mu xy$. On the other hand quotient expansion gives
$$
 V-U\ge b\int_0^1 2tP(t)(1-Q(t))\,dt\ge b(U-xy).
$$
Indeed for independent copies from the two marginal laws,
$\mathbb E\min(p,q')^2\le\mathbb E[pq']=xy$.
Finally subgroup expansion gives
$\epsilon\ge a\mathbb E[p(1-p)/(1+ap)]\ge a(x-(1+a)U)$.
Combining proves the claims. Reflecting gives the analogue when $z$
is small. Balanced pairs and accumulation of small losses remain open.

### Sharpness for the averaged two-translate test

Keep $0<m\le1$ fixed, set $h=c^{3/2}/2$ and replace the continuous
input above by its maximum with $c$, still taking $q=(1+m)p/(1+mp)$.
The subgroup bound is exact. The quotient bound is exact outside
$(c,(1+m)c/(1+mc))$ up to endpoints, and holds there because $Q=1$.
For the unclipped laws the second moments are $h+O(h^2\log(1/h))$
and $h'+O(h^2\log(1/h))$ for $h'=(1+m)h$
by integrating twice the height times the tail. Clipping either variable below
at $d$ adds $d^2+O(dh)$ to its second moment by integrating twice
the height times one minus the original tail up to $d$. Thus
$$
 U=h+c^2+o(c^2),\quad V=(1+m)h+(1+m)^2c^2+o(c^2).
$$
Also $x=c+O(h\log(1/c))$ by integration. The exact vertical law gives
$\epsilon=m(x-\mathbb E pq)$. For the unclipped laws
$\mathbb E pq/h\to J=\int_0^1(1+m)/(1+mt)\,dt$ by dominated
convergence using the input density $h/(h+(1-h)t)^2$.
Clipping changes that expectation by $O(c^2)$. Thus
$m-\mu\sim mJh/c$ where now $\mu=\epsilon/(xz)$ is just the
candidate ratio. It follows that
$$
 (R'V-RU)/c^2\to m(1+m+J/4)<2m(1+m)
 =\lim 2\mu xy/c^2.
$$
So the averaged upper bound used here permits square-root losses.
Even replacing $xy$ in the increment product bound by
$(x-U)(y-V)$ gives the same limit. No actual translated pair or
joint distribution of its increments is asserted. A stronger result
needs information beyond this averaged inequality and the two profiles.
