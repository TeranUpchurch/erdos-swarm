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
