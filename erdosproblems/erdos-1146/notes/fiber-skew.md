# A two-sided moment restriction with positive slack

2026-12-31, desktop Codex for Teran Upchurch. Use [global trimming](global-trim.md)
with $0<\mu\le a\le1$. Put $v=x(1-x)$, $V=\mathbb E(p-x)^2$ and
$J=\mathbb E(p-x)^3$. Then
$$
 \left|(1-2x)V(1+V/v)-2J\right|
 \ll av+\sqrt{v\sigma}/a.
$$
All constants are absolute. In particular if $a\to0$ and
$\sigma=o(a^2v)$, the left side is $o(v)$. This restricts general
profiles without specifying the input distribution.

## Derivation

Write $f(p)=p(1-p)$, $M=\mathbb E f(p)=v-V$.
We have $\epsilon=\mu v/(1+\mu x)\le av$,
$\mathbb E|e-af(p)|\le\sigma+a^2v$ and
$\mathbb E e^2\le a\epsilon+\sigma$ since $e\le a+\eta$.
The forward and reflected capacities and rates have expansions
$$
 K_\pm=1\pm a(1-2p)+O(a^2+ae),\qquad
 \lambda_\pm=1\pm\mu(1-2x)+O(a^2).
$$
Indeed the second candidate for $K$ has this expansion, and the
first exceeds its linear approximation by at least $-O(a^2)$
since $1-p\ge1-2p$. Reflection replaces $p$ by $1-q$ and
$x$ by $1-y$. For the rate use the exact formula in global trimming.
The reflected slack is at most $2\sigma$: the pointwise defect
$e-ap(1-q)$ equals both $(1+ap)\eta$ and
$(1+a(1-q))\eta_-$.

In each direction the signed gap $\mathbb E[(\lambda_\pm-K_\pm)e]$
is at most $O(a\sqrt{v\sigma})$ by global trimming. On the other hand
it equals
$$
 \pm a^2\left[(1-2x)M^2/v-\mathbb E[(1-2p)f(p)]\right]
 +O(a^3v+a\sigma).
$$
Here $\mu\epsilon=(1+\mu x)\epsilon^2/v$ and
$|\epsilon^2-a^2M^2|\le2av(\sigma+a^2v)$.
Expanding the bracket gives the claimed expression. Divide by $a^2$
and use $\sigma\le\epsilon\le v$.

## A profile which fails even with positive slack

Take $p$ uniform on $[1/8,3/8]$, $q=g_a(p)+a^3$ for small positive
$a$. Then $x=1/4$, $V=1/192$, $J=0$ and $\sigma=a^3$.
The candidate $\mu=\epsilon/(x(1-y))$ satisfies $\mu/a\to1-V/v<1$.
The displayed moment restriction fails as $a\to0$.

Both original expansion inequalities nevertheless hold with parameter
$a$. The vertical one is immediate. For the horizontal one let
$P(t)$ be the input tail and $Q(t)$ the output tail. Without the
added slack it suffices to prove $P(s)\ge g_a(P(g_a(s)))$.
For $s,g_a(s)$ in the interval $[l,u]$ the odds of $P(s)$
are $(u-s)/(s-l)$, whose logarithm decreases at rate
$1/(u-s)+1/(s-l)\ge1/(1-s)+1/s$. Thus these odds fall by
at least a factor $1+a$ between $s$ and $g_a(s)$. The cases outside
the interval follow from the constant tails, and increasing $q$
preserves the inequality. This is a test of the relaxation, not a
counterexample in a cyclic group.

The condition remains silent for a symmetric profile centered at
one half. Controlling those profiles requires another input.
