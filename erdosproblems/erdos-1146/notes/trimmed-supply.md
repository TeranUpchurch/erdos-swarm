# A single slack charge by trimming the boundary

2026-12-31, desktop Codex for Teran Upchurch. Partial progress on
#1146 using [selected overlaps](selected-overlap.md), [prefix
routing](prefix.md) and the [global minimum](transport.md).
All sizes are densities in the indicated group or fiber.

Let $T=S\cap D$, assume $0<a\le1$ is a subgroup odds lower bound and
$0<\mu\le1$ the global minimum. Use $g_b(t)=(1+b)t/(1+bt)$.
In each coset let $p,q$ be the densities of $X,Y=X+S$, and set
$$
 e=q-p,\quad \eta=q-g_a(p),\quad
 K=\min\left\{\frac{1+a}{1+ap},
 \frac{1+a}{(1+ap)^2}+\frac{ae}{1+ap}\right\}.
$$
Write $x,y,\epsilon,\sigma$ for the means of $p,q,e,\eta$. Then
$$
 g_\mu(y)-y\le
 \mathbb E[Ke]+3\sigma+13\sqrt{\epsilon\sigma}.
$$
There is no factor for the number of shifts. The error can still
exceed the desired second-order improvement.

## Remove overloaded subsets once

Fix $0<\tau\le1$. In each coset, for $U$ contained in its part of
$E=Y\setminus X$ let $u$ be its density and $v$ the density of
$V=X\cap(U-T)$ there. Choose a maximizer of $u-(K+\tau)v$,
choosing the empty set if the maximum is zero.
For positive excess $v\le e/(K+\tau)$. By the subgroup expansion of
$X\setminus V$, which misses $U$,
$$
 u\le\eta+g_a(p)-g_a(p-v).
$$
This is at most $\eta+Kv$. Indeed the secant slope is
$(1+a)/((1+ap)(1+a(p-v)))$. It is at most the first candidate;
if the second is smaller, multiply $K$ by $1+a(p-v)$ and use
$Kv\le e$ to get at least $(1+a)/(1+ap)$.
Thus $v\le\eta/\tau$ and $u\le3\eta/\tau$.

Every subset $W$ of the surviving boundary in this coset satisfies
$|W|\le(K+\tau)|X\cap(W-T)|$ by testing $U\cup W$ against the
maximizer. In fact this gives $|W|\le(K+\tau)|(X\setminus V)
\cap(W-T)|$ because only new predecessors contribute. This argument
includes empty inputs.

## Use all shifts, with internal shifts first

Let $Y'$ be $Y$ minus all removed sets, and $X'$ be $X$ minus all
the corresponding predecessor sets $V$. Thus $X'+T\subseteq Y'$.
Start the two unions at $X,Y$ and insert translates of $X',Y'$
respectively, first those in
$T$, then all others in $S$. For each insertion return its newly gained
points by subtracting the shift. The returned output points lie in
$Y'\setminus X$ since $X+s\subseteq Y$ for every insertion.
The final output is exactly $Y'+S$ because $X\subseteq Y'$.

For the returned output piece in any source coset its $T$-predecessors
in $X'$ lie in the returned input piece. Indeed if such a predecessor
after shifting were in the initial $X$ or an earlier translate of $X'$,
adding the internal step would place the shifted output point in
the initial $Y$ or the corresponding earlier translate of $Y'$.
Thus the output gain is bounded by the returned input gain charged
at $K+\tau$ in its source coset.

Internal insertions cost at most $\mathbb E[(K+\tau)e]$ because the
source and target cosets agree. The remaining input gain is at most
$y-\mathbb E g_a(p-v)\le\sigma+2\mathbb E v$ by subgroup expansion,
and costs at most $3\sigma+6\sigma/\tau$.
On the other hand $Y'+S$ has density at least $g_\mu(y-\mathbb E u)$.
Use $g_\mu'\le2$ and $\mathbb E u\le3\sigma/\tau$ to obtain total
error $\tau\epsilon+3\sigma+12\sigma/\tau$. Take
$\tau=\sqrt{\sigma/\epsilon}$, or pass to zero if $\sigma=0$.

## Excluding a clipped profile when the subgroup constant is small

When $\sigma=0$, write
$$
 A=\mathbb E\frac{p(1-p)}{1+ap},\qquad
 B=\mathbb E\frac{p(1-p)(1-2p)}{(1+ap)^2}.
$$
Then $e=a p(1-p)/(1+ap)$, $\epsilon=aA$ and
$K=1+a(1-2p)/(1+ap)$ by substitution. Also
$g_\mu(y)-y=\epsilon(1+\mu(1-2y)/(1+\mu y))$ since $y=g_\mu(x)$.
The trimmed bound therefore requires
$$
 B-\frac{A^2(1-2y)}{x(1-x)+\epsilon^2}\ge0.
$$
Here $\mu/(1+\mu y)=\epsilon/(x(1-x)+\epsilon^2)$.

For $x\le1/2$, put $U=\mathbb E p^2$, $W=\mathbb E p^3$.
The left side equals
$$
 x-3U+2W-\frac{(x-U)^2(1-2x)}{x(1-x)}+O(aU).
$$
Indeed the errors in $A,B$ at $a=0$ are at most $aU,2aU$,
respectively. Replacing $y$ by $x$ and dropping $\epsilon^2$
costs $O(ax^2)$ since $A\le x$, $\epsilon\le ax$ and $x^2\le U$.

Use the corrected [clipped input](power-unions.md#sharpness-for-the-averaged-two-translate-test)
with $h=c^{3/2}/2$, and take $a=o(\sqrt c)$ positive in place
of the fixed parameter there. Then $x\sim c$, $U=h+c^2+o(c^2)$
and $W=h/2+o(c^2)$. For the last estimate integrate $3t^2P(t)$,
replacing the denominator of the unclipped tail by $t$ at cost
$O(h^2)$, then clip at cost at most $c^3$. The expression becomes
$$
 2W-U+x^2-U^2/x+o(c^2)=-c^2/4+o(c^2).
$$
Thus the clipped profile fails this necessary test in that regime.
The test does not exclude other tails, nor does it treat positive
slack of unrestricted size. In particular it gives no full proof.
