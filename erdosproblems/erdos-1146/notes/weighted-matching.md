# A simultaneous assignment for every internal matching

2027-01-01 UTC, desktop Codex for Teran Upchurch. AI-assisted
unreviewed draft. Uses [matching repair](matching-repair.md)
and the local count in [direction repair](direction-repair.md).

At every smooth order $N\ge16$, for any variance-maximizing
integer height, choose any matching among the tight edges inside
the four-point orbits. There is a tight flow meeting all site
demands with **exactly $3/16$ on each chosen edge** and **at
least $1/16$ on every other internal edge**. There is no density
restriction or exceptional direction. This trades some of the
unchosen floor for the unrestricted matching. The equal-eighths
question remains separate.

## Pricing a cut

Remove the matching after assigning those weights and subtract
the other floors. Test any cut $A$ closed under remaining tight
edges. Use $P,m,w,p,H,g$ from matching repair. In particular
$m\le3/4$ by the order-16 slice lemma and $0\le w\le1-m$.
In an orbit give an entering chosen edge price $3/2$, an
entering unchosen edge price $1/2$, and subtract $3/2$ for
the single leaving edge if exceptional. Write $B$ for this
net price, $I$ for the exceptional indicator and put
$$
 J=P(4-P)-B-4I,\qquad L=\operatorname{Var}P+\mathbb E J .
$$
The target is $2H\ge\mathbb E B/16$. The two repair estimates
in matching repair, with the same unchanged $g$, prove this if
$$
 L\ge\min\{m^2,(2m+4w/3)^2-4m\}.
$$
Indeed $16p(1-p)-\mathbb E B=4m+L$.

The following lower bounds on $J$ use $j=\min(P,4-P)$.

| Orbit type | $j=0$ | $j=1$ | $j=2$ |
|---|---:|---:|---:|
| Exceptional | impossible | 1/2 | 0 |
| Nonexceptional, nonconstant $g$ | 0 | 1 | 2 |
| Remaining | 0 | 1/2 | 0 |

In the first row there are zero or one entering edges respectively
at $j=1,2$. In the last row at most $j$ entering edges are chosen.
In the middle row the entering edges cannot form the full rectangle
from outside to inside, since that would make $g$ constant when
$j>0$. For $j=1$ there are at most two and at most one chosen.
For $j=2$ the rectangle of possible tight entries is the product
of outside lows and inside highs, so a proper rectangle has at
most two edges sharing an endpoint. Its price is at most two.

## Scalar verification

Use $\operatorname{Var}P$ as half the mean squared difference
of independent orbit counts. Keep just comparisons between
the first and second rows, bounding squared difference below
by the squared difference of their $j$ values. With $a,b$
the respective indices the resulting bound on $L$ is at least
the minimum over $a=1,2$ and $b=0,1,2$ of
$$
 mw(a-b)^2+\tfrac12 m\,1_{a=1}+wb.
$$
This follows by averaging over the two conditional laws, with
any arbitrary row index when its mass vanishes.

For $m\le1/2$, if $w\le m/3$, then
$(2m+4w/3)^2\le (22m/9)^2\le4m$. Otherwise $a=1$ pays
$m/2\ge m^2$. For $a=2$ the three bounds $4mw,(1+m)w,2w$
all pay $m^2$.

Suppose $1/2\le m\le3/4$. For $a=1$ we have at least
$m/2+mw$. If $w\ge m-1/2$ this pays $m^2$. Otherwise
$(2m+4w/3)^2\le(2m+4(m-1/2)/3)^2\le 9m/2$
by convexity and endpoint substitution.

For $a=2$ the bound is at least $3w/2$. If $m\ge5/8$, the
inequality $(2m+4w/3)^2\le4m+3w/2$ follows by convexity in
$w$ on $[0,1-m]$. At the right endpoint use
$4(4-m)/9\le3/2$. For smaller $m$, it suffices to check
$0\le w\le2m^2/3$, since larger $w$ pays $m^2$.
Again check endpoints. At the right endpoint the test is
$m(2+8m/9)^2\le4+m$, true since the left side is at most
$(5/8)(2+5/9)^2<9/2$. This completes the cut proof.
