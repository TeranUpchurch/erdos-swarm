# Exact weights on sparse internal matchings

2027-01-01 UTC, desktop Codex for Teran Upchurch. AI-assisted
unreviewed draft. Extends [joint quarter repair](joint-quarter.md).
No 16-point slice hypothesis is needed.

Assume only that all three nonzero elements of the subgroup of
order four are available. For any integer variance maximizer and
any matching of tight internal edges meeting at most 45 percent
of the four-point orbits,
there is one flow meeting the original demands with **exactly**
one eighth on all chosen edges and **at least** one eighth on
every other tight internal edge. Choices can differ between
orbits. A different argument below fixes the entire positive
quarter direction for smooth labels from order 16. For a whole
direction the cap argument from joint quarter repair still
applies. It is not invoked for arbitrary partial matchings.

## The remaining obstruction

Subtract the floors, delete the matching, and test a residual
successor-closed cut $A$. Use the notation of joint quarter
repair. If low vertices inside and high vertices outside occur
in one orbit, all edges between those two classes are leaving.
They form a complete bipartite graph in the matching, hence
both classes are singletons. Equivalently, in $g=f-1_A$ every
orbit of range two has unique extremes. We prove the residual
inequality for every cut closed under external tight edges
with this property and at most 45 percent exceptional orbits.
The denser matching case remains open.

Write $m$ for the fraction of exceptional (range two) orbits.
As before $P$ counts inside sites, $C$ counts entering internal
tight edges, $J=P(4-P)-C-3\,1_{\rm exceptional}$ and
$L=\operatorname{Var}P+\mathbb E J$. We have $J\ge0$ by the
same counting argument. The required inequality is
$2H(A)\ge(\mathbb E C-m)/16$.

## Two repairs with no preferred direction

Add every exceptional high endpoint to $A$, or separately remove
every exceptional low endpoint. The shifted functions are obtained
from $g$ by clipping each orbit at its minimum plus one, or from
below at its maximum minus one. These operations preserve all
external inequalities, as translation by a label bijects orbits.
Thus both are admissible. The shifted sets have densities
$p\pm m/4$ and their centered demands sum to $2H(A)+m/4$.
The variance cut bound proves the desired estimate if $L\ge m^2$.

Otherwise fix a nonidentity internal translation $T$. The maximum
and minimum of $g$ with its translate are admissible. Indeed the
maximum removes every exceptional unique minimum, and the minimum
removes every exceptional unique maximum. As in quarter repair
it suffices that
$$
 (4\eta_T)^2\le4m+L,\qquad \eta_T=\tfrac12\mathbb E|g-g\circ T|.
$$
Average over the three choices of $T$. The contribution per orbit
to the average of $4\eta_T$ is one third the sum of absolute
differences over its six unordered pairs. This is two for
an exceptional orbit. For other nonconstant orbits it
is at most $4/3$. Let their fraction among all orbits be $w$.
Thus it suffices to show $(2m+4w/3)^2\le4m+L$.

Indeed $L\ge mw$. A nonconstant nonexceptional orbit either
has $0<P<4$ and contributes at least one to $J$, or has $P$
zero or four and contributes at least $m$ to the variance
through comparisons with exceptional orbits (use two independent
draws and count both orders). Hence $w<m$. By convexity in $w$
it suffices to check $(2m+4w/3)^2\le4m+mw$ at zero and $m$.
The latter holds for $m\le36/91$. In particular this gives the
claim for $m\le3/8$.

For $3/8<m\le9/20$ the argument with $z$ in joint quarter
repair gives $w<1/2$ and $w(1-w)\le L<m^2$. Thus $w<3/10$
since $21/100>(9/20)^2$. Now $(2m+2/5)^2\le4m$ throughout
this interval by convexity and endpoint substitution.

## Positive quarter direction for smooth labels

Choose every tight edge with step $N/4$. The half-turn can
serve as $T$ in the second repair. On each order-16 slice
the steps $1,2,3,6,8,9,12$ remain. A gap of two can occur
only from $x$ to $x+4$. In each such orbit both remaining
values are the midpoint. Let $R$ count exceptional orbits
in the slice. Then $R\le2$, and among the other orbits at
most $4-2R$ have both opposite pairs unequal.

The [finite lemma checker](check_matching_repair.py) verifies this
last statement exhaustively. Translate a minimum to zero and
normalize it to zero. Two steps reach every residue so all
heights lie in $[0,2]$. At each coordinate test the inequalities
to and from earlier coordinates. This lists every required slice.

Consequently $m\le1/2$ and $4\eta_T\le2m+w+\min(w,1-2m)$,
since each nonconstant nonexceptional orbit contributes one
unless both opposite pairs differ, in which case it contributes
two. The scalar argument of [joint quarter repair](joint-quarter.md)
now applies unchanged. This fixes the positive quarter direction
exactly and keeps the other two floors and their three-eighths
caps. The negative quarter direction is not covered by this
slice lemma.
