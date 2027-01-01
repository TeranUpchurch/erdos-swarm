# Exact vertical weights and simultaneous quarter-turn floors

2027-01-01 UTC, desktop Codex for Teran Upchurch. AI-assisted
unreviewed draft. Strengthens the lower endpoint of
[quarter repair](quarter-repair.md).

Let $N=2^k\ge16$ and include all smooth labels. For every integer
variance maximizer there exists a tight flow of divergence
$f-\bar f$ with **exactly $1/8$** on every vertical rise and
**at least $1/8$** on every tight rise by either quarter-turn.
The three directions can be treated together at every order.
The quarter weights need not equal their floors.

## Cut bookkeeping

Preassign these three weights and remove only the vertical edges.
For any residual successor-closed cut $A$ put $p=|A|/N$,
$H=\mathbb E[(f-\bar f)1_A]$ and $g=f-1_A$. Use the orbits of
the quarter-turn, each a clique for the original labels. On a
uniformly sampled orbit write $P$ for its number of members in
$A$, $C$ for the number of tight internal arcs entering $A$.
A leaving tight arc must be vertical. Call its orbit exceptional.
There is at most one per orbit, since the other two heights in
$g$ must be the midpoint of the gap of two. Write $m$ for the
fraction of exceptional orbits, so $r=m/4$ is the normalized
number of leaving arcs. Set
$$
 J=P(4-P)-C-3\,1_{\rm exceptional},\qquad
 L=\operatorname{Var}P+\mathbb E J .
$$
On an exceptional orbit the low endpoint belongs to $A$ and
the high endpoint does not. Each midpoint originally at the
higher level is inside, each originally lower is outside.
Thus for $P=1,2,3$ respectively $C=0,1,0$ and $J=0$.
Elsewhere $J\ge0$. If $0<P<4$ and $J=0$ on a nonexceptional
orbit, all outside-to-inside pairs are tight, so $g$ is constant
there.

The necessary and sufficient cut test is
$2H\ge(\mathbb E C-m)/16$. The two repairs from quarter repair
give
$$
 2H\ge p(1-p)-\min(r+r^2,\eta^2),
$$
where $4\eta$ is the mean number of quarter rises of $g$ per
orbit in one fixed direction. Since $4p=\mathbb E P$,
$16p(1-p)-\mathbb E C+m=4m+L$. It therefore suffices to show
$$
 L\ge m^2\quad\text{or}\quad (4\eta)^2\le4m+L.
$$

## Counting nonconstant orbits

Let $w$ be the fraction of all orbits that are nonexceptional
and nonconstant in $g$. Their contribution is one quarter rise
each, plus one more if alternating. Exceptional orbits contribute
two each. In the order-16 coordinates of quarter repair an
exceptional low endpoint $x$ forces $g(x+2)$ and $g(x+6)$ to
be the midpoint, by using steps two and six in both orders.
Their orbit cannot alternate. It is not exceptional either,
since two exceptional lows must differ by three up to sign.
These forced orbits are distinct for different exceptional lows
in the slice, again by that difference test. Consequently
$$
 m\le1/2,\qquad 4\eta\le2m+w+\min(w,1-2m).
$$

Suppose $L<m^2$. Let $z$ be the fraction with $P=0$ or $4$.
Then $z\le1-m$ and $\operatorname{Var}P\ge z(1-z)$ by taking
two independent samples. Hence $z<m$, since otherwise
$z(1-z)\ge m(1-m)\ge m^2$. Also $w\le z+\mathbb E J$ by
the constant-orbit observation. Thus
$w\le z+L-z(1-z)<z^2+m^2\le1/2$ and $L\ge w(1-w)$.
For the last assertion use monotonicity if $w\le z$, and
$w(1-w)-z(1-z)\le w-z$ otherwise.

## Scalar inequality

For $0\le w\le1/2$ and $\sqrt{w(1-w)}\le m\le1/2$,
$$
 [2m+w+\min(w,1-2m)]^2\le4m+w(1-w).
$$
Indeed above the breakpoint $m=(1-w)/2$ the left side is
constant. Below it the difference of the two sides is convex
in $m$, so only the left endpoint and an eligible breakpoint
need checking. The breakpoint is eligible exactly for $w\le1/5$.
There the assertion reduces to $(1+w)^2\le2-w-w^2$,
valid throughout that interval.

At the left endpoint put $x=\sqrt{w/(1-w)}\in[0,1]$.
After multiplying by $(1+x^2)^2$ the left minus right side is
$x(4x^3+4x^2+3x-4)$ for $x\le1/2$, which is nonpositive.
For $x\ge1/2$ it is
$(1+2x^2)^2-4x(1+x^2)-x^2$,
equal to $(x-1)(4x^3+3x-1)$, again nonpositive.
This proves the cut test and the simultaneous assignment.
No lower-valuation prescription or uniform variance bound follows.

## Keeping the individual caps

One can also require every edge whose doubled label is present
to carry at most one half. More generally take any feasible
constant lower weights per label, with some labels fixed exactly.
Subtract them, deleting the fixed labels, and minimize the sum
of squared residual weights subject to nonnegativity and the
remaining demands. By the multiplier conditions for a quadratic
minimum on a polyhedron, on each remaining tight edge the weight
is the positive part of a potential difference (target minus
source). This follows also by separating the negative gradient
from feasible directions, which gives equality multipliers and
nonnegative multipliers at the zero coordinates.

For a remaining label $s$ with $2s$ available originally, take
an edge $x$ to $y=x+s$ maximizing its positive residual weight
$u$. Every tight residual-label step out of $y$ also occurs out
of $x$ by commutation, and its residual weight cannot be larger
at $y$ by maximality of the parallel potential difference.
Similarly each incoming step at $x$ has at least as much weight
at $y$. The chosen edge itself contributes twice to the rise
of residual divergence since consecutive $s$ rises are impossible.
Hence this rise is at least $2u$. Each subtracted label has
nondecreasing divergence along the edge by the same inclusion
of incoming and outgoing steps. The subtracted $s$ floor $c_s$
alone contributes $2c_s$. Thus $2u\le1-2c_s$. This proves the
cap for labels having positive residual flow. A fixed weight
or a floor with no residual flow also obeys the cap on active
labels by the [component bound](flow-marginals.md).

For the three floors here the subtracted divergence is exactly
one half the deviation from the quarter-orbit mean, because
each orbit has four vertices and range at most one. It rises
by one half along every quarter rise. The same maximum argument
therefore gives residual weight at most one quarter there, or
**at most three eighths in total**.

## Stronger finite test

The [order-16 checker](check_half16.cpp) also fixes all three
weights to one eighth, including both quarter directions.
It deletes all three labels and uses the deviation formula
above to subtract their divergence. For every superset of the
smooth residues at order 16 all 412,195 normalized maximizing
family/list tests passed, including 355 with span above one.
This stronger exact conclusion is conjectural in general.
