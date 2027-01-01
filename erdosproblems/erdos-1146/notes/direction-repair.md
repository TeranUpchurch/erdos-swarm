# Only the negative quarter direction can obstruct matching repair

2027-01-01 UTC, desktop Codex for Teran Upchurch. AI-assisted
unreviewed draft. Uses [matching repair](matching-repair.md)
and the scalar notation of [joint quarter repair](joint-quarter.md).

At smooth order $N\ge16$, preassign one eighth on each tight
edge internal to the order-four subgroup, fixing the weights of
a chosen matching exactly. Feasibility holds unless the matching
uses the negative quarter direction on more than two fifths of
all orbits. In particular the entire matching can mix positive
quarter and half-turn directions freely. The negative direction
exception is a necessary condition for failure, not an example.

## Direction components

Suppose a residual cut violates the prescription. In an
exceptional orbit write $x$ for the low endpoint inside and
$x+t$ for the high endpoint outside. The direction is $t$.
Link exceptional orbits if there is an external tight edge
between their endpoint sets. Such edges can only go low to low
or high to high. Low to high violates closure. High to low is
impossible by translating the step by the destination direction,
since a high source cannot increase within its orbit.

If an edge goes low to low, translate it by the destination
direction. The source translate must be high, and outside by
external closure. Thus it is the unique high outside and the
directions agree. For high to high translate backwards by the
source direction. The target translate must be low and inside,
so again the directions agree.

The two clipped sets of matching repair are nested and differ
only at these endpoints. Both are successor closed. One can
therefore add entire endpoint components independently to the
smaller set while keeping closure. Assign signs to components,
take one set for the positive signs and the complementary
choice for the other. Write $d$ for the smallest absolute signed
sum of component sizes in units of all orbits. The two densities
are $p\pm d/4$ and the sum of centered demands is unchanged.
Thus the first repair now requires only $L\ge d^2$.

## Local direction counts

In each coset of order 16 use steps $1,2,3,6,9$ outside the
four-point subgroup. Let $R$ count the exceptional orbits, and
$R_1,R_2$ those of positive quarter and half-turn direction.
Then $R\le3$. Among nonexceptional orbits, at most $4-2R_1$
have both opposite pairs unequal in $g$, and at most $4-2R_2$
alternate in $g$.

The [finite checker](check_direction_repair.py) proves these
three local statements by exhaustive recursion. Three steps
cover all residues. Normalize a minimum of $g$ to zero at zero
by translation and subtracting a constant. Append values in
the range zero through three, checking inequalities as soon
as both endpoints are known. Keep exactly slices with orbit
ranges at most two and unique extremes whenever the range is
two. These are necessary conditions, so the enumeration suffices.

## A large component in a specified direction

We have $m\le3/4$ and failure requires $L<d^2\le m^2$.
As in matching repair, $m>9/20$ and
$$
 (2m+4w/3)^2>4m+L.
$$
Also $w\le1/2$ and $L\ge w(1-w)$ by joint quarter repair when
$m\le1/2$. For larger $m$ this follows from $z,w\le1-m$ and $L\ge z(1-z)+(w-z)_+$,
where $z$ counts the fraction with $P=0,4$.
We must have $w>1/5$. Otherwise the difference
$(2m+4w/3)^2-4m-w(1-w)$ is nonpositive by separate convexity
and checking the four corners of $[9/20,3/4]\times[0,1/5]$.
Thus $d>\sqrt{w(1-w)}\ge2/5$. Greedy signing bounds $d$ by
the largest component fraction $c$. Since $c>m/2$, giving
this component one sign and all others the opposite gives
$d\le2c-m$.

If the largest component has positive quarter direction, take
the half-turn as the translation for the second repair. If it
has half-turn direction take the positive quarter translation.
By the local counts respectively,
$$
 4\eta_T\le 2m+w+1-2c\le 1+m+w-d.
$$
Write $s=\sqrt{w(1-w)}$. For $s\le m\le1-w$ we have
$(1+m+w-s)^2\le4m+s^2$. Indeed the difference decreases in
$m$ on this interval, and at $m=s$ the required inequality
is $1+w+2w^2\le4\sqrt{w(1-w)}$. This holds by convexity of
the left side and concavity of the right side on $[1/5,1/2]$
and checking endpoints. Hence the second repair succeeds,
a contradiction. This leaves only the negative quarter direction.
