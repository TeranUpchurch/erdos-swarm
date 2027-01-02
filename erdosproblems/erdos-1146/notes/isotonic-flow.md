# Projecting cuts onto the internal tight order

2027-01-02 UTC, desktop Codex for Teran Upchurch. AI-assisted
unreviewed argument. This extends the four-point repair method
to subgroups whose internal tight edges need not be complete
between height levels.

For the original smooth family on $N=2^k\ge8$, any maximizing
integer height admits one tight flow with centered divergence
and **all five** step weights between $1/12$ and $1/3$ on
each tight edge with displacement $sN/8$, $s=1,2,3,4,6$.
These are bounds on individual edges. The narrower three-step
interval from [prices32](prices32.md) is a separate conclusion.

## General transfer

Fix any subgroup of size $m$ on a finite abelian Cayley graph
as in [tight flow](tight-flow.md). Call the chosen labels within
that subgroup internal, and all others external. Take a cut $A$
closed along external tight edges. Project $a=1_A$ separately
on each coset by least squares onto vectors nondecreasing along
internal tight edges. Denote the resulting vector by $z$.
The projection is unique by strict convexity, preserves the
sum on each coset by testing both constant shifts, and lies
in $[0,1]$ by clipping.

**It also respects every external tight edge.** Fix an external
step $s$ and collect the tails $x$ of tight $s$ edges with
$z(x)>z(x+s)$. If an internal tight predecessor of $x$ has
the same projected value as $x$, commuting its step with $s$
shows that this predecessor too is such a tail. Indeed the
translated edge is tight and its values are ordered. Dually
the heads are closed under internal tight successors at the
same projected value. Hence one can decrease the chosen tails
by a sufficiently small positive constant while staying feasible,
and separately increase the corresponding heads. Optimality
requires
$$
 \sum_{\rm tails}(z-a)\le0,\qquad
 \sum_{\rm heads}(z-a)\ge0 .
$$
But every paired tail has strictly larger residual than its head
since $a(x)\le a(x+s)$. The collection must be empty.

Write $C,R$ for entering and leaving internal tight counts on
a coset. Put $K=\sum (z-a)f$ there and
$J=\sum_{i<j}|z_i-z_j|$. If for all coset patterns
$$
 J/(2m)-K\ \ge\ L C-U R ,
$$
then a single flow exists with all internal weights in $[L,U]$
for $0\le L\le U$. Indeed integrate the full successor-closed
cut pressure over the thresholds of $z$. The global density
product $p(1-p)$ dominates its average over cosets by concavity.
In one coset the integral of the density product is $J/m^2$.
Multiply by the group size and subtract the costs $K$, which
use uncentered heights since the sums are preserved. This proves
the required capacitated cuts. The same argument works for
edge-dependent prices by substituting the corresponding sums.

## Order eight

The [integer checker](check_isotonic8.py) normalizes a minimum
to zero by translation. Two steps suffice for all residues.
Recursion enforces each internal inequality once both endpoints
are assigned. All 133 heights and all 256 binary cuts per height
pass the test at $L=1/12,U=1/3$, including 26,597 cases with a
leaving edge.

For each proposed projection the checker verifies internal order,
zero sum of $z-a$, orthogonality of $z-a$ to $z$, and nonnegative
sum of $z-a$ on every internal successor-closed set. These imply
$\langle z-a,v-z\rangle\ge0$ for every internally ordered $v$
by decomposing $v$ into a constant and upper levels. Thus the
projection calculation is independently certified by the tests.
All projected coordinates are represented in units of $1/840$.

The obstacle to extrapolating the interval test is the possible
growth of $K$ along long internal chains, together with the
shrinking floor permitted by cuts having many entering edges.
