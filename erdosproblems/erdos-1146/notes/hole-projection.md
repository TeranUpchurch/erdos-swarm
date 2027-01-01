# Equal pairs must occupy many projected classes

2027-01-01 UTC, desktop Codex for Teran Upchurch. AI-assisted
draft, unreviewed. Uses [mixed cosets](mixed-cosets.md) and
[comparison](sparse-equal.md). Write $N=2D$ and call an equal
half-turn pair a hole. Let $m\mid D$ be a power of two and let
$r$ count the classes modulo $m$ containing holes. Write $z$ for
the fraction of all pairs that are holes.

For a maximizing smooth height, whenever $m\ge8$ and
$3^{m/2-2}<N$, we have
$$
 r/m\ \ge\ \min(1/8,\ 7/64+z).
$$
In particular the number of holes is at least of order $\log N$,
even when they are concentrated. This is a necessary condition,
far short of a positive proportion of all pairs.

## Proof

Call a class clean if it contains no hole. For $r<m/8$, every
residue modulo eight has a clean representative modulo $m$.
Each residue $1\bmod8$ modulo $m$ has two distinct step lifts:
use the powers $9^j$ for $0\le j<m/4$. The order of nine is
$m/8$, since $9-1$ has valuation three and squaring increases
that valuation by one at every step. The size hypothesis keeps
these powers distinct modulo $N$.

Each clean class has a constant lower height. By comparison this
height cannot increase on passing from any clean class to any
clean class one residue ahead modulo eight. Following the cycle
shows they all have the same base $a$. Each remaining class has
both an incoming and an outgoing step to clean classes. Thus all
heights are in $[a-1,a+2]$, and every hole has both values in
$[a,a+1]$ by applying the same two steps to both lifts.

Only mixed pairs in nonclean classes can contribute an extreme
value, at most one per such pair. Squaring about $a+1/2$ gives
$\operatorname{Var}f\le1/4+r/m-z$. On the other hand give
height zero to residue zero modulo eight, two to residues five
and seven, and one elsewhere. This is admissible since odd steps
are one or three modulo eight. Its variance is $23/64$, proving
the claim. Taking the largest admissible dyadic $m$ gives the
logarithmic consequence.

## Shorter test for one occupied class

For $N\ge32$ a single occupied class modulo 16 is impossible.
Translate it to zero. On the other classes the exact valuation
argument in [sparse equal pairs](sparse-equal.md) works up through
valuation three using $t=1,1,2$ for valuations one through three.
Hence all clean bases coincide. The unit step enters and leaves
the occupied class from clean classes, giving the same variance
upper bound $1/4+1/16-z<23/64$.

Beyond logarithmic moduli the second lifts used above need
not fit. Next replace a repeated label by comparisons on smaller
subclasses, keeping track of classes lost to holes.
