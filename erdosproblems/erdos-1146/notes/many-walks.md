# A power of the group size many equal pairs

2027-01-01 UTC, desktop Codex for Teran Upchurch. AI-assisted
unreviewed proof draft. Strengthens [comparison walks](comparison-walk.md)
by counting all walks with distinct labels. This controls a sparse
regime of the flow problem. It does not prove Erdős #1146.

For all sufficiently large $N=2^k$ any integer variance maximizer
for the smooth labels has at least $N^{1/400}$ equal half-turn
pairs. In fact put $d=\lfloor k/160\rfloor\ge1$, $\ell=4d$,
$m=2^\ell$. The number $h$ of classes modulo $m$ containing
such pairs satisfies
$$
 h\ge\frac7{64(k+1)^2}(4/3)^d.
$$
Since $(4/3)^5>4$, this implies the assertion.

## Constant-error comparison

Use the leaves modulo $m$ and the tree of [comparison walks](comparison-walk.md)
with branching 16. Inside a node of stride $P=16^i$, $i<d$, take
two children whose indices differ in the forward direction by
one or three modulo eight. Suppose each child retains more than
two thirds of its $n=m/(16P)$ leaves, all retained leaves fully
mixed with a constant lower height per child. Then the target
lower height cannot be larger than the source lower height.

Assume it is larger. Take $L=6\ell$ steps
$s_j=P3^{a+4j}$, $0\le j<L$, where $a\in\{0,1,2,3\}$ selects
the required difference modulo 16. These are actual labels with
$2\sum_j s_j<N$: indeed $4L=96d$, $3^{96d}<2^{153d}$,
$P\le2^{4d-4}$ and the steps have ratio 81.

Make a bipartite multigraph on retained leaves of the two
children. For each step connect each source leaf to its translated
target whenever both are retained. Every edge preserves orientation
bits on all points by [comparison](sparse-equal.md), in either
direction of traversal. At a vertex there is at most one edge of
each label. The graph has more than $Ln/3=2\ell n$ edges,
since each translation is a bijection and fewer than $2n/3$
pairs can be lost. Repeatedly deleting vertices of degree at most
$\ell$ cannot delete all edges, since there are at most $2n$
vertices. The remaining graph has minimum degree at least
$t=\ell+1$.

Starting at one vertex, count walks of length $r\le t$ with no
repeated label. There are at least $t!/(t-r)!$, by excluding
at most the previously used labels at each step. Walks ending
at the same vertex must have equal signed sums modulo $N$.
Otherwise their concatenation with the second reversed gives
a nonzero translation on the starting leaf preserving its bit,
impossible because the translation generates the half-turn in
its subgroup. The sums agree as integers by the size bound.
Their coefficients in $\{-1,0,1\}$ agree too, since the largest
differing step dominates twice the sum of the smaller ones.
Consequently the walks have the same length, and at most $r!$
of length $r$ end at any one vertex since the label ordering
determines the walk. Counting endpoints including the start gives
at least $\sum_{r=0}^t\binom tr=2^t>m$, impossible.

## Accumulating the losses

Discard the $h$ leaves with equal pairs. All other leaves have
constant lower height by [mixed cosets](mixed-cosets.md). At each
successive parent discard children missing at least a third of
their leaves, multiplying the number discarded by at most three.
If four or more children are now empty discard the whole parent,
a further factor at most four. Otherwise at most one residue
modulo eight lacks a surviving child. The directed steps one and
three connect the remaining residues strongly. With zero missing
after rotation, use the chain one through seven and the edges
seven to two and six to one. Each residue edge connects every
surviving representative to every surviving destination. Thus
constant-error comparison forces all surviving bases equal.

At most $12^d h$ leaves are lost. The variance comparison at
the end of [comparison walks](comparison-walk.md) gives
$7/64\le(k+1)^2 12^d h/m$, as required. The constant loss
per level still precludes a positive density conclusion.
