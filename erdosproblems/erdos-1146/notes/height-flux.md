# Exact transport at every height, with prescribed valuation totals

2026-12-31, desktop Codex for Teran Upchurch. AI-assisted draft,
unreviewed. Uses the [sorting tree](sorting-tree.md) and the
lifting question from [rank transport](rank-transport.md).

Take any admissible integer height on the group of order $N=2^k$
with the binary steps present. At a node of order $m=2^{i+1}$,
let $\beta$ be the number of unequal pairs divided by $m$.
For each vertical rise from height $a$ to $a+1$, contribute
weight $\beta$ to the budget $W(i,a)$. Sum over all nodes without
normalizing by their depth. These weights are in counting units.

For each $i$ independently choose **any** original label $s_i$
of binary valuation $i$. There is a nonnegative flow on tight
edges using those labels, of total weight $W(i,a)$ on each
label and source height. It has individual edge weights at most
$1/2$. Its divergence $d$ satisfies
$$
 \sum_{x:f(x)=a} d(x)=\sum_{x:f(x)=a}(f(x)-\bar f)
$$
for every height. In particular total flow equals $N\operatorname{Var}f$
by pairing with $f$. The result does not assume maximality.

## Lifts and balance

At order $2^{i+1}$ the chosen label is precisely the half-turn.
Lift these rises back through each ancestor preserving labels,
end heights and separate edges. At a source pair, if both child
rises occur then the two target heights are respectively one
above the sorted source heights. Both original edges must be
tight by summing the two inequalities. Otherwise a single child
rise lifts using the intersection argument in rank transport.
More explicitly, for a low rise, take the low source and its
actual target must be low. For a high rise take the high target
and its actual source must be high. For the fixed label different
source pairs have different target pairs. Thus weights never
pile up on one edge.

Induct on the tree for the height sums. The two children have
means equal to the parent mean minus and plus $\beta$ respectively.
Correcting their divergences to the parent mean therefore needs
$-\beta$ on the low side and $+\beta$ on the high side.
These terms cancel at equal pairs when summed by height. At
unequal pairs the vertical flow supplies both. The claim starts
at singleton leaves, and the lifts preserve all height sums.

## Can a maximizer meet the same budgets pointwise?

Now allow all original labels in each valuation class and drop
the individual cap. Ask for $d(x)=f(x)-\bar f$ with exactly the
same budgets. This would provide simultaneous label control for
the [tight flow](tight-flow.md). It is strictly stronger than
the proved height identities and does not by itself settle #1146.

[Exact checks](check_height_flux.py) verified the identities
for 132 rotations of maximizing lists for smooth shifts through
order 16. The particular lifts had 1,440 site discrepancies across
the tests. For every list with the minimum at zero in this sample
(29 tests including repeats), rational phase I linear programming
found a joint feasible flow. Each primal certificate was checked
against the original equations. The test also checks individual
budget extrema by residual cycles and centered single-site tests.

The general conjecture for arbitrary added labels fails. At order
eight with labels 0 through 5 the maximizing list
$(0,0,1,1,1,1,1,2)$ has no budget $W(0,0)$. Site 6 needs positive
net inflow since the mean is $7/8$. Only 0 and 1 could supply
it, and step 6 is absent while step 5 has forbidden valuation
at source height zero. Individual class extrema alone do not
detect joint infeasibility here. The actual smooth labels at
this order include 6. Next test whether closing a label family
under doubling suffices or whether the stronger condition fails
even for the original smooth steps at larger orders.

## Exhaustion at order 32

[Order-32 check](check_flux32.py) passed joint rational certificates
for all 23 maximizing lists in the normalized enumeration. The
maximum variance is $384/32^2=3/8$. This is a finite result only.
Translations commute with pair sorting up to translation of the
children. Reflection together with negation of heights reverses
the edges and swaps the two children, reversing the height budgets
with them. Thus joint feasibility survives the reductions below.

Translate a minimum to zero and subtract its height. Two steps
reach every residue except 23, and three reach all. For span
three this forces a unique minimum and maximum. The one-step
neighbors after the minimum and before the maximum have fixed
heights, leaving six binary choices. Twenty lists maximize.
For span two put the smaller extreme class at height zero by
reflection and negation if needed. For a zero set of size $a$,
only sites outside its step neighborhood may be at height two.
If their available count is $b<a$ prune all supersets. Otherwise
the best number of twos is $t=\min(b,a+16)$ by maximizing
$32(a+t)-(a-t)^2$. Enumerating all optimal choices when this
score can match the incumbent gives three more lists with
$a=3,t=11$. Smaller spans have variance at most $1/4$.
Every candidate counted as a winner admits the original shifts
by the stated restrictions. The LP solver checks each nonnegative
solution against the original divergence and budget equations.
