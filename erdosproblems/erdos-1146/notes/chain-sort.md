# A one-pass permutation with an exact inversion account

2027-01-02 UTC, desktop Codex for Teran Upchurch. AI-assisted
unreviewed proof draft. This replaces the averaging operations
in [one pass](one-pass.md) by ordinary sorting, preserving the
entire value distribution and retaining [joint contraction](envelope-order.md).

Fix the height $f$. For a label $s$ the tight $s$ edges form
disjoint chains including singletons, since tight cycles are
impossible. Let $T$ sort any auxiliary list into nondecreasing
order on each chain. For any family of maximal displacement
comparisons including zero and fixed costs, put
$$
 m(v,x)=\min_{d\ {\rm available\ at}\ x}\{v(x+d)-c_d\},
$$
where availability means $f(x+d)-f(x)$ attains its global
maximum for that $d$. Then
$$
 m(Tv,x)\ \ge\ (T m(v,\cdot))(x).
$$

## Proof by aligned ranks

Fix an available pair $x,y=x+d$ and index both chains by offsets
relative to these sites. The source chain goes at least as far
to the right as the target, and the target goes at least as far
to the left as the source. Indeed each forward tight step at
the target forces a parallel tight step at the source, and each
backward step at the source forces one at the target. This follows
from the maximal difference, and preserves availability at each
common offset.

If $x,y$ have one-based ranks $i,j$, then $j\ge i$. Among at
least $j$ target values at most $(Tv)(y)$, at most $j-i$ are
left of the overlap. The other at least $i$ have corresponding
source minima at most $(Tv)(y)-c_d$. Sorting proves the claim
for this pair, and taking the minimum gives the inequality.

For every convex nondecreasing $\phi$ this implies
$$
 \sum_x\phi((Tv)(x)-m(Tv,x))
 \le\sum_x\phi(v(x)-m(v,x)).
$$
First replace the new minimum by the sorted old minimum. Pairing
the two lists in the same sorted order minimizes this sum by
the two-point convex rearrangement inequality on each chain.
In particular the maximum drop along any one label cannot
increase (take just that label and zero). Once a label is
ordered it stays ordered.

## Cost identity

Start with $v=-f$ at an integer variance maximizer and process
every label once in any order. Charge each chain the sum over
all earlier-later pairs of the positive part of the earlier
minus the later value before sorting. Write $W$ for total
charge in counting units. An adjacent inversion swap raises
$\sum_x f(x)v(x)$ by its difference since consecutive heights
rise by one. Each inverted pair crosses once in stable sorting.
Thus if $v_*$ is the result, a permutation of $-f$, then
$$
 N V\le W=\sum_x f(x)(f(x)+v_*(x))
   =\tfrac12\sum_x(f(x)+v_*(x))^2\le2NV .
$$
The lower bound is the centered pressure on the ordered terminal
list, the equality uses its preserved second moment, and the
upper bound is Cauchy-Schwarz. Every label with its double
present has only two-site or singleton chains. All its inverted
pairs have integer difference exactly one by contraction, so
that stage charges precisely its number of swaps.

[Checker](check_chain_sort.py) passed 144 schedules and 1,944
envelope tests across smooth maximizing lists of orders 4, 8
and 16. A linear bound in the group size on the charge for one
schedule at each maximizer would suffice. This is missing, in
particular for the smooth labels too large for their doubles
to be included.
