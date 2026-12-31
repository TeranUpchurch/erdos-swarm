# Sorting all path lengths at once loses too much

Use the [binary sorting tree](sorting-tree.md) on the group of order $2^k$. Keep the decision bits in their original positions, with zero for min and one for max. Apply this same sorting procedure separately to an admissible height $f$ and the directed word distance $d(z)=\min\{r:z\in rS\}$ from zero. Write $F,C$ for the respective outputs. Identify an index with the set of positions of its one bits. Both outputs are increasing under inclusion, since later sorts preserve pointwise order.

## What survives

For all indices $x,y$ we have
$$
 F(y)-F(x)\le C(y\setminus x).
$$
Indeed start with $f(v)-f(u)\le d(v-u)$. At a single half-turn of size $D$, each lift of the displacement bijects the two source sites to the two targets. For equal child bits use the cheaper displacement lift and compare the two ordered lists coordinatewise. For a high source and low target the cheaper lift also suffices. For a low source and high target the particular lifts attaining the extrema can be connected for at most the larger cost. These are exactly the two children of the displacement cost, selected by the target bit minus the source bit in set difference. This argument also works for distinct source and target functions satisfying the original two-function inequality. Iterate on the three selected children to finish. Applying it to $f=d$ gives $C(x\cup y)\le C(x)+C(y)$.

This retains every length simultaneously. For example the masks with $C\le r$ have cardinality exactly $|rS|$ and are closed under deleting bits. No choice of how to express the displacement is needed.

## Why it cannot give a full proof alone

Let $L=\lceil\log_2 |S|\rceil$. Any mask $z$ of cost $r$ has all its submasks at cost at most $r$, so $2^{|z|}\le |rS|\le |S|^r$. Consequently the increasing integer function
$$
 F_0(x)=\lceil |x|/L\rceil
$$
satisfies **all** the displayed height constraints, by subadditivity of rounding up and $|y|\le |x|+|y\setminus x|$. Its standard deviation under uniform bits is at least $\sqrt{k}/(2L)-1/2$ by the triangle inequality after centering the rounding error. For the actual smooth shifts $L=O(\log(k+1))$, so this diverges.

This is only a counterexample to the sufficiency of the sorted inequalities. The height in ordinary binary order violates the original inequality already at order 256 from 0 to 243. The test keeps no information about which of the two displacement lifts sends a specific source to the high target. The next step needs that information before sorting, for instance by tracking several translated copies with compatible choices of orientation.

[Checker](check_compressed_paths.py) tests sorted distances, sorted maxima through 16, and the artificial witness for binary and smooth steps through order 512.
