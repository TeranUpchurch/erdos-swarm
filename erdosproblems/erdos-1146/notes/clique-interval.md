# A common interval on all three internal directions

2027-01-01 UTC, desktop Codex for Teran Upchurch. AI-assisted
unreviewed proof draft. Uses the [variance cut bound](tight-flow.md).
Unlike [matching repair](matching-repair.md) this deals with
several leaving edges at the same site.

At order $N=2^k\ge16$ with the smooth steps included, every
integer variance maximizer has a single feasible tight flow with
$$
 1/8\le w_e\le7/32
$$
on **every** tight edge of displacement $N/4,N/2,3N/4$.
No exact weights are specified. This is a partial result only.

## Fractional repair

Call those three labels internal and their four-point orbits
blocks. By the capacitated cut criterion, it suffices to test
sets $A$ closed along external tight edges. The required
centered demand $H(A)$ must be at least one eighth times the
number of entering internal tight edges minus seven thirty-seconds
times the number leaving, divided by $N$. This follows by
subtracting the floors and giving the remaining internal edges
capacity $3/32$, with external edges unrestricted.

Each block has original height range at most one. Call it
active if an internal tight edge leaves $A$. In it let $r$ count
low points inside and $s$ high points outside. Both are positive.
In inactive blocks set $r=s=0$. Put $P=|A\cap\text{block}|$.
The leaving count is $rs$ and the entering count $C$ satisfies
$$
 P(4-P)-C\ge r(4-P)+sP-rs,
$$
by $C=(P-r)(4-P-s)$ on active blocks.

Change $1_A$ to $z$ by assigning all $r+s$ specified sites
in each active block the same value $r/(r+s)$. The block sum
is unchanged. This is nondecreasing along every tight edge.
Here are details for an external tight step. If an inside low
of an active block maps to an inside low of another, the heights
of the two blocks are offset by one. All inside lows map to
inside lows by tight closure and the unit bound. Every outside
high in the target comes from an outside high. Thus $r$ cannot
decrease and $s$ cannot increase. The same conclusion applies
if an outside high maps tightly to an outside high in active
blocks. To see these comparisons suffice, a tight step into a
modified inside low from inside forces an active source, since
the target's outside highs require outside predecessors a level
above the source point. Dually a tight step from a modified
outside high to outside forces an active target via the images
of its inside lows. A modified outside high cannot map tightly
to a modified inside low, since then a still higher target
would have no possible predecessor. All other cases follow
from external closure and $0\le z\le1$.

Let $\mathbb E_B$ average over blocks and $\theta$ be uniform
on $[0,1)$. Write $P_\theta$ for the number in a block with
$z>\theta$, and $U_\theta=\mathbb E_B P_\theta$. The threshold
sets are successor closed. Integrate the variance cut bound,
using that changing to $z$ increases the unnormalized centered
demand by $rs/(r+s)$ per active block. This gives
$$
 32H(A)\ \ge\
 4\mathbb E_B P-(\mathbb E_B P)^2-
 \operatorname{Var}_\theta U_\theta-\mathbb E_B[8rs/(r+s)],
$$
with zero contribution at $r=s=0$. The desired right side is
$\mathbb E_B(C-7rs/4)$. Dropping the nonnegative variance of
$P$, it is enough to show
$$
 \operatorname{Var}_\theta U_\theta \le
 \mathbb E_B[r(4-P)+sP+3rs/4-8rs/(r+s)].
$$

## Local certificate

By Jensen the variance on the left is at most the average
of the corresponding variances on order-16 slices, each
containing four blocks. In each slice use coordinates of
stride $N/16$. The integer height $g=f-1_A$ is admissible for
steps $1,2,3,6,9$ by external closure. The active blocks are
exactly those with range two in $g$, with $r$ minima and $s$
maxima. Thus $P_\theta-P$ equals
$(r+s)1_{\theta<r/(r+s)}-r$ there and vanishes elsewhere.

[Exact checker](check_clique_interval.py) proves the displayed
inequality slice by slice. Normalize a minimum of $g$ to zero
at zero. Three steps cover the slice, so each coordinate is
between zero and three. The recursion checks every directed
inequality at the later endpoint. For each resulting pattern
it minimizes $r(4-P)+sP$ over $r\le P\le4-s$ independently
and integrates squared deviations of the four-block average
over twelve equal intervals. These are exact since $r+s$ is
two, three or four on active blocks. All 41,959 lists and
24 unordered patterns pass. The largest extra capacity
required by this calculation is $3/32$. This does not show
that any maximizer actually needs that capacity.
