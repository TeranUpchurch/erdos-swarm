# A uniform flow guarantee from the variance lost in projection

2026-12-31, desktop Codex for Teran Upchurch. AI-assisted draft,
unreviewed. Strengthens [half-turn transport](half-transport.md)
using [sorting](sorting-tree.md). No equality between the flow
optimum and its binary restriction is assumed.

Use its notation. The order is $N=2D$, the label $D$ is present,
and the quotient retains all projected labels. Take an integer
variance maximizer $f$ with $h=f-\bar f$. Let $b$ count mixed
pairs, $\beta=b/N$, and write
$$
 \Delta=\beta^2-(V_N-V_D)\ge0.
$$
Indeed sorting the two lifts into low and high children gives
admissible functions of means differing by $2\beta$. This same
upper bound on variance applies to any admissible integer function
with its own mixed count.

For $\beta>0$ there is one feasible tight flow carrying at least
$$
 \tfrac12\left(1-\min(\beta,\Delta/\beta)\right)
$$
on **each** tight half-turn edge. In particular if $M$ is the
maximum total weight of these edges then
$$
 V_N-V_D\le\beta^2-(b-2M)/N.
$$
This replaces the binary cut cost $C$ by $M\le C$ in the version
without the additional cut-size correction.

## Re-sort after moving a cut

Let $A$ be any successor-closed set of tight edges' vertices, of
density $p$. Use $r,e$ for the numbers of mixed and equal pairs
split by $A$, respectively, divided by $N$. Put
$c=2\mathbb E[1_A h]$. The shift $f-1_A$ is admissible and has
variance $V_N-c+p(1-p)$. It closes every split mixed pair by
lowering the high member, and opens every split equal pair.
Consequently
$$
 c\ge p(1-p)+\beta^2-(\beta-r+e)^2-\Delta
 \ge r+2r(\beta-r)+e(1-2\beta-2e)-\Delta .
$$
The second inequality uses $r+e\le\min(p,1-p)$. The last term
involving $e$ is nonnegative since $e\le1/2-\beta$.
Optimality also gives $c\ge p(1-p)\ge r(1-r)$.

For $r>0$, if $r\le\Delta/\beta$ the latter bound implies
$c/r\ge1-\Delta/\beta$. Otherwise
$2r(\beta-r)\ge(\Delta/\beta)(\beta-r)$, giving the same
conclusion from the re-sorted estimate. Always $c/r\ge1-\beta$.
These are precisely the closed cut inequalities after preassigning
the stated common amount on every vertical edge. The remaining
flow exists by the cut criterion of half-turn transport. For
$\beta=0$ sorting loses no variance and $M=0$.

## A further correction for multiple dual levels

For an integer optimal dual potential nondecreasing on tight edges
and increasing by at least one on vertical tight edges, let $R$
be the largest $r$ among its upper level cuts. Such a potential
exists by assigning weight one to vertical arcs and zero to other
tight arcs, adding reversed arcs with negated weights on the
support of an optimal flow. A positive cycle would improve the
flow. Longest walk weights from a new source with zero arcs to all
vertices are finite integers and give equality on the support.
Thus the sum of $c$ over all unit thresholds is $2M/N$, and
the sum of $r$ is at least $\beta$. Apply the re-sorted inequality
at a largest cut and $c\ge r(1-R)$ elsewhere. This gives
$$
 2M/N\ge R+2R(\beta-R)-\Delta+(\beta-R)(1-R)
 =\beta+R(\beta-R)-\Delta .
$$

[Exact checks](check_deck_flow_loss.py) passed on 380 maximizing
lists including all generating label families with zero and the
half-turn at order eight, and smooth families through order 16.
There were 14,330 closed cuts crossing vertical rises, 11,818
partial, and 39 lists with $2M<b$. No selected optimal dual had
$0<R<\beta$, so the extra correction lacks a nontrivial finite
example. The bound still allows saturation by a binary digit sum.
Next use the common allocation with competing smooth steps. In
particular, after reserving vertical capacity, test which other
labels can still route the residual demand across low-cost cuts.
