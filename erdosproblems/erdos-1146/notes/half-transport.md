# Half-turn transport and a quotient chosen by a cut

Let $f$ maximize admissible integer variance on the group of order $N=2D$ with the half-turn among the labels. Write $h=f-\bar f$. Of the pairs, $b$ have distinct values. Call their low and high points $L,H$ and all remaining points $E$. Set $\beta=b/N$, half the mixed fraction of [sorting](sorting-tree.md). Let $M$ maximize total half-turn mass over [tight flows](tight-flow.md) with the original demand.

## A guaranteed simultaneous allocation

One can assign at least $(1-\beta)/2$ to **every** tight half-turn edge in a single feasible flow. Indeed subtract this common flow first. On a successor-closed set of size $a$ meeting $r$ half-turn edges across its boundary the demand left is at least
$$
 \tfrac12[a(1-a/N)-r(1-b/N)]\ge0.
$$
Here $r\le\min(a,N-a,b)$, so the quadratic is at least $r(1-r/N)$. These cuts suffice for a residual flow, by connecting a supersource to supply sites and demand sites to a supersink and using unrestricted capacities on tight edges. Thus
$$
 b(1-\beta)/2\le M\le b/2 .
$$
For the upper bound $H$ is successor closed and $L$ predecessor closed, by translating a tight rise by the half-turn. The capacities $h(H)$ and $-h(L)$ sum to $b$, where $h(A)$ denotes a sum.

## Sharper projection

Minimize $h(A)$ over successor-closed sets containing $H$ and avoiding $L$, with minimum $C$. Every half-turn edge crosses, so $M\le C$. Either $H$ or the complement of $L$ gives $C\le b/2$. This is the binary restriction of the flow dual (all tight increments nonnegative and the half-turn increments at least one).

An optimum can include both or neither member of each equal pair. Only closure within $E$ needs checking, and the half-turn preserves those constraints and weights. Intersect or unite a minimizer with its translate **on E only**. Both results minimize by additivity. Choose any such paired minimizer with $p=|A|/N$.

Then $q=f-1_A$ descends to the quotient and is admissible. This uses successor closure for tight increments and integrality for all remaining increments. Consequently, writing $V_D$ for the quotient maximum with projected labels,
$$
 V_N-V_D\le 2C/N-p(1-p)
 =\beta^2-2(b/2-C)/N-(p-\beta)(1-\beta-p).
$$
Both corrections to the sorted loss are nonnegative. This quotient may move even equal pairs. It need not be one child of a value-preserving split. In particular the inequality can be iterated using fresh maximizers at each scale, but the competition budget for a sorted tree cannot be silently carried over.

## The connected perturbation can change the answer

At order four with all residues allowed take $f=(0,0,1,1)$, a maximizer since the range is at most one. Originally $M=C=1$ by sending half along each vertical. Perturb the demand as in [the lift](flat-support.md) with root zero. The supplies become $1/2-3\epsilon/4,1/2+\epsilon/4$ and both demands become $1/2-\epsilon/4$. Maximizing the two verticals leaves $\epsilon/2$ from 1 to 2. All three used edges force the first coordinate to be $(0,1,1,2)$ up to translation. Thus the perturbed two-level assertion fails for every allowed positive perturbation.

[Exact tests](check_half_transport.py) found $M=C$ for the smooth family through 16 and all generating label sets containing zero and the half-turn at order eight. No general equality is proved. Even equality would still allow both corrections to vanish, as for the binary digit sum. A full proof needs a scale-dependent restriction specific to the powers of two and three.
