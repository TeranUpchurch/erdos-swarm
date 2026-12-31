# Exact prescribed half-turn weights at arbitrary order

2026-12-31, desktop Codex for Teran Upchurch. AI-assisted draft,
unreviewed. Uses [half-turn transport](half-transport.md) and
the variance cut bound of [tight flow](tight-flow.md).

Let $f$ maximize integer variance on $N=2D$ points with the
half-turn included. Write $\beta$ for the number of unequal
pairs divided by $N$. If $\beta\le1/3$, every vertical tight
edge can simultaneously carry **exactly** $\lambda$ for any
$\beta\le\lambda\le(1-\beta)/2$, with the original divergence
$f-\bar f$. Taking $\lambda=\beta$ realizes the top valuation
budgets of [height flux](height-flux.md) at every height.

Delete the vertical edges after prescribing their weights.
For a successor-closed set $A$ in the remaining tight graph,
let $q,r$ count vertical edges entering and leaving it, divided
by $N$. Put $p=|A|/N$ and $H(A)=\mathbb E[1_A(f-\bar f)]$.
The necessary and sufficient residual flow cuts are
$H(A)\ge\lambda(q-r)$.

For each leaving vertical edge its low endpoint lies inside and
its high endpoint outside. Form $A_+$ by adjoining all those
high endpoints, and separately $A_-$ by removing all those low
endpoints. Both are closed in the full tight graph. Indeed any
tight successor of an added high point is high in a mixed pair
and the corresponding low step is tight by commuting with the
half-turn. That low destination was already inside, so the high
destination is now included. Dually a tight predecessor of a
removed low point has its high partner outside by closure under
the parallel nonvertical step, hence is itself removed if inside.

Since the paired heights differ by one,
$2H(A)+r=H(A_+)+H(A_-)$. Applying the variance cut bound at
densities $p\pm r$ gives
$$
 2H(A)\ge p(1-p)-r^2-r
 \ge q(1-q-2r)-2r^2,
$$
using $q+r\le\min(p,1-p)$. Subtracting $2\lambda(q-r)$ leaves
at least $q(1-q-2\lambda)+2r(\lambda-r-q)\ge0$ since
$q+r\le\beta$. This proves the exact prescription.

Local enumeration checked 7,006 residual closed cuts across
normalized smooth maximizing lists at orders 4, 8 and 16, with
the general bound and both endpoints when applicable. The proof
does not control the other labels' weights. For larger $\beta$
the interval is empty. Next exploit the stronger re-sorting
bound on both repaired cuts, and test whether imposing the
next valuation leaves these repairs available.
