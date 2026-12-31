# Unrestricted smoothing time and the full triangle

2026-12-31, desktop Codex for Teran Upchurch. Removes the growth
assumption in [mixed smoothing](mixed-smoothing.md) for the relative
mixed moment. Uses the detection count in [increment limit](increment-limit.md).
The result controls an average over labels, not every label at once.

Suppose uniform expansion fails. Use the balanced distances on
$2^k$ with range length $R\to\infty$ and variance $\gg R^2$.
There are centered real functions $F$ on the **same** groups with
the same range and variance bounds and all smooth increments through
$2^k$ at most one, for which the uniform law on positive smooth labels
through $2^k$ has energies
$$
 R^2/k\ll E\ll1,\qquad M\ll E/R^2.
$$
The error under doubling or tripling the label law, weighted by the
squared increments as in mixed smoothing, is $O(E/R)$.
A common correction removing at least three quarters of the energy
therefore has norm $\gg R\sqrt E$. The lower bound for $E$ is weaker
than the conditional one in the previous note.

## Initial energy and endpoint terms

Each label has mean square increment at most $2R$ by zero mean,
the one-sided bound and the range. All labels with at least
$\lceil\log_2 R\rceil$ doublings left have bounded second moment
by [marked intervals](distance.md). There are $O(k\log(2R))$
remaining labels out of $\asymp k^2$. Thus $E_0=O(1)$ since
$R^2=O(k)$ by the binary martingale argument in mixed smoothing.

Let $Q$ and $F_u$ be as in mixed smoothing, now using the uniform
law on the full triangle. All bounds on individual increments are
preserved by probability averaging. The detection count and Parseval
give $E_u\gg \|F_u\|_2^2/k$. For $b=2,3$ the symmetric difference of
the lists before and after multiplying by $b$ has size $O(k)$.
A label beyond the cutoff has mean square at most $2b^2 R$ by
telescoping $b$ increments of its original label. Hence the weighted
error is $O(R/k)$, sufficient as long as variance stays $\gg R^2$.

## Stop when half the variance is lost

The presence of the unit shift ensures $F_u\to0$ as $u\to\infty$
on the centered subspace. Stop at the first $U$ at which variance
is half its initial value. The derivative identities give
$$
 \int_0^U E_u\,du=\tfrac12\|F_0\|_2^2,\qquad
 \int_0^U M_u\,du=E_0-E_U\le E_0.
$$
Take the ratio of the integrals to find a time with the claimed
relative estimate. There is no upper time constraint. The same
argument also improves the relative estimate in mixed smoothing
to $O(1/R^2)$ when using its distribution and assumptions, because
the low-order characters still account for only $O(L)$ variance.

## A finite check without computing the stopping time

For any probability law on shifts generating the finite cyclic group,
put $q$ for the multiplier of $Q$. At any time,
$M_u/E_u$ is the mean of $q$ for weights
$q\exp(-u q)|\widehat F_0|^2$. Its derivative is minus the variance
under those weights. Hence the bound holds at $U$ itself. This is
useful for numerical testing.

The weight comparison is a second-moment assertion. It does not
supply an integer-valued limit after smoothing. In particular
$E$ might tend to zero and the new functions could have arbitrarily
small nonzero increments.
