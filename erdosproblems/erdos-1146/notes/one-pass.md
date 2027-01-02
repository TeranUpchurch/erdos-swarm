# One pass through the tight labels

2027-01-02 UTC, desktop Codex for Teran Upchurch. AI-assisted,
unreviewed. This turns [isotonic repair](isotonic-flow.md)
into a scheduling criterion for the full variance problem.

Fix a feasible height $f$ on a finite abelian Cayley graph.
For any group displacement $d$ and integer $j\ge1$ such that
$f(x+d)-f(x)\le j$ everywhere, write $B$ for the set of tails
where equality holds. For a real vector $v$ define the violation
along such a pair to be $v(x)-v(x+d)$.

## Simultaneous contraction

Let $z$ be the least squares projection of $v$ onto the cone
nondecreasing on tight edges for any subset of labels. For every
convex nondecreasing real function $\phi$,
$$
 \sum_{x\in B}\phi(z(x)-z(x+d))
 \le \sum_{x\in B}\phi(v(x)-v(x+d)).
$$
In particular every positive-part threshold sum decreases weakly.
The sum is over the same pairs before and after projection.
Individual violations can move.

Choose a nonnegative nondecreasing subgradient selection and
evaluate it at the projected violations, obtaining weights $a(x)$
on $B$, extended by zero. Decreasing $z$ by a sufficiently small
positive multiple of $a$ is feasible. Indeed on any imposed
tight edge into $x\in B$ the predecessor belongs to $B$ and
the parallel edge translated by $d$ is tight by the displacement
bound. When the imposed edge has equal projected endpoints,
the predecessor violation is at least as large. Hence its
weight is at least $a(x)$. Similarly increasing $z$ at the
heads $x+d$ by the same weighted amounts is feasible, by the
corresponding successor argument. These are separate variations.
The two first-order inequalities give
$$
 \sum_{x\in B} a(x)[(z(x)-z(x+d))-(v(x)-v(x+d))]\le0.
$$
The supporting line inequality proves the claim.

## Work and variance

Take an integer variance maximizer, $h=f-\bar f$, and start with
$v_0=-h$. Cover all labels by any ordered list of subsets.
At each stage project the current vector onto the cone for just
the next subset. Every previously enforced label remains ordered
by contraction with the positive part. Thus after **one pass**
the final vector $v_*$ is ordered everywhere.

Use uniform means for inner products. Each work increment
$\langle h,v_i-v_{i-1}\rangle$ is nonnegative since $h$ is
feasible and the projection residual is orthogonal to $v_i$.
The final vector satisfies $\langle h,v_*\rangle\ge0$ by
integrating the [closed-set pressure](tight-flow.md) on its
upper levels. The norm never increases. Consequently
$$
 V\ \le\ \sum_i\langle h,v_i-v_{i-1}\rangle
   =V+\langle h,v_*\rangle\ \le\ 2V.
$$
For a single label with its double present the projection simply
averages the inverted pairs of a matching. Its work is half
the sum of current positive violations divided by the group size.
Every individual violation is at most one by contraction using
$\phi(t)=(t-1)_+$.

Every label can also be processed individually without a doubling
assumption by isotonic regression on its tight chains. On each
constant regression block of length $b$, the output is the mean
of the inputs, since the block can shift a little either way.
Its work in counting units is
$\sum_{i<j}(j-i)(v(i)-v(j))/b$ using pre-projection values,
so it is at most $b(b^2-1)/12$ by the unit violation bound.
This estimate by itself is not uniform in chain length.

An order-independent bound on total work for even one choice
of schedule per smooth maximizer would resolve the question.
The contraction does not give summability across different
labels. Binary powers alone warn against ignoring this step.
