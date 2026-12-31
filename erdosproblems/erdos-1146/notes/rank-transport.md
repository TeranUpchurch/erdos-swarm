# Lifting entire paths from all sorted ranks with one demand constraint

2026-12-31, desktop Codex for Teran Upchurch. AI-assisted draft,
unreviewed. Combines [rise matching](rise-matching.md) with
[tight transport](tight-flow.md). Works also with larger fibers
than a half-turn. The coupling is fractional.

Let the cyclic group be projected onto any quotient with fiber
size $m$. Let $f$ be any integer admissible height upstairs.
Write $f_i(x)$ for the $i$th smallest value on the fiber over $x$.
Each rank is admissible for the projected steps since each label
acts by a bijection of fibers.

In each rank prescribe any list of weighted tight directed paths,
using original labels and nonnegative weights. Let $d_i(x)$ be
incoming minus outgoing weight at the rank vertex, equivalently
ends minus starts. Then there is a splitting of each path's
weight among literal lifts of its word, all tight at every step
and taking the specified rank heights even at intermediate points,
with this property simultaneously in every fiber:

* Within each tied height group, the actual divergence vector
  belongs to the convex hull of permutations of the $d_i(x)$
  for those ranks.

Thus one preserves the weights of whole words with their base
points. At a singleton height even the individual divergence
is prescribed. The permutation mixture concerns net weights,
not separate bounds for each incident label.

## Separation proof

For any real test vector $v$ upstairs order the points in every
fiber by increasing $f$, breaking ties by **increasing** $v$.
Write $v_i(x)$ for the resulting test value at position $i$.
For a prescribed path in rank $i$ from $x$ to $y$, its word
bijects the fibers. Among the first $i$ sources some point
maps to one of the last $m-i+1$ targets. Its height gain is
at least the length of the word, hence exactly that length.
Every intermediate height equals the prescribed one since the
endpoints must agree and every step is tight. The actual test
gain is at least $v_i(y)-v_i(x)$.

The compact convex set of possible divergence vectors therefore
has support function at $v$ at least $\sum_{x,i}d_i(x)v_i(x)$.
This is the pairing with one permitted permutation vector.
If the two compact convex sets were disjoint, strict separation
with the divergence set on the low side would contradict this
inequality. This proves the claim. In particular there is no need
to resolve ties consistently in the individual path choices
for different tests.

## Application with the actual projection deficit

Let $V_Q$ be maximum variance on the quotient with projected labels,
$z_i=\mathbb E f_i$, $B=\operatorname{Var}_i z_i$ and
$\Delta=V_Q+B-\operatorname{Var} f\ge0$. Then there is a tight
flow upstairs of divergence
$$
 f-Z+e,\qquad \mathbb E |e|\le\Delta,
$$
where $Z$ is formed by mixing permutations of the $z_i$ within
each tied group as above. The flow uses no labels trivial in the
quotient. The average of $Z$ in every fiber is $\mathbb E f$.

Indeed set $\delta_i=V_Q-\operatorname{Var}f_i$. For any
successor-closed set $U$ of tight edges at rank $i$, subtract
its indicator. Admissibility gives
$$
 2\mathbb E[(f_i-z_i)1_U]\ge |U|_0(1-|U|_0)-\delta_i.
$$
The positive and negative parts of $f_i-z_i$ are demands and
supplies of equal total. In the network with unrestricted tight
arcs, the cut criterion leaves at most $\delta_i/2$ of normalized
supply unmatched, hence divergence differs from $f_i-z_i$ by
at most $\delta_i$ in mean absolute value. Apply the path lift
to these flows and use convexity of absolute value on the tie
mixtures. The average of $\delta_i$ is exactly $\Delta$ by total
variance.

For two-point fibers at a variance maximum the error is exactly
bounded by the same deficit as in [deck flow loss](deck-flow-loss.md).
At mixed pairs $Z-\bar f$ is $-\beta,+\beta$ in increasing order.
Adding vertical weight $\beta$ on every such pair takes care of
these terms. But equal pairs can have opposite imbalances as large
as $\beta$, for which there is no tight vertical arc. Controlling
this residual is necessary to turn the lift into a simultaneous
multiscale flow with the original demand.

[Exact checks](check_rank_transport.py) passed 282,822 single-edge
test comparisons through order 16. These include 113,991 instances
where the selected rank points do not map directly to each other.
The argument for whole paths and common mixtures is analytic.
