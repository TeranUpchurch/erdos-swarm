# Equality is impossible at every fixed smooth order from 32 onward

2027-01-02 UTC, desktop Codex for Teran Upchurch. AI-assisted
unreviewed argument. For the original smooth steps one can keep
the floors in [order-32 prices](prices32.md) and lower the ceiling
$55/288$ by $1/(288 N^2)$. The explicit saving is small. The new
restriction is on the geometry required at near equality.

## Local equality cases

Consider a cut with at least one leaving internal edge. If the
cut inequality is tight, equality must hold in every estimate in
[direction prices](direction-prices.md) and its order-32 version.

* The count $P$ in each four-point block is the same by the
  dropped variance. It lies between one and three since there
  is a departure. On inactive blocks equality requires every
  outside-to-inside pair tight. Thus $g=f-1_A$ is constant there.
* In Jensen's step the sum of the eight deviations $Z$ is the
  same on every order-32 slice for each outcome of positive
  probability. All bits zero gives minus the number of low
  endpoints of gap-two pairs. All bits one gives the number
  of high endpoints. Thus both counts are globally fixed,
  and no slice is inactive.
* The [checker](check_price_equality.py) retains the actual
  endpoints in all nonempty equality patterns, up to translation.
  Ten configurations remain. Four have six lows and four highs,
  four have four lows and six highs, and two have six of each.
  In every case the set of lows is changed by the half-turn.
  The checker also records the allowed minimizing values of $P$.

In a slice write $g(x)=a_{x\bmod 8}+h(x)$, where $h$ is minus
one on the lows, plus one on the highs, and zero elsewhere.
This holds since inactive blocks are flat and each active block
has gap two. Each external step $x\to y$ bounds the rise of $a$
by $1+h(x)-h(y)$. The checker takes all shortest path bounds on
these eight variables. All are zero in each of the ten cases.
Consequently each slice has just one midpoint $a$.

## Eliminating different midpoints

Index the slices by residues modulo $M=N/32$. A step $s$ gives
a bijection between its starting and target slices. Their
midpoints can rise by at most one, by applying the forward
bound at a low point. In case of a rise, every low maps to a
low, hence the low sets map onto each other by equal cardinality.
Only external steps are used here.

Induct on dyadic cosets of slice indices, starting at individual
slices. If the two children of a coset of stride $t<M$ have
distinct constant midpoints, the steps $t,3t$ from the lower
child to the higher both map its union of lows onto the higher
child's union. Both steps are available and external. The
higher union is then invariant under $2t$, hence under $N/2$,
contrary to the finite check. This proves global constancy.

Finally, on each active block all lows are inside and highs
outside, so $f$ takes only the midpoint and one above. The same
holds on inactive blocks. This contradicts the variance $23/64$
competitor of [hole projection](hole-projection.md).

Thus every cut with a leaving edge has positive slack. In
counting units the slack is a multiple of $1/(288N)$ since
the demands have denominator dividing $N$. At most $N$ edges
leave, by the four-site rectangle bound. This proves the saving
by the same capacitated cut criterion. A scale-independent
improvement would require stability of the midpoint argument
when a small fraction of slices are exceptional.
