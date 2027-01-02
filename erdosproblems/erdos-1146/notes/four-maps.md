# A uniform saving via four order-preserving maps

2027-01-02 UTC. Desktop Codex for Teran Upchurch. Unreviewed proof draft. This removes the exceptional covariance loss of [tail prices](tail-prices.md). For every smooth order at least 32, keep the floor $1/8$ while reducing all three simultaneous ceilings from $55/288$ by $10^{-11}$, independently of the variance. This is not a variance bound.

## Local maps

Use [price stability](price-stability.md) notation. The list $g=f-1_A$ is admissible on external steps and has range at most two in each four-point block. Apply one of the following maps to all blocks, with the same uniform choice everywhere. All fix constant lists. Indices are modulo four. For nonconstant input write L,H for its minimum and maximum positions, r,s for their sizes.

* Plus outputs the maximum on H and its opposite translate, and one less elsewhere. For range one with at least two maxima use the maximum everywhere.
* Minus negates the result of Plus on the negated input.
* The other two maps fix range-one inputs. For range two mark a low-high pair up when the forward difference of its indices equals one for the first map, and when it does not equal one for the second. Keep certain sites unchanged and set the rest to the midpoint. For one low and one high keep the high for up and the low otherwise. For two of each keep none. If there are more lows, keep all lows when there are three or when they are opposite. For two adjacent lows keep those whose pair with the high is not up. If there are more highs, keep all highs when there are three or when they are opposite. For two adjacent highs keep those whose pair with the low is up.

The [finite checker](check_four_maps.py) tests every list on 0,1,2. Each map commutes with cyclic shifts and integer translations of values, has output range at most one, and is coordinatewise monotone. For monotonicity the tested unit increases suffice: to reach any larger legal vector raise a lowest coordinate still needing an increase. If this would break the range bound, a minimum coordinate must still need an increase, a contradiction. Crucially, the mean of the four output sums is exactly the input sum.

Every external comparison is a cyclic alignment of blocks with target at most source plus one. Thus all four outputs are admissible globally. Call the random output W. It need not be obtained by lowering a subset of f.

## Comparison on the same slices

Write Y for the old random repair $f-1_U$. Both W and Y have expected slice mean equal to that of g on **each** slice. Let Q denote expected within-slice variance averaged over slices. Total variance gives
$$
 \mathbb E\operatorname{Var} W\ \ge\ \operatorname{Var}_{\rm slices}(\bar g)+Q(W),
\qquad
 \mathbb E\operatorname{Var} Y=\operatorname{Var}_{\rm slices}(\bar g)+Q(Y)
 +\mathbb E\operatorname{Var}_{\rm slices}(Z_*/4).
$$
Here bars denote slice means. There is no covariance error even on exceptional slices. The [slack ledger](price-stability.md) and maximality give $Q(W)-Q(Y)\le 2S$.

If $\rho>8192S$, all but at most $91000S$ of the slices have the classified common midpoint patterns from [price equality](price-equality.md). On each such slice the old expected squared distance from that midpoint is the sum over active blocks of $2rs/(32(r+s))$. Indeed the old repair leaves either the highs or the lows at their original extreme and puts the other group at the midpoint. This squared distance bounds its conditional variance from above. The checker computes the following values exactly.

| Lows and highs | Patterns | New conditional variance in expectation | Old upper bound |
|---|---:|---:|---:|
| 6 and 4, or 4 and 6 | 8 | 21/128 | 7/48 |
| 6 and 6 | 2 | 107/512 | 3/16 |

The gain exceeds $1/64$. Elsewhere Y has range at most 31 by the step of size one in slice coordinates. Hence
$$
 2S\ge (1-91000S)/64-961\cdot91000S.
$$
In particular $S>10^{-10}$. In the other case $\rho\le8192S$ already controls the cost of tightening. Since $\rho\le1$, both cases give $S\ge2\cdot10^{-11}\rho$, proving the stated improvement by the same flow cut test. The numerical saving is deliberately conservative.
