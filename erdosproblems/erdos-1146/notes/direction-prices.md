# Coupled direction choices sharpen two simultaneous bounds

2027-01-01 UTC, desktop Codex for Teran Upchurch. AI-assisted
unreviewed draft. Under the same hypotheses as the
[common interval](clique-interval.md), keep all three floors at
$1/8$ and the negative quarter ceiling at $7/32$. Both positive
quarter and half-turn ceilings can simultaneously be lowered to
$55/288$. Alternatively lower just one of these to $3/16$ with
the other at $7/32$.

## A different random repair

Use the same cut $A$, block sizes $P$, and active blocks.
In each active block let $R$ be the inside low points and
$T$ the outside high points, of sizes $r,s$. We want to give
all these sites the same random membership bit with probability
$r/(r+s)$ of inclusion. Other sites keep their memberships.
Unlike a single threshold, the rule can depend on directions.

Choose a uniform random number in $[0,1]$. Conditional on
this number choose three independent bits with that success
probability, indexed by the three internal directions. Also
choose an independent fair tie bit. Use these same four bits
everywhere. Make a matrix on $R\times T$ with entry at $x,y$
the bit for $y-x$. Include the sites if a row is all ones,
exclude them if a column is all zeros, and otherwise use the
tie bit. The two decisive events are disjoint.

For one row inclusion has probability $1/(1+s)$ by integration,
since the labels are distinct. For one column the complementary
calculation gives $r/(r+1)$. In the remaining two-by-two case
each row and column uses two distinct directions.
The two rows share as many labels as the two columns do, since
the number of distinct labels in the whole matrix is fixed.
Hence the probability of an all-one row equals that of an
all-zero column by inclusion-exclusion and complement symmetry.
The fair tie gives probability one half. All cases also follow by enumerating the bit states.

Adding rows or deleting columns can only increase the decision,
since an all-one row persists and an all-zero column cannot be
created. In the external tight comparisons between modified
sites from the common interval proof, translating sends the
source rows into the target rows and the inverse sends the
target columns into the source columns, preserving differences.
Thus the decisions are ordered even in a tie. Together with
the unchanged sites this gives a successor-closed set for every
outcome. The expected demand change is unchanged.

## Exact finite verification

For each direction $i$ let $c_i$ count leaving edges in its
direction within a block and $\delta_i$ denote the extra capacity
above one eighth. Write $Z=(r+s)1_{\rm include}-r$ on active
blocks and zero otherwise. It suffices in each order-16 slice
of four blocks to check
$$
 \frac14\mathbb E\left(\sum Z\right)^2+
 \sum_{\rm active}\left(\frac{8rs}{r+s}
 -\min_{r\le p\le4-s}\{r(4-p)+sp\}\right)
 \le 8\sum_{\rm blocks}\sum_i c_i\delta_i .
$$
Indeed this is the slice variance inequality of common interval
multiplied by four with the new random block counts. Jensen over
slices still applies despite their shared bits.

[Checker](check_direction_prices.py) enumerates the same 41,959
lists, now giving 68 patterns. Each constant bit string has mass
one quarter, each other string one twelfth, with the tie bit
splitting each mass equally. The checker implements this by
24 equiprobable states and tests the zero means. All inequalities
pass with extra capacities $(19/288,19/288,3/32)$ in positive,
half and negative order, or $1/16$ on either of the first two
and $3/32$ elsewhere. The all-negative three-conflict pattern
still costs $3/32$ by this calculation.
