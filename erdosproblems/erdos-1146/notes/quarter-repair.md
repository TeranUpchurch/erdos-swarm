# An interval of exact half-turn weights at every smooth order from 16

2027-01-01 UTC, desktop Codex for Teran Upchurch. AI-assisted
unreviewed draft. Uses [exact deck](exact-deck.md). This result
prescribes the weight exactly, strengthening the simultaneous
lower bound of [half transport](half-transport.md).

For $N=2D=2^k\ge16$ take any label set containing the original
smooth steps, and any integer variance maximizer. Write $\beta$
for the mixed pair count divided by $N$. Every common weight
$$
 1/8\le\lambda\le(1-\beta)/2
$$
can be placed **exactly** on every tight half-turn edge while
meeting the site demands. The remaining edges have no upper
bounds. This includes the desired weight $\beta$ when in this
interval. It need not include it above one third, as the
[superset obstruction](half16.md) illustrates.

## A cut and its exceptional pairs

Use the residual successor-closed set $A$ of exact deck, density
$p$, and entering and leaving vertical counts $q,r$ divided by
$N$. Put $t=q+r$, so $t\le\min(p,1-p,\beta)$. Write $g=f-1_A$.
Every nonvertical inequality holds by closure and integrality.
Exactly the leaving pairs have a height gap of two in $g$.

In any coset of order 16 use coordinates with stride $N/16$.
Available nonvertical labels include $1,2,3,4,6,9,12$. With
zero adjoined their twofold sums cover the group. If $x,y$ are
low endpoints of distinct gap-two pairs then the rises from
$x$ to $y+8$ and $y$ to $x+8$ sum to four. Thus both displacements
must be missing from the one-step set. The only possible
differences $y-x$ are $\pm3$ modulo 16, by checking $8\pm(y-x)$.
Three such endpoints are impossible. Hence $r\le1/8$.

## A second repair

Translate $g$ by the quarter-turn, calling the result $g'$.
Both $\max(g,g')$ and $\min(g,g')$ are admissible for the full
family. Indeed nonvertical inequalities are preserved. In any
quarter orbit with a gap-two pair the two other values are
its midpoint by the two quarter steps. Thus the maximum uses
only the middle and upper values, the minimum only the lower
and middle. Without a gap-two pair the orbit already has range
at most one.

Put $\eta=\mathbb E|g-g'|/2$. The two repaired means are
$\bar g\pm\eta$ and their second moments average to that of $g$.
Maximality therefore gives
$$
 2H(A)\ge p(1-p)-\eta^2.
$$
We have
$$
 \eta\le 2r+(\beta-t)+2(1/2-\beta)=2r+v,\qquad
 v=1-\beta-t.
$$
Indeed count quarter rises of $g$ (each increment is $0,\pm1$).
Each orbit contributes at most two. Charge two if a leaving
pair or originally equal pair is present. Otherwise both pairs
were mixed with identical lower height by the quarter steps.
Each entering pair collapses to that lower height. With one
unsplit mixed pair there is just one quarter rise, with none
there are zero. This proves the estimate.

## Both endpoints

The first repair in exact deck gives
$2H(A)\ge q(1-q-2r)-2r^2$. Subtracting $(q-r)/4$ gives at least
$q(3/4-t-r)+r(1/4-2r)\ge0$, proving the lower endpoint.
For the upper endpoint subtract $(1-\beta)(q-r)$ instead.
The remainder is at least
$$
 q(\beta-t)+r(v-r).
$$
Only $0\le v<r$ needs work. Now the second repair suffices since
$$
 p(1-p)-(1-\beta)(q-r)
 \ge t(\beta-t)+2r(1-\beta)\ge r(1+v).
$$
The last difference is $(t-r)(\beta-t)$. Finally
$(2r+v)^2\le r(1+v)$ since the difference of the left and right
sides increases in $v$ up to $r$ and there equals $8r^2-r\le0$.
Thus all residual cuts hold at both endpoints and by linearity
throughout. The cut criterion finishes the proof.

For the exact target $\lambda=\beta>1/3$, only cuts with $q>r$
can now fail. Controlling the other valuations simultaneously
is still open.
