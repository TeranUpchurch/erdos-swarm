# A nonzero limit for integer increments under doubling and tripling

2026-12-31, desktop Codex for Teran Upchurch. New direction for
#1146. Motivated by the frequency normalization in [limit](limit.md)
and using [balanced distance](vertex-distance.md) and the marked
interval proof in [distance](distance.md). The limit alone does
not imply a contradiction.

Suppose uniform expansion fails. There is then a measure on integer
sequences $g=(g_i)_{i\in\mathbb Z}$ off the identically zero sequence,
finite on each event $g_i\ne0$, with these properties:

* It is shift invariant. Grouping consecutive increments into pairs
  or triples and summing preserves the measure on nonzero sequences.
  Output identically zero is discarded.
* Every interval sum of length $2^i3^j$ is at most one.
* $\int(g_0)_+=\int(g_0)_-=1$. Moreover
  $\int (g_0)_-1_{(g_0)_->4l}\le2^{1-l}$ for integers $l\ge1$.

The measure could be finite. These conditions also occur for unrelated
bounded potentials, so identifying what survives from large variance
is essential.

## Uniform detection with a linear count

Write $N=2^k$ and list positive smooth $s\le N$ without repetition.
For each nonzero frequency $\alpha\in N^{-1}\mathbb Z/\mathbb Z$,
at least a constant times $k$ labels satisfy $\|s\alpha\|\ge1/8$.
Indeed test each row $3^j2^i$ with $0\le j\le\lfloor k/4\rfloor$
through its last allowed $i=I$. If each row detects, we are done.
Otherwise the successive centered residues on a missed row double
without wrapping. Hence
$\|3^j\alpha\|<2^{-I}/8\le 3^j/(4N)$.
So $\alpha$ differs from a reduced $m/3^v$ by less than $1/(4N)$,
with $1\le v\le j$ since the frequency is nonzero on the dyadic grid.
On row $v-1$ the rational contributes distance $1/3$ for every $i$.
For $0\le i\le\lfloor k/4\rfloor$ those labels are at most $N/2$
for sufficiently large $k$, so the distance remains above $1/8$.

## Normalization

Use the integer balanced distances $0\le f\le R$ of variance
$\gg R^2$, $R\to\infty$, with each smooth forward increment at most
one. For uniform $w$ write $D_s=f(w+s)-f(w)$ and
$B=\sum_s\mathbb E(D_s)_+$. Parseval and the preceding count give
$$
 2RB\ge\sum_s\mathbb E D_s^2\gg k\operatorname{Var} f,\qquad B\gg kR.
$$
Here the first inequality uses zero mean for each increment.
Take the sum over labels of the laws of
$g_i=f(w+(i+1)s)-f(w+is)$ divided by $B$, discarding zero sequences.
Both first moments are one. On cylinder events requiring a nonzero
entry in a fixed finite window, the change under multiplying labels
by two or three costs $O(k/B)=o(1)$ because the symmetric difference
of the lists has size $O(k)$. The same error bound with a constant
depending on the interval length handles each fixed smooth upper
bound: only labels exceeding $N$ divided by that length are lost.

For fixed $l$, labels with $2^ls>N$ contribute $O(lk/B)$ to the
normalized negative first moment, since it equals the positive
first moment per label and each is at most one. On remaining labels
the marked interval proof gives
$$
 \mathbb E[(D_s)_-1_{(D_s)_->4l}]\le
 2^{1-l}\mathbb E(D_{2^ls})_-.
$$
Indeed in a length $2^l$ interval each gap between marks rises by
at most $l$ by binary decomposition. If there are marks their total
drop dominates twice the sum of all possible rises. Sum over labels
using injectivity of multiplication. This proves uniform integrability
along the sequence in the sense of a vanishing limiting tail.

## Passing to the limit

Restrict to the event that some coordinate in $[-m,m]$ is nonzero.
Its mass is at most $2(2m+1)$ and all coordinate first absolute
moments are bounded by two. This gives tightness in the countable
product of discrete spaces by choosing summable coordinate tail
bounds. Extract weak limits simultaneously for integer $m\ge0$.
The restrictions are consistent since the events are clopen.
Their increasing union gives the measure off zero. For cylinders
excluding a zero window their inverse images under grouping also
exclude a zero window, so the comparison passes to the limit.
The positive mass at $g_0=1$ is preserved and the tail estimate
allows passage of the negative first moment. No convergence of the
total masses on the punctured space is asserted.
