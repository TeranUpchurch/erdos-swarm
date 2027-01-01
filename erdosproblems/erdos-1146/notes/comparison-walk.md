# Many equal pairs by iterating comparison walks

2027-01-01 UTC, desktop Codex for Teran Upchurch. AI-assisted
draft, unreviewed. This extends [hole projection](hole-projection.md)
beyond all fixed powers of the exponent. It is a structural
restriction on maximizers, not a uniform bound on their variance.

Let $N=2^k$ with the original smooth labels. Any integer variance
maximizer has at least
$$
 \exp\big(\Omega(\sqrt{k}/\log k)\big)
$$
equal half-turn pairs. In fact this many distinct classes containing
such pairs are already necessary modulo a suitable $2^{O(\sqrt k)}$.

## Parameters

Let $B=2^b\ge8$, $d\ge1$, $m=B^d\mid N/2$, $L=bd+1$, and require
$$
 m\,3^{(L+1)B/4}<N.
$$
Write $h$ for the number of classes modulo $m$ containing an equal
pair. We prove
$$
 h\ \ge\ \frac{7}{64(k+1)^2}\left(\frac B{16L}\right)^d.
$$

Call the classes modulo $m$ leaves. Each leaf free of equal pairs
has a constant lower height by [mixed cosets](mixed-cosets.md).
Within a node modulo $P=B^i$, $0\le i<d$, index its children
modulo $PB$ by residues modulo $B$ in the obvious coordinates
$x=x_0+Pj$. Suppose two children have indices differing by
$1\bmod8$ in the forward direction. In each, all but a fraction
strictly less than $1/(2L)$ of its leaves are certified free of
equal pairs with one common lower height for that child. We
claim the target's common lower height cannot exceed the source's.

## Walk comparison

There are $L+1$ distinct steps
$s_j=P3^{a+jB/4}$, $0\le j\le L$, joining these children, for
a suitable $0\le a<B/4$. Indeed the powers of nine cover all
residues one modulo eight within that exponent range for powers
of three, and $3^{B/4}=1\bmod B$. The size condition ensures
the steps fit. Consider the $2^L>m$ subset sums of
$s_j-s_0$, $1\le j\le L$. They are distinct as integers since
successive positive differences grow by a factor at least nine.
They lie in $[0,N)$ since the sum of all steps is at most
$(9/8)s_L$ and $s_L<m3^{(L+1)B/4}/B$.

Two sums coincide modulo $m$. Their nonzero difference $w$ is
a signed sum of at most $L$ of the differences. Realize each
positive term by walking forward by $s_j$ and back by $s_0$,
and each negative term by the reverse choice. This is a walk
alternating between the two children. It returns to its original
leaf with net translation $w$, nonzero modulo $N$.

Start at a uniformly random leaf of the source. Each visited
leaf is uniform in its corresponding child by translation.
Counting the final leaf only once with the initial one gives at
most $2L$ tests. By the union bound some start visits only
certified leaves. If the target base were higher, every forward
edge on these leaves would preserve the orientation bit on all
lifts by the unit rise bound. Traversing such an edge backwards
preserves the bit too. Hence on the starting leaf the bit is
invariant under $w$, whose subgroup contains the half-turn.
This contradicts the flip within every unequal pair.

## Iteration

Initially discard the $h$ leaves with equal pairs. Process nodes
upwards, maintaining a common lower height on all retained leaves
in each processed node. In each parent discard the rest of any
child already missing at least $1/(2L)$ of its leaves. This costs
a factor at most $2L$ on the discarded count. If at least $B/8$
children are now empty, discard the whole parent, costing at most
another factor eight. Otherwise every residue modulo eight has a
surviving child. Walk comparison around this cycle identifies all
surviving bases, as claimed.

At the root at most $(16L)^d h$ leaves have been discarded.
If any survive, square about the common base plus one half.
Every retained point contributes $1/4$. Every other point
contributes at most $(k+1)^2$ by the binary diameter bound.
The modulo-eight competitor has variance $23/64$. Comparison
proves the asserted inequality, which also holds if none survive.

For example take $B$ the largest power of two at most $\sqrt k$
and $d=\lfloor\sqrt k/(128b)\rfloor$ for large $k$. Then
$L\le\sqrt k/128+1$, the step size condition holds, and
$B/(16L)\ge2$ eventually. This gives the stated growth.
The main loss is charging an entire child for a fraction of order
$1/L$ of discarded leaves. A positive density of holes would
require substantially stronger control.
