# Fully mixed cosets force a constant lower height

2027-01-01 UTC, desktop Codex for Teran Upchurch. AI-assisted
argument, unreviewed. Complements [repaired cuts](repaired-loss.md).

Let $N=2D$ be a power of two. Assume the half-turn and the steps
$s,3s$ for every power of two $s<D$ are available. The smooth
labels have this property. Write $g(x)=\min(f(x),f(x+D))$.
On any coset of a subgroup of order at least two consisting entirely
of unequal pairs, $g$ is constant. No maximization is needed.

In fact write $b(x)=f(x)-g(x)$ there. These bits satisfy
$b(x+D)=1-b(x)$. On pair indices draw an arc from $x$ to $x+t$
when the bits differ under that step. The condition is independent
of lift. Then $g(x+t)\le g(x)$ by starting at the low lift.

This graph is strongly connected within each such coset using
only internal steps. Induct up from single pairs. For a coset with
stride $s<D$, its two children have stride $2s$ and are strongly
connected by induction. If one child had no arc into the other,
every $x$ there would satisfy $b(x+s)=b(x)=b(x+3s)$.
Thus on the other child the bit would be invariant under $2s$,
hence under $D$, impossible. Both directions exist. This proves
the assertion. As a check, forward and reverse reachability from
zero covered every pair for all 278 orientations at orders
2, 4, 8 and 16 using only the stated steps.

In particular when $\beta=1/2$, the heights are two consecutive
values with equal multiplicity. Sending one half along each vertical
rise and zero elsewhere solves the **joint** site and height demands
including edge caps. Both sorted children are constant so every
lower valuation budget is zero. This covers even positive projection
deficit.

With holes (equal pairs), contract maximal wholly mixed cosets.
Each becomes a single lower height, and arcs across them give
one-sided comparisons. The proof loses connectivity if an entire
direction of bit changes is hidden at holes. Next quantify that loss
for a cut separating two different heights.
