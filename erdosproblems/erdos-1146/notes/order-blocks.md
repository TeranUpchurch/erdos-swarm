# Isolated whole blocks along ternary orbits

2026-12-31, desktop Codex for Teran Upchurch. AI-assisted draft,
unreviewed. Uses [Davis's expansion bound](https://itsdavis.com/solved-conjectures/results/erdos-1146-expansion/subspace/)
as an input, the [progression argument](strip-bound.md), and
[projection onto small orders](product-union.md).

Suppose expansion fails. Use the balanced distance, range $R$,
variance law $\nu$ and group order $2^k$ of [common labels](common-labels.md).
Fix any $A>0$, $0<\delta<1$, and put $B=\lceil R^A\rceil$.
There are $m\ge R^{2-\delta}$ frequencies from the support,
$\alpha_a=u_a/2^{d_a}$ with $u_a$ odd and increasing orders,
$10B<d_a\le k-10B$. Consecutive exponents differ by more than $B$.
Write $\beta=\log_2 3$.

For each $a$ partition the nonnegative ternary exponents into
consecutive blocks $[j_0,j_0+B)$ starting at multiples of $B$.
Use all blocks with $\beta j_0\le k-d_a-6B$.
In a proportion $1-o(1)$ of these blocks, simultaneously for
$1\le h\le B$, $j_0\le j<j_0+B$, the smooth label
$s=2^{d_a-h}3^j$ satisfies
$$
 s\alpha_a=u_a3^j/2^h,\quad
 s\alpha_z=0\bmod 1\ (z<a),\quad
 \|s\alpha_z\|<2^{-3B}\ (z>a).
$$
The first block can always be required good. The exceptional
proportion is uniform over retained indices. In each good block
at depth $3\le h\le\lfloor\log_2 B\rfloor+2$, the diagonal phases
modulo one include every residue over $2^h$ with numerator congruent
to $u_a$ or $3u_a$ modulo eight. This follows from the period
$2^{h-2}$ by successive squaring. Thus every point of the circle
is reached to $O(1/B)$ accuracy with exponentially small cross error.
This is different from counting witnesses separately for each target.

## A single short progression controls an entire block

Davis gives $h_D^{-1}=D^{o(1)}$ up to absolute constants as $D$
grows, hence $R=k^{o(1)}$. Here and below exponents $o(1)$ in
bounds in terms of $R$ may depend on fixed $A$. By projection
and restriction to fibers as in product union, the mass of orders
$d\le10B$ or $d>k-10B$ is $O(R^{-2}h_{10B}^{-2})=R^{-2+o(1)}$.

For a fixed retained order $d$ and eligible block let
$t=2^{d-B}3^{j_0}$ and $M=2^{6B}$. Then $tM\le 2^k$ and
$tM\le2^{k-B}$. The marked drop estimate gives
$\mathbb E_w|f(w+tM)-f(w)|^2=O(1+R2^{-B})=O(1)$.
On the cyclic progression $g(i)=f(w+ti)$ of length $M$, every
incoming smooth increment through $M$ is at most
$1+|f(w+ti+tM)-f(w+ti)|$ by accounting for a possible wrap.
Apply the [incoming gradient estimate](vertex-distance.md) and
average in $w$. Orthogonality then gives
$$
 \operatorname{Var}(f)\int(1-|D_M(t\alpha)|^2)\,d\nu
 =\mathbb E_w\operatorname{Var}_i g\ll h_{6B}^{-2},
 \qquad D_M(x)=M^{-1}\sum_{l=0}^{M-1}\exp(2\pi i l x)
$$
Since $|D_M|\le1/2$ at distances at least $1/M$,
the probability of failure of $\|t\alpha\|<2^{-6B}$ is
$R^{-2+o(1)}$ or smaller. On success every label in the block
works since $s/t\le 2^B3^B<2^{3B}$. In particular this controls
even all integer multiples of $t$ below $2^{3B}$ at once.

## Selection

Sample $\lceil 2R^{2-\delta}\rceil$ independent frequencies.
Discard extreme orders. For each eligible sampled index condition
only on its own value and test all other original draws. The union
bound gives failure probability at most $R^{-\delta+o(1)}$ per block.
Discard indices failing the first block or with failure fraction
above $R^{-\delta/2}$. By Markov the expected fraction discarded
in total is $o(1)$. Some sample retains the required number.
For an index of order exponent $d$, another exponent in $[d,d+B]$
would have nonzero initial $t$ phase of denominator at most $2^{2B}$,
impossible. Sorting gives the claim and exact vanishing below the
diagonal. [Finite checks](../scripts/check_order_blocks.py) cover
the arithmetic on synthetic separated frequencies only.

## Where this stops

The off-diagonal tests are strong locally. For instance they force
simultaneous near-integrality across blocks longer than any fixed
power of the range, by choosing that power in advance. But the few
bad blocks can interrupt exact multiplication of centered residues
by three. The available length $k$ can dwarf all these polynomial
scales. Next bound the cost of repeated interruptions by tracking
the *same* higher-order numerator at the different selected depths,
where all lower rows are its exact reductions.
