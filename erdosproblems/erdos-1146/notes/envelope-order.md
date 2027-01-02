# Simultaneous contraction of maximum violations

2027-01-02 UTC, desktop Codex for Teran Upchurch. AI-assisted
draft, unreviewed. Extends [one pass](one-pass.md).

## A single cost per site

Use any finite family of displacements $d$, each with its own
valid bound $j_d$ on $f(x+d)-f(x)$. Call the displacement
available at $x$ when that bound is attained. Include the zero
displacement with bound zero. For arbitrary fixed real scores
$c_d$ put
$$
 M(v,x)=\max_{d\ {\rm available\ at}\ x}
         \{v(x)-v(x+d)+c_d\}.
$$
If $z$ is the least squares projection onto the order imposed
by any subset of tight labels, then for every convex nondecreasing
$\phi$,
$$
 \sum_x\phi(M(z,x))\le\sum_x\phi(M(v,x)).
$$
In particular the largest positive violation at each site,
taken across all the labels at once, has contracting positive
part moments. No factor for the number of labels occurs.

Choose one fixed priority order to break ties at $z$. Let
$a(x)$ be a nonnegative nondecreasing subgradient selection
evaluated at $M(z,x)$. Send that amount along the winning
displacement and denote the resulting incoming amount by $b$.
For any imposed tight edge $x\to y$ on which $z$ is flat,
every candidate at $y$ exists at $x$ by commuting steps,
and the target at $x$ has projected value at most its counterpart
at $y$. So $a(x)\ge a(y)$.

Also $b(x)\le b(y)$. Indeed if $d$ wins at $x-d$ and targets
$x$, the step from $x-d$ to $y-d$ must be tight and $d$ is
available at $y-d$. Its score increases by $z(y-d)-z(x-d)$.
Each competitor at $y-d$ existed at $x-d$ and its score
increases by at most this same amount. Thus the winner persists
including priority ties. Its weight cannot decrease. The
translated sources are distinct, proving the incoming comparison.

Consequently $z-\epsilon a$ and $z+\epsilon b$ separately
respect the imposed order for small positive $\epsilon$.
Projection optimality implies
$\langle a-b,z-v\rangle\le0$. Since $a-b$ is a subgradient
of the displayed sum at $z$, the result follows.

Reversing all edges and negating the three vectors gives the
corresponding statement for maximum drops on edges entering each
site. It does not change drops to rises on the original directed
edges. In particular no monotonicity of optimal congestion prices
is inferred.

## One budget for an adaptive schedule

At each stage in [one pass](one-pass.md) choose an arbitrary
remaining family of tight labels, with zero retained and all
scores zero. Allow only deletion at later stages. At the projected
output of stage $i$ form the winner counts $a_i,b_i$ above with
$\phi(t)=t$, choosing zero first in ties. If the input and
output are $v_{i-1},v_i$, then the two nonnegative quantities
$$
 \langle a_i,v_{i-1}-v_i\rangle,\qquad
 \langle b_i,v_i-v_{i-1}\rangle
$$
in normalized units sum over all stages to at most one when
starting from $-h$. Indeed their sum is at most the envelope
loss at that stage by the supporting inequality. Deleting
candidates can only decrease the next envelope. The initial
maximum is at most one and all envelopes are nonnegative.

For a projected matching these quantities together charge each
averaged edge $x\to y$ of weight $w$ the amount
$w[a_i(x)-a_i(y)+b_i(y)-b_i(x)]$ before normalization.
Uncharged edges therefore require both tail activity and
incoming winner counts to agree. A uniform bound on work
hidden in such equalities is still needed.
