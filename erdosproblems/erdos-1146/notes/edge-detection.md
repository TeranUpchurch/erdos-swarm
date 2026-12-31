# Three edge tests and a count inside the smooth triangle

2026-12-31, desktop Codex for Teran Upchurch. Uses
[Davis's digit triangles](https://itsdavis.com/solved-conjectures/results/erdos-1146-expansion/subspace/),
the normalization of [corners](corners.md), and only the irrationality
estimate near the beginning of [band](band.md). This concerns the
escape question in [variance rays](variance-rays.md), not uniform expansion.

Let $N=2^k$, $\beta=\log_2 3$ and $w(t)=|1-\exp(2\pi i t)|^2$.
For every nonzero dyadic frequency $\alpha$ of order dividing $N$,
at least one of the following holds with absolute constants for
large $k$:

* The sum of $w(s\alpha)$ over the full positive smooth triangle is
  $\gg k\log k$.
* Its average on at least one edge is $\gg1$. The edges are pure
  powers of two, pure powers of three, and the largest member in
  each ternary row ($N/2<s\le N$).

## Large triangles far from the axes

Write $A$ for the full sum. Assume $A\le c k\log k$ for a small
constant $c$. In coordinates $(i,\beta j)$ use closed triangles
$$
 x\ge u,\qquad y\ge\beta v,\qquad x+y\le R,
 \qquad R=\min(k,-\log_2(4|\alpha-m/(2^u3^v)|))
$$
for reduced rationals, taking $R=k$ at equality and retaining positive
side $r=R-u-\beta v$. Interiors are disjoint: at the coordinatewise
maximum of two origins in an overlap, both rationals after scaling
are integers within $1/4$ of the scaled frequency. A grid point with
distance below $1/48$ covers its upper right unit-by-$\beta$ cell
up to the domain boundary via the nearest rational. Thus uncovered
area is $O(A)$. The number of triangles is $O(1+A)$ by stepping
back from each nonzero corner by one prime dividing the denominator:
the predecessor has distance at least $1/4$ and is used at most twice.
Consequently sides below $\sqrt[4]k$ contribute $o(k^2)$ area.

Put $H=\lfloor(\log_2 k)/32\rfloor$. For each remaining triangle
with $u\ge H$, test
$$
 i=u-h,\quad 1\le h\le H,\qquad
 j=v+l,\quad r/4\le\beta l\le r/2.
$$
These are permitted labels and the phase differs from $m3^l/2^h$
by at most $2^{-r/2}/4$. For each $h$ a fixed fraction of the
consecutive exponents give distance at least $1/16$ for the rational:
for $h\ge3$ the orbit has $2^{h-2}$ distinct odd residues per period
by successive squaring, and at most $2^{h-4}+2$ odd residues within
that distance of zero. Small $h$ follow directly. There are many
whole periods since $2^H=o(r)$. These strips are disjoint between
triangles: if a site is shared, moving it right by $2H$ enters
both interiors.

For $\beta v\ge\beta H$ use $j=v-h$ and $i=u+l$ with
$r/4\le l\le r/2$. The same proof uses $m2^l/3^h$, with period
$2\cdot3^{h-1}$ by factoring successive cubes of $4$ (each cubing
adds one to the 3-adic valuation of the difference from one).
These residues run through all units, and $3^H=o(r)$.
Moving upwards by $2\beta H$ proves disjointness within this family.
The two families together have multiplicity at most two. Therefore
the sum of sides of all these triangles is $O(A/H)$.
Their area is $O(kA/H)$, below $k^2/4$ if $c$ is sufficiently small.

There must be a remaining triangle with $u,v<H$ and $r\ge k^{1/4}$.
There is at most one: the maximum of two such origins would be
strictly below both upper sides, allowing an interior intersection.
Hence that triangle has side $\gg k$.

## Testing the surviving rational

If $u>0$, on the pure ternary edge use $j=v+l$ with
$0\le\beta l\le r/2$. The rational phases $m3^l/2^u$ give a fixed
positive average by the same periods, and the error is negligible.
If $v>0$ use the pure binary edge in the same way. Thus only an
integer center remains, with $D=\|\alpha\|>0$ and
$R_0=\log_2(1/D)\gg k$.

For any integer $b$ between $\lceil R_0\rceil$ and $k$ with
$Y=2^bD\le k^\delta$ for a sufficiently small absolute $\delta$,
the labels in $(2^{b-1},2^b]$ give a sum $\gg k$.
Indeed their phases up to sign are $Y2^{-\{b-j\beta\}}$ for
$0\le j\le b/\beta$. By the [irrationality bound](band.md)
$\|q\beta\|\gg q^{-C}$, a reduced Dirichlet approximant $p/q$
with $q\le\sqrt k$ and $|q\beta-p|\le2/\sqrt k$ has
$q\gg k^{1/(2C)}$. On each block of $q$ consecutive indices the
rotation differs from a translated uniform mesh by at most $2/\sqrt k$
on the circle. The average of $w(Y2^{-t})$ thus differs from its
integral over $[0,1]$ by $O(Y/q+q/k)$ including a possible jump at
the endpoint and the incomplete final block. Choose $\delta<1/(2C)$.
The integral is bounded below for $Y\ge1$ by continuity and the
positive limit 2 at infinity (integration by parts).

If $2^kD\le k^\delta$ this gives the top edge. Otherwise there are
$\gg\log k$ disjoint such bands, contradicting the assumed bound
with sufficiently small $c$. This proves the dichotomy.

## Consequence for the unweighted error

In the original dyadic variance sampling law from balanced distance,
each label has expected $w(s\alpha)=O(1/R_f)$ where $R_f$ is the
range parameter tending to infinity. Thus the probability of the
edge alternative is $O(1/R_f)$. Since $q(\alpha)\gg1/k$ always by
[linear detection](increment-limit.md) and $q(\alpha)\gg(\log k)/k$
outside the edge alternative, we obtain
$$
 \mathbb E_\alpha[1/(kq(\alpha))]\ll R_f^{-1}+1/\log k.
$$
Consequently even the extended measures retaining zero phases in
[variance rays](variance-rays.md) have total variation error tending
to zero under doubling and tripling. Indeed the normalized label
lists change in $O(1/k)$ total variation before weighting by $1/q$.
This controls bounded tests uniformly, not the diverging total mass.
It does not by itself exclude escape into arbitrarily small arcs.
