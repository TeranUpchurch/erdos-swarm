# Common witnesses against many multiples

2026-12-31, desktop Codex for Teran Upchurch. AI-assisted partial
argument, unreviewed. Uses [edge detection](edge-detection.md)
and its sources, especially Davis's triangles.

First, the [factorial pair](isolated-labels.md) can use a single
companion passing both tests. Whenever $\|y\|\ge1/8$, one of
$\|2y\|,\|3y\|$ is at least $1/8$. Otherwise subtraction gives
$\|y\|<1/4$, impossible by doubling. Take $y=Ds\alpha$ and
choose that step until $\|s\alpha\|\ge1/8$, updating $s$ each time.
The original small distance grows by at least two without wrapping,
so at most $B$ steps suffice. Budget $L+2B$ in the initial tests
since $3^B\le 2^{2B}$. This can lose multiplicity.

## Direct version without the factorial or multiplicity loss

Write $R$ for the range in [isolated labels](isolated-labels.md).
There is an absolute $\eta>0$ such that for
$J=\lfloor\min(R^{3/2},k^\eta)\rfloor$ the original isolated
label conclusion holds, including $\gg k\log k$ distinct witnesses
per frequency and $m\gg R^2/L$ for $1\le L\le cR^2$, with the
additional requirement at every witness of index $a$
$$
 \|qs\alpha_a\|\ge 1/(256J)\qquad(1\le q\le J).
$$
In particular the separation is on the scale of the elementary
pigeonhole upper bound for the smallest distance among these multiples.

### Area accounting

Use the triangles and $A$ of edge detection. The individual estimates
give $\mathbb EA\ll k^2/R^2+k\log(2R)/R$. Also $R=O(k)$ by
binary paths. Except on an event of probability tending to zero,
$R^{7/4}(1+A)=o(k^2)$ by Markov. The total side length of triangles
with noninteger center is $O(1+A)$. For sides at least 32 use the
single predecessor strip $h=1$ in a direction with positive origin
exponent. Its rational phases have distance at least $1/3$ and its
length is comparable to the side. Moving two steps forward in that
direction enters the interior, giving bounded multiplicity. Smaller
sides use the count of triangles. Thus sides below $R^{7/4}$ cover
negligible area, including the at most one integer center if small
(work modulo one). Uncovered area is negligible as well.

Split remaining triangles by side $r$ into those below $k^{1/4}$
and those at least that large. For the first class take $T=R$,
for the second $T=\max(R,k^{1/8})$. In either class $r\ge T^{7/4}$.
For prime $p$ take the predecessor depths
$$
 T^{8/5}\le p^h\le T^{5/3}.
$$
Use that direction if its origin exponent allows the entire range.
Otherwise try the other prime. If neither works the origin coordinates
are $O(\log k)$. There is at most one such exceptional triangle
in each class, since the side dominates $\log T$ and the origins
within the class are $O(\log T)$ apart. Strip multiplicity within
each class and direction is at most one by advancing twice the
maximum depth in the class.

### Counting good sites

In a strip the rational phases run through many periods of a unit
orbit modulo $n=p^h$, of size at least $n/4$. For large $h$ these
are either two residue classes modulo 8 (powers of 3 times a unit
modulo $2^h$) or all units modulo $3^h$. Thus a fraction
$1/3+O(1/n)$ have distance below $1/6$. For each $q\le J<n$,
multiplying the orbit by $q$ projects uniformly onto a translated
multiplicative orbit modulo $n/\gcd(q,n)$. The fraction with
distance below $1/(128J)$ is at most
$8/(128J)+8\gcd(q,n)/n$ by counting grid points. The gcd sum
is at most $J(1+\log_p J)$ by grouping valuations, so a fixed
positive fraction pass every test. The exponentially small phase
error survives multiplication by $J$, allowing the claimed thresholds.

Each usable triangle supplies $\gg r\log T$ good sites. This is
$\gg r^2(\log k)/k$ in either class. Hence we are done unless an
exceptional triangle has side comparable to $k$. A noninteger such
center forces a positive prime edge average as in edge detection
(the relevant prime power is $O(T^{5/3})=o(r)$). Exclude those
events by the individual estimates.

### Integer center

Use the real rotation argument of edge detection with mesh
denominator $Q\gg k^{1/(2C)}$, $Q\le\sqrt k$. Choose
$0<\eta<\min(1/16,1/(10C))$. If $2^k\|\alpha\|\le k^\eta$,
the top edge detects as before. Otherwise use the $\gg\log k$
bands with $1\le Y=2^b\|\alpha\|\le k^\eta$.
For uniform $t$ in $[0,1]$, $Y2^{-t}$ has density at most
$2/(Y\log 2)$ on $[Y/2,Y]$. Distance at least $1/6$ has probability
bounded below uniformly by continuity, positivity and the large
$Y$ limit. More explicitly any interval of length $1/2$ contains
at least $1/6$ good length, so the probability is at least
$1/(12\log 2)$ by partitioning into whole half units.
The excluded distances below $1/(128J)$ after multiplication by
$q$ cost at most $2(qY/2+2)/(64JqY\log 2)$ each, hence together
at most $(1+o(1))/(64\log 2)$. The combined test has
$O(YJ^2)$ interval endpoints, so mesh approximation costs
$O(YJ^2/Q+Q/k)=o(1)$, counting the incomplete block once.
Each band therefore contributes $\gg k$ good sites.

Finally discard the boundary strips and apply the three lines of
tests exactly as in isolated labels. The discarded count is still
bounded by the original detection count on the strips.

### Limitation

For $2^L>16mJ^2$ this excludes any nontrivial relation modulo one
among the selected frequencies with integer coefficients bounded by
$J$, by testing a nonzero coordinate at its witness. But the resulting
$(J+1)^m\le 2^k$ still leaves ample room. Next test whether a common
predecessor strip can separate many coordinates at once by exploiting
the shared orbit of their numerators. [Finite checks](../scripts/check_common_labels.py)
test steering and sample orbit counts only.
