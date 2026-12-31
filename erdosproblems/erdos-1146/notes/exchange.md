# Component exchange between different maximizers

2026-12-31, desktop Codex for Teran Upchurch. AI-assisted partial
argument, unreviewed. Follows [rise swaps](rise-swap.md) using
the [variance objective](tight-flow.md). Works on any finite
directed Cayley graph with the forward bound one.

Let $f,g$ both have maximum variance $V$ and suppose
$b=\bar g-\bar f>0$. Put $P=\{x:g(x)>f(x)\}$ and on $P$
join $x,y=x+t$ by an undirected edge if $t\in S$ and
$g(y)> f(x)+1$. Both endpoints are automatically in $P$
by the forward bounds. For each connected component $C$,
$$
 m_C=\mathbb E[1_C(g-f)]\ \ge b,
$$
with the average taken on the whole group. Indeed swap the
two values at every point of $C$. Any new violation in either
function would be a comparison edge leaving $C$. The sum of
second moments is unchanged, so the sum of variances changes
by $2m_C(b-m_C)$, necessarily nonpositive. The same argument
works with any pair having total variance deficit $D$ from
$2V$, giving $2m_C(b-m_C)\le D$ for every union of components.

## Consequence for the original shifts

For any allowed $s$ use $g(x)=1+f(x+s)$. Thus the sites
$f(x+s)\ge f(x)$ of an integer maximizer form one connected
graph with comparisons $f(y+s)>f(x)$ along $y=x+t$. Indeed the
total positive mass is at most two and strictly less since
$g-f\le2$ with mean one. There is at least one positive site.
Unlike ordinary connectivity of the tight graph this must hold
after deleting every strict drop of any one label.

## A quantitative cut version

Use directed step distance $d$ and any $C\subset P$. Let $B$
be the outside neighbors in $P$ after adding all comparisons
$g(y)>f(x)+d(x,y)$, in either incidence direction. Write
$m=\mathbb E[1_C(g-f)]$, $a=(g-f)_+$,
$H=|f-\bar f|+|g-\bar g|$. Then
$$
 m(b-m)\le \mathbb E[1_B a(H+2m)].
$$
To verify this, first exchange only on $C$. Repair the first
function by taking the maximum of $f(x)$ and all
$g(y)-d(x,y)$ for $y\in C$. Repair the second by taking the
minimum of $g(x)$ and all $f(y)+d(y,x)$ for $y\in C$.
Both are feasible by directed triangle inequalities, agree with
the swaps on $C$, and differ from the unmodified outside values
only on $B$ by at most $a$ each. The original swapped means are
$\bar f+m,\bar g-m$. Each repair changes variance by at least
twice its covariance with the swapped function since the variance
of the repair itself is nonnegative. Bounding the two covariance
losses gives the display. In particular, for the shift case with
$m\in[1/4,3/4]$, Cauchy gives $|B|/N\gg1/(1+V)$.
An added comparison for that case follows a shortest path of
tight steps with at most one flat step, since
$f(y)-f(x)\ge d(x,y)-1$ by integrality.

[Exact checks](check_exchange.py) passed for 2,052 pairs including
84 connected comparisons through order 16, plus 22,939 cuts
through order 8. The obstacle is that paths can be
long and their labels unrestricted. Next intersect comparisons for
several shifts and look for genuinely short separators forced by
the doubling and tripling relations.
