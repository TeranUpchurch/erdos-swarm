# Sampling smooth rays without losing low-energy frequencies

2026-12-31, desktop Codex for Teran Upchurch. Uses [full smoothing](full-smoothing.md),
[increment spectrum](increment-spectrum.md) and the Poisson argument of
[limit](limit.md). This gives a variance-weighted dichotomy. The
bounded alternative has not been excluded.

Let $f$ be a centered balanced distance of variance $V\gg R^2$ in a
hypothetical failing sequence. Use the uniform distribution on the
positive smooth triangle and define
$$
 w(t)=|1-\exp(2\pi i t)|^2,\qquad q(\alpha)=\mathbb E_s w(s\alpha).
$$
Sample a nonzero frequency with probability $|\widehat f(\alpha)|^2/V$,
then a label with probability proportional to $w(s\alpha)$.
Write $\rho_k$ for the law of $s\alpha$ on the circle.
Equivalently, integrate the squared increments of the heat averages
from time zero to infinity before normalizing. Indeed the integral
of $\exp(-u q(\alpha))$ is $1/q(\alpha)$. This keeps exactly the
original variance share of every frequency, including those having
small average energy.

## Rescaling the conditional law

For a fixed integer $m$ put
$$
 D_k(m)=\mathbb E_{\alpha}\frac{q(m\alpha)}{q(\alpha)}
       =\int \frac{w(mt)}{w(t)}\,d\rho_k(t),
$$
with the continuous value $m^2$ at zero. The formula for the integral
holds since $w(t)=0$ implies $w(mt)=0$.
For $b=2,3$ and any bounded continuous $\phi$,
$$
 \left|\int \phi(bt)\frac{w(bt)}{w(t)}\,d\rho_k(t)
             -\int\phi(t)\,d\rho_k(t)\right|
 \ll \|\phi\|_\infty/R.
$$
To see this, cancel the denominator against the label weight.
The two unreduced label lists differ in $O(k)$ positions. For
each frequency $q(\alpha)\gg1/k$ by [linear detection](increment-limit.md).
Each exceptional label $s$ costs $O(R/V)$ after averaging
$w(s\alpha)$ in the original frequency law by Parseval, since
the mean square increment is at most $2R$ within the triangle
and at most $2b^2R$ on its dilate. Divide the total by the
$\asymp k^2$ labels, including the factor $O(k)$ for $1/q$.

In any weak limit $\rho$, use continuous tests decreasing to the
indicator of zero. The identity forces $\rho(0)=b^2\rho(0)$ because
the other preimages have zero weight. Thus $\rho$ has no atom at
zero and $\Lambda=\rho/w$ on the punctured circle is invariant off
zero under both maps. In particular $D(m)=\lim D_k(m)$ on this
subsequence exists for every fixed $m$ and equals
$\int w(mt)\,d\Lambda(t)$. Unbounded $D(m)$ would again give a
nonatomic non-Haar invariant probability by the Poisson construction.

## Sparsity and the two orders of limits

At finite order the exact mass of $\rho_k/w$ off zero is
$$
 \mathbb E_\alpha \frac{\Pr_s(s\alpha\ne0)}{q(\alpha)}.
$$
For the possible loss of mass, consider the extended sampling law
on pairs $(\alpha,s)$ with original frequency and uniform label,
weighted by $1/q(\alpha)$, retaining also zero phases. Its total
mass is at least $1/\mathbb E_\alpha q(\alpha)\gg R^2$ by Jensen
and the initial energy estimate. This fact alone says nothing
about the punctured limit. In particular zero phases can be common
for small denominators. The following choice avoids this problem.

## Keeping a fixed fraction away from exact zero phases

Use either the original dyadic group or a ternary window as in
[single place](single-place.md). We can preserve $\gg R^2$
unnormalized spectral mass using only frequencies whose reduced
denominator is at least $2^{k/4}$ in one of these two groups.

If the dyadic frequencies of that size already carry $V/2$ we are
done. Otherwise write $P$ for the largest power of three at most
$2^k/(2R)$. Take the averaged squared Fourier coefficients of
$f(w+i)$ on $0\le i<P$ for a uniform starting point $w$ modulo
$2^k$. A dyadic frequency $\alpha$ contributes its original
squared coefficient times
$$
 \left|P^{-1}\sum_{j=0}^{P-1}
   \exp(2\pi i j(\alpha-\beta))\right|^2
$$
at each ternary frequency $\beta$. These weights sum to one by Parseval.
Every nonzero dyadic frequency of denominator below $2^{k/4}$
has distance at least $2^{-k/2}$ from every ternary frequency of
denominator below $2^{k/4}$ by coprimality. There are at most
$2^{k/4}$ such ternary frequencies since the denominators are nested.
The geometric sum therefore sends at most $O(2^{5k/4}/P^2)=o(1)$
of its mass there. This proves the assertion.

On the ternary window every positive smooth label at most $P$
has mean square increment $O(1)$ averaged over starts. Without
wrap this follows from the marked interval estimate since there
are enough doublings left. With wrap use the same estimate on
both the label and $P$ and subtract the latter increment at
the wrapped endpoint. Discarding frequencies only reduces energy.
The linear detection argument also holds on $P=3^j$: try rows
$2^l3^i$, $0\le l\le\lfloor j/4\rfloor$, with detection threshold
$1/12$. A missed row gives a rational with denominator $2^v$,
$1\le v\le l$, within $1/(4P)$, by unwrapped tripling. The row
$v-1$ then detects through $i=\lfloor j/4\rfloor$.

Now apply the variance sampling argument to the retained frequencies
in the chosen group using its own full triangle. The endpoint proof
still works since retained mass is $\gg R^2$ and the same individual
energy bounds hold. The retained labels have nonzero phase with
probability bounded below uniformly in each retained frequency:
all labels less than $2^{k/4}$ suffice. Hence **even off zero**
the finite masses are $\gg R^2$ by Jensen. They could still
concentrate arbitrarily close to zero as $k$ grows.

The exact criterion for the infinite alternative is
$\sup_M\lim_k M^{-1}\sum_{m=1}^M D_k(m)=\infty$
along the chosen subsequence, by Cesàro averaging as in increment
spectrum. The order of limits is essential.
