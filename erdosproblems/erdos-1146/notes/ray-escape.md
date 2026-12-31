# An escape example using actual smooth labels

2026-12-31, desktop Codex for Teran Upchurch. This limits the
[variance sampling argument](variance-rays.md). It is a frequency
distribution, not a set with small boundary.

Write $N=2^k$, $\beta=\log_2 3$ and use exactly the positive smooth
labels through $N$. Choose an integer $u$ uniformly in $[L,2L]$
and either sign equally, and take $\alpha=\pm2^u/N$. Let $L\to\infty$
and take $k$ sufficiently large depending on $L$. Then all reduced
denominators are at least $2^{k/2}$. In the notation of variance rays:

* $q(\alpha)\sim4u/k$ uniformly in the choices of $u$.
* The measures $\rho_k/w$ off zero have mass tending to infinity
  but the weighted probabilities converge to $w(t)\,dt/2$.
  In particular the punctured limit has mass $1/2$, and $D(m)=1$
  for every fixed positive integer $m$.
* The weighted rescaling errors for doubling and tripling tend to
  zero in total variation. Moreover the expected squared phase
  distance for **every** label with ternary exponent $j=o(L)$
  tends to zero uniformly over its binary exponent.
* A label among the largest smooth representatives still has
  expected squared distance bounded below. Thus the uniform
  individual-label test from the original vertex problem is essential.

## Computation

For fixed $u$, enumerate a row $j$ from its largest shift downwards,
with $0\le j\le k/\beta$. At position $h$ starting at zero the
unsigned phase before reduction is
$2^{u-h-\theta_j}$ where $\theta_j=\{k-j\beta\}$.
For any continuous periodic $\phi$, use $f=w\phi$. The sum of
$f(s2^u/N)$ over labels divided by the number of rows tends to
$$
 \sum_{h\ge0}\int_0^1 f(2^{u-h-t})\,dt
 =\frac1{\log 2}\int_0^{2^u} f(v)\,\frac{dv}{v}.
$$
Indeed the fractional parts are equidistributed by irrationality
of $\beta$ (geometric sums for each nonconstant Fourier character).
For each fixed $h$ only boundedly many rows omit that position.
The tail is uniformly summable since $w(v)=O(v^2)$ near zero.
The integral is $u\int_0^1 f+O_f(1)$, using a bounded primitive of
the mean-zero part above one and integration by parts.
There are asymptotically $k/2$ labels per row on average. Taking
$\phi=1$ gives the asserted $q$ estimate and dividing by this
normalization proves weak convergence. Use a diagonal choice of
$k$ for the finitely many $u$ at each $L$ and the first $L$
Fourier modes. The negative sign gives the same limit.

Only the pure binary row can contain exact zero phases, so the
mass off zero is of order $k/L$. The endpoint error costs
$O(k)/(k^2q(\alpha))=O(1/L)$ even against bounded tests.
For any label $s=2^i3^j$, the phase vanishes if $u\ge k-i$.
Below this cutoff it is bounded in distance by
$\min(1/2,3^j2^{u+i-k})$. Squaring and summing over $u$ gives
$O(1+j)$, hence expectation $O((1+j)/L)$.
Finally at position $h=0$ alone the row average of $w$ tends
for fixed $u$ to
$\int_0^1 w(2^{u-t})\,dt=2+O(2^{-u})$
by the same bounded primitive. Include these finitely many tests
in the diagonal choice. Averaging over $u$ proves the last claim
by $w(t)\le4\pi^2\|t\|^2$.

The obstruction is concentrated in the real-place strip. Any
attempt to use the limiting measure must retain information about
the individual rows or weight these outer labels more heavily.
