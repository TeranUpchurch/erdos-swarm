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

## Even a large interior count and small unweighted error can coexist

The example above already has unweighted rescaling error $O(1/L)$:
changing the label list costs $O(1/k)$ before division by $q$.
One can also force the full sum to exceed the $k\log k$ threshold
of [edge detection](edge-detection.md) by an unbounded factor.

Here is an elementary variant. Let $L=\lfloor\sqrt k\rfloor$ and
choose the **odd** integer $a$ uniformly in $[2^L,2^{L+1})$.
Use $\alpha=a/2^k$ and its reflection. For most choices,
$q(\alpha)\sim4L/k$ and the variance-weighted laws converge weakly
to $w(t)\,dt/2$. In this statement convergence for random $a$ means
convergence in probability on each fixed Fourier test. We may fix
a deterministic sequence by diagonal selection.

Indeed fix a nonzero integer $m$. In each row with at least $L+1$
positions consider the average of
$\exp(2\pi i m a 2^{-h-\theta_j})$ over
$H_m\le h\le L$ with $2^{H_m}>8|m|$.
For distinct indices $h<h'$ the absolute expectation of their
cross term is $O_m(2^{h-L})$: sum a geometric progression of length
$2^{L-1}$ with ratio of angle in turns
$2m(2^{-h}-2^{-h'})2^{-\theta_j}$, of absolute value between
$|m|2^{-h-1}$ and $1/4$. Consequently the expected squared
modulus of this row average is $O_m(1/L)$, since
$\sum_{h\le L}(L-h)2^{h-L}=O(1)$.
The bound is uniform in the row, so averaging rows costs no
independence assumption by Jensen. The omitted first positions
are negligible. Only $O(L)$ rows are short and their total is
$O(L^2)=o(kL)$. In the test weighted by $w$, positions $h>L$
cost $O(1)$ per row by geometric decay. Applying these calculations
to the finitely many modes in each $w(t)\exp(2\pi i m t)$ proves
the assertion, including the normalization by testing with $w$.

The same argument gives mean $w$ tending to 2 on the pure binary
row restricted to $0\le h\le L$. Thus this variant fails the
individual-label requirement too. Its unweighted rescaling error
is $O(1/L)$, whereas its mass off zero grows like $k/(4L)$:
the only zero phase is the label $2^k$. In fact the first $L+1$
positions per long row have asymptotically uniform phases before
weighting and contain asymptotically all the weighted mass.
This is why increasing just the total count cannot repair the
exchange of limits.
