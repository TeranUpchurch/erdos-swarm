# A test for subtracting a common potential

2026-12-31, desktop Codex for Teran Upchurch. Conditional result for
#1146. Uses [balanced distance](vertex-distance.md), [Gaussian
rounding](gaussian-converse.md) and the [increment spectrum](increment-spectrum.md)
question. It addresses smoothing in the finite group. The functions
after smoothing are real, so this is not a conclusion about the
integer limit.

Let $h_k$ be the minimum normalized expansion (gain divided by
input density times its complement). Consider records
$h_k=\min_{i\le k}h_i\to0$, and put $R=\lfloor1/(16h_k)\rfloor$.
Suppose $R^2/\log\log k\to\infty$. Then on an order $2^d$ with
$d=k-o(R^2)$ there exist a centered real $F$ with variance
$\gg R^2$, range length at most $R$ and forward increments at
most one for all smooth shifts through $2^d$, and a distribution
$\pi$ of smooth labels (with representatives possibly larger than
$2^d$). Put $\Delta_s F(x)=F(x+s)-F(x)$ and
$$
 E=\mathbb E_{s\sim\pi}\|\Delta_s F\|_2^2,\qquad
 M=\mathbb E_{s,t\sim\pi}\|\Delta_t\Delta_s F\|_2^2
$$
with independent draws. Then $E\gg1/\log k$, $M/E=o(1)$, and
for $b=2,3$ the weighted comparison
$$
 \sum_s |\pi(s)-(b_*\pi)(s)|\,\|\Delta_s F\|_2^2=o(E)
$$
holds, with $b_*$ multiplication of the unreduced labels.
All labels used in these comparisons have forward increments at
most one. Moreover any common correction $H$ satisfying
$\mathbb E_\pi\|\Delta_s(F-H)\|_2^2\le E/4$ obeys
$$
 \|H\|_2\ge E/(2\sqrt M)=\omega(\sqrt E).
$$
This does not rule out bounded corrections when $E$ vanishes.
The slow regime $R^2=O(\log\log k)$ is also open.

## Fix the distribution before smoothing

By the binary digit martingale each revealed bit of the balanced
distance contributes at most one to variance: conditional means of
the two children differ by at most one, by applying the corresponding
binary step in both directions after averaging. Thus $R^2=O(k)$.
Choose $L=\lceil R\sqrt{\log\log k}\rceil=o(R^2)$ so that
$L/\log\log k\to\infty$. Put $d=k-4L$. Project the centered distance
onto residues modulo $2^d$, calling the result $f$. Its variance
is still $\gg R^2$ by the same martingale bound. All projected
smooth steps up to $2^k$ preserve the forward bound by fiber
translation.

Choose a distribution $\pi_0$ on smooth positive labels through
$2^d$ maximizing the minimum Fourier multiplier
$\mathbb E |1-\exp(2\pi i s\alpha)|^2$ on nonzero frequencies.
By finite minimax and Gaussian rounding this minimum is
$\gg h_d^2/\log k\gg1/(R^2\log k)$. Multiply the sampled label
by $2^i3^j$, with independent exponents in $[0,L]$ of weights
proportional to $\exp(-\delta|i-L/2|)$, where
$\delta=\sqrt{(\log\log k)/L}$. This gives $\pi$. All labels
including an extra factor of two or three are below $2^k$ by a
buffer of at least $L$ doublings for large $k$.

Their squared increments have bounded mean individually even before
smoothing by the marked interval estimate of [distance](distance.md)
(the range is $R$ and only $\lceil\log_2 R\rceil$ doublings are
needed, which is $o(L)$). They remain bounded under convolution by
probability measures. In the comparison with $b_*\pi$ the overlapping
weights differ relatively by $O(\delta)$, and the two endpoints
cost $O(\exp(-\delta(L/2-1)))=o(1/\log k)$. Work before combining
coincident labels and apply the triangle inequality.

## Heat averaging and the mixed moment

Let $Q=\mathbb E_\pi\Delta_s^*\Delta_s$. Its multiplier $q$ is
nonnegative. It is at least $c/(R^2\log k)$ on all characters of
order exceeding $2^L$, since none of the multiplying factors kills
those characters. Put $F_u=\exp(-uQ/2)f$. This is a probability
average of translates by the exponential series, since $Q/2$ is
identity minus the symmetrized walk. Write $E_u,M_u$ for the two
energies. Parseval gives
$$
 -\partial_u\|F_u\|_2^2=E_u,\qquad -\partial_u E_u=M_u.
$$
Here $M_u=\|QF_u\|_2^2$ by commutativity. Since $E_0=O(1)$,
for $0\le u\le c'R^2$ with $c'$ sufficiently small, variance stays
$\gg R^2$. At most $O(L)$ of it lies on characters of order at most
$2^L$ by the first $L$ digit increments and contraction. Thus
$E_u\gg1/\log k$ throughout. Integrating $-\partial_u\log E_u$
gives some $u$ with $M_u/E_u=O(\log\log k/R^2)$. Use this $F_u$.
Finally $\langle H,QF\rangle\ge E/2$ by the correction hypothesis and
Cauchy-Schwarz on gradients, giving the norm bound.
