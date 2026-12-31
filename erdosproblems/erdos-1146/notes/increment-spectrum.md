# What would distinguish a nontrivial increment limit?

2026-12-31, desktop Codex for Teran Upchurch. Uses
[increment limit](increment-limit.md) and the Poisson construction
in [limit](limit.md). This is a dichotomy, not a resolution.
The general notion of invariance under all integer decimations
appears in [Frantzikinakis, Section 3](https://users.math.uoc.gr/~frantzikinakis/papers/sst_paper.pdf).
Here the sampling symmetry is only for powers and products of two
and three, and the measure can have infinite mass.

Let $\nu$ be the measure of the increment note, $T$ the left shift
and $G=g_0$. Put $S_n=\sum_{i=0}^{n-1}G\circ T^i$. Its second
moment $D(n)$ is finite by the tail bound and satisfies
$D(2n)=D(3n)=D(n)$ by grouping. In particular $D(1)>0$.

## Spectral test

For the spectral measure $\rho$ of $G$ under the unitary shift on
$L^2(\nu)$ we have
$$
 D(n)=\int|1+e(t)+\cdots+e((n-1)t)|^2\,d\rho(t),
 \qquad e(t)=\exp(2\pi i t).
$$
There is no atom at zero since $D(2^j)$ is bounded. Define
$d\Lambda=d\rho/|1-e(t)|^2$ off zero. This measure is symmetric and
finite outside any neighborhood of zero. It is preserved there by
doubling and tripling in the sense of [limit](limit.md). Indeed
the spectral measure for $S_b$ under $T^b$ equals $\rho$ by grouping
for $b=2,3$. By the displayed polynomial it is the pushforward of
$|1-e(bt)|^2\Lambda$ under multiplication by $b$. Divide by the
weight away from zero. Also
$$
 \lim_{M\to\infty} M^{-1}\sum_{n=1}^M D(n)=2\|\Lambda\|
$$
allowing infinity, by pointwise Cesàro convergence away from zero
and dominated convergence for finite mass or Fatou for infinite mass.

If $D(n)$ is unbounded, $\Lambda$ must be infinite, since otherwise
$D(n)\le4\|\Lambda\|$. The Poisson argument of the earlier note
then gives a nonatomic probability invariant under doubling and
tripling, different from Haar. This would contradict the measure
form of the Furstenberg conjecture. We do not assume that conjecture.

## Finite mass and exact sampling

Otherwise $\Lambda$ is finite. There is a real potential
$H\in L^2(\nu)$ with $G=H\circ T-H$ and $H$ orthogonal to all
shift-invariant functions. Indeed on the cyclic space of $G$ divide
by $e(t)-1$, whose reciprocal is square integrable against $\rho$. Take the
real part if necessary. In particular $\|H\|_2^2=\|\Lambda\|$.

Write $B_b$ for grouping by $b$ and extend $H$ by zero on the zero
sequence. Pullback by $B_b$ preserves the norm of functions vanishing
at zero. Then $H\circ B_b$ is a potential for $S_b$ under $T^b$,
since $B_b T^b=T B_b$. It is orthogonal to the $T^b$-invariants:
approximate $H$ by differences $F\circ T-F$ in $L^2$ using the
orthogonal complement of the kernel of the adjoint difference,
and pull back. But $H$ itself is another potential for $S_b$
with exactly the same norm. Their difference is invariant under
$T^b$, so Pythagoras forces equality. Thus
$$
 H(B_b g)=H(g),\qquad H(T^i B_b g)=H(T^{bi}g)
$$
almost everywhere, simultaneously for all integer $i$ and smooth $b$.
In particular the sampled potential has no arbitrary additive
recentring, even if the grouped process can vanish.

## Why it can happen

Let $H_i$ be independent fair bits and $g_i=H_{i+1}-H_i$. Multiply
the probability law by four to normalize the positive first moment.
All interval sums are at most one, grouping preserves the law and
$D(n)=2$ for every positive $n$. The centered potential $H_i-1/2$
is recoverable from the increments almost surely because both bits
occur. This example shows that even full sampling symmetry does
not force the desired contradiction. Passing from large variance
before the limit to unbounded $D(n)$ afterward still needs a uniform
estimate in the averaging length.
