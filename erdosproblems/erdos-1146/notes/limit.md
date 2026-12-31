# A limit of sparse arrays and a possible loss of mass

Research note for Teran Upchurch with OpenAI Codex. This tests an alternative argument for the uniform digit bound. It does not deduce that bound.

Suppose there are positive odd $a$ and $H\to\infty$ with $F(H,a)=o(H^2)$ as in [averaging.md](averaging.md). Put $M=\lceil512H/\log_2 3\rceil$ and $x_{h,j}=a3^j/2^h\bmod1$ in the rectangle of that note. Use the cost $w(x)=1-\cos(2\pi x)$ and $B=\sum_{h,j}w(x_{h,j})$. Then $B\asymp F(H,a)$, since along a row the uncounted distances decrease geometrically after a counted site and $h=1$ is always counted. In particular $B=o(H^2)$. Also $H=o(B)$ by [Davis's estimate](https://itsdavis.com/solved-conjectures/results/erdos-1146-expansion/subspace/).

Form the symmetric measure $\lambda_H$ giving each pair of points $\pm x_{h,j}$ total mass $1/B$ per occurrence. Then $w\lambda_H$ is a probability measure on the circle. Pass to a weak limit $\rho$ along a subsequence. Write $T_p(x)=p x\bmod1$ for $p=2,3$. For each continuous $g$ we have
$$
 \int g\,d\rho=\int g(T_p x)\,\frac{w(T_p x)}{w(x)}\,d\rho(x).
 \tag{1}
$$
The ratio extends continuously at zero with value $p^2$. The identity follows by shifting the rectangle by one column or row, costing $O_g(H/B)$. Approximating the indicator of zero in (1) by bounded continuous functions decreasing to it gives $\rho(\{0\})=p^2\rho(\{0\})$, since other preimages of zero have zero weight. Thus the limit has no mass lost at zero **in the weighted normalization**.

On the punctured circle define $\lambda=w^{-1}\rho$. It is symmetric, finite outside every neighborhood of zero, and $\int w\,d\lambda=1$. For a Borel set $E$ away from zero, $\lambda(T_p^{-1}E)=\lambda(E)$ by (1) and weighted approximation, and this extends by monotone limits to every Borel set missing zero. The associated function
$$
 \psi(m)=\int(1-\cos(2\pi m x))\,d\lambda(x)
$$
is finite for all integers $m$ by $1-\cos(2\pi m x)\le m^2 w(x)$. It satisfies $\psi(1)=1$ and $\psi(2m)=\psi(3m)=\psi(m)$.

## If the measure were infinite

For each $t>0$ there would be a nonatomic probability on the circle invariant under doubling and tripling with Fourier coefficients $\exp(-t\psi(m))$. In particular it would differ from Haar measure, since the coefficient at 1 would be $e^{-t}$. The construction is elementary. For a finite symmetric restriction $\sigma$ of $\lambda$ to an annulus, use a sum of a Poisson number of independent jumps with mean count $t\|\sigma\|$ and common law $\sigma/\|\sigma\|$. Its Fourier coefficients are $\exp(-t\int(1-\cos(2\pi m x))\,d\sigma)$. Exhaust the punctured circle by annuli and use weak compactness and Fourier uniqueness. The identities for $\psi$ give invariance.

Here is a check of nonatomicity without any assumptions about densities of the jumps. For any large integer $L$ choose a finite symmetric submeasure of total mass $L$ supported on $0<\|x\|<1/L^2$, trimming the final part fractionally if necessary. This exists if $\lambda$ is infinite. The resulting probability factors as the convolution of the associated compound Poisson distribution and the law from the remaining measure. In the first factor the number of jumps is in $[tL/2,2tL]$ with probability tending to one. Conditional on this count and their absolute sizes, their signs are independent fair signs. For large $L$ their total absolute size is less than $1/2$. Subsets of positive signs that give the same sum modulo one form an antichain, since every jump size is strictly positive and the total span is less than one. For $m$ jumps this gives maximum probability $\binom{m}{\lfloor m/2\rfloor}2^{-m}$ by counting maximal chains. It tends uniformly to zero on the indicated count range. Convolution cannot increase the largest atom, so the final measure has none.

## Why this does not settle the question

Although $\lambda_H$ has total mass tending to infinity, this does not imply $\lambda$ has infinite mass. For example the purely illustrative measures $\tfrac12(\delta_{1/4}+\delta_{-1/4})+\tfrac L2(\delta_{1/L}+\delta_{-1/L})$ have diverging mass and their weighted limits forget the second pair. These examples do not have the required invariance. They illustrate the discontinuity of the test $1/w$.

For the actual array one would need to control $\lim_{R\to\infty}\lim_{H\to\infty}\int\min(R,1/w)\,d(w\lambda_H)$ along the chosen subsequence. The order of limits is essential. Moreover even an infinite limit would leave a measure rigidity question. This argument addresses failure of the uniform array estimate only. The optimized Fourier criterion also has the thin families discussed in [corners.md](corners.md).
