# A digit threshold sufficient for a negative answer

Draft for Teran Upchurch with OpenAI Codex. This tests the converse direction of [the frequency criterion](corners.md). It adapts the Gaussian rounding idea behind [Cheeger inequalities for vertex expansion and reweighted eigenvalues](https://arxiv.org/abs/2203.06168). The graph inequality is background, with an elementary proof for this setting below.

For either $(p,q)=(2,3)$ or $(3,2)$, $H\ge1$ and $p\nmid a$, define
$$
 F_p(H,a)=\#\{(h,l):1\le h\le H,\ 0\le l<3H,\ \|aq^l/p^h\|\ge 1/24\}.
$$
For the full smooth shift problem on the dyadic group of order $2^{2H}$,
$$
 h_{2H}\ll \sqrt{\frac{\log(2H)}{H^2} F_p(H,a)}.
 \tag{1}
$$
In particular, a positive answer under the cyclic reduction would require $F_p(H,a)\gg H^2/\log(2H)$ uniformly for **both** primes. A sequence beating this by a factor tending to zero would give a negative answer. No such sequence is provided here.

## Rounding a frequency distribution

For a finite cyclic group take any probability distribution $\nu$ on nontrivial characters, identified with phases $\alpha$. Let $S$ contain zero and put $\gamma=\max_{s\in S}\mathbb E_\nu\|s\alpha\|^2$. Define the unit vector
$$
 u_x=(\sqrt{\nu(\alpha)}\cos(2\pi x\alpha),\sqrt{\nu(\alpha)}\sin(2\pi x\alpha))_\alpha.
$$
Its group mean is zero. With $g$ a vector of independent standard real Gaussians, let $f(x)=\langle g,u_x\rangle$. Every $f(x)-f(x-s)$ has variance at most $4\pi^2\gamma$. For each $x$ the expectation of the maximum of these differences over $S$ is $O(\sqrt{\gamma\log(2|S|)})$ by bounding the exponential of the maximum by a sum of exponentials and optimizing the parameter. This requires no independence among the differences.

For the lower level sets $A_t=\{f\le t\}$, the integral of their gains equals the mean over $x$ of $f(x)-\min_s f(x-s)$. The integral of their density times complementary density is $\frac12\mathbb E_{x,y}|f(x)-f(y)|$. Its Gaussian expectation is bounded below by an absolute constant since $\mathbb E_{x,y}\|u_x-u_y\|_2^2=2$, these distances are at most two, and the expected absolute standard normal is $\sqrt{2/\pi}$. Integrating the defining inequality for the minimum normalized expansion and taking expectations gives $h\ll\sqrt{\gamma\log(2|S|)}$.

## Using a single digit array

Sample $h$ uniformly from $1,\ldots,H$ and $l$ uniformly from $0,\ldots,H-1$ independently. Set $Z=aq^l/p^h\bmod1$. For $s=p^i q^j\le 2^{2H}$, the phase vanishes when $h\le i$. Otherwise the map to $(h-i,l+j)$ is injective and stays in the array. For each row at fixed $l$ the sum of squared distances is at most an absolute constant times its count of detections. Indeed the first distance is at least $1/3$, and each subsequent run below threshold decreases geometrically by a factor $p$ at each step because multiplication by $p$ does not wrap near zero. Thus $\mathbb E\|sZ\|^2\ll F_p(H,a)/H^2$ for each allowed shift, including $s=2^{2H}$.

Round to the nearest character $\alpha$ on the dyadic group of order $N=2^{2H}$. It is nonzero because $\|Z\|\ge 3^{-H}>1/N$. For every allowed shift $\|s\alpha\|\le\|sZ\|+\|NZ\|$, so the same estimate holds up to an absolute factor. Now $|S|=O(H^2)$ proves (1).

## Why this would give half-sized sets

If $h_k\to0$ along a subsequence, the lift from a minimum to densities close to one half can be done without any Fourier assumptions. A minimizing set of density $x\le1/2$ has gain at most $h_k x$. If $x>1/2$, reflect the complement of its output to get density $u=1-x-h_kx(1-x)$ with gain at most $2h_ku$ for small $h_k$. In the first case put $u=x$. Take a union of translates until reaching half density. While below half, a new translate adds at least $u/2$ by averaging. At the last step one can choose its offset by moving from an already used offset to the proposed one in increments of one, since each increment changes the union density by at most $2h_k u$ using $1\in S$. Hence $O(1/u)$ translates give a set of density $1/2+O(h_k u)$ with boundary $O(h_k)$. Deleting the excess leaves a half-sized set with the same order of boundary. This is the negative criterion in [Davis's cyclic reduction](https://itsdavis.com/solved-conjectures/docs/erdos-essential-component-research/).

The logarithm comes from controlling all shifts simultaneously. The local paired-frequency construction avoids that cost for a restricted family. Its pointwise estimate has no known extension here to all binary exponents.
