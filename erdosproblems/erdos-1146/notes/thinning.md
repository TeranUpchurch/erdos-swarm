# Thinning a hypothetical bad set by independent intersections

Working note on Erdős #1146 for Teran Upchurch with OpenAI Codex. This is an unconditional necessary condition for failure of uniform expansion. The key estimate is for the **relative** boundary, which is lost by the direct deterministic intersection estimate in [affine.md](affine.md).

Let $N=2^k$, $S=S(N)$ including zero, and $X$ a set of density $x\in[1/5,1/2]$ with $e=|(X+S)\setminus X|_0$ tending to zero. The first step of [dilates.md](dilates.md) gives this setup with $e=O(h_k)$ if normalized expansion fails. For each fixed $\delta\in(0,2)$ and any $e^{2-\delta}\le\theta\le 1/2$ there is a subset $U\subseteq X$ with
$$
 \theta/10\le |U|_0\le 2\theta,\qquad
 \frac{|(U+S)\setminus U|_0}{|U|_0}\ll e\log(2/\theta).
 \tag{1}
$$
The threshold for $e$ can depend on $\delta$.

## Fourier input and second moment

Write $f=1_X$ and use normalized Fourier coefficients on $\mathbb Z/N$. For each nonzero frequency $j$, the shift $s=2^{k-1-v_2(j)}\in S$ acts on this character by $-1$. Hence
$$
 2|\widehat f(j)|\le \mathbb E_w|f(w+s)-f(w)|\le2e.
$$
For $C(z)=\mathbb E_w f(w)f(w+z)$, Parseval gives
$$
 \mathbb E_z C(z)=x^2,\qquad
 \operatorname{Var}_z C(z)=\sum_{j\ne0}|\widehat f(j)|^4\le e^2 x(1-x).
$$
In particular, $\Pr(C(z)>x^2+\tau)\le e^2 x(1-x)/\tau^2$.

Choose the smallest positive $r$ such that $x^r\le\theta$. Then $\theta/5\le x^r\le\theta$ and $r=O(\log(2/\theta))$. Take $r$ independent uniform translates of $X$ and intersect them to form $U'$. Put $Z=|U'|_0$. By testing one point and then two points,
$$
 \mathbb E Z=x^r,\qquad \mathbb E Z^2=\mathbb E_z C(z)^r.
$$
For $\tau=\log^{-2}(1/e)$ and using $C\le x$,
$$
 \frac{\mathbb E Z^2}{x^{2r}}\le
 (1+\tau/x^2)^r+\frac{e^2 x(1-x)}{\tau^2 x^r}=1+o(1).
$$
Thus $Z$ is between $x^r/2$ and $2x^r$ with probability tending to one.

## The common boundary

The entire enlarged intersection lies in the intersection of the corresponding translates of $X+S$. Consequently
$$
 \mathbb E |(U'+S)\setminus U'|_0
 \le (x+e)^r-x^r\ll r e x^r .
$$
By Markov we can select an outcome with boundary at most twice the right side and the stated density bounds. Translating back by the first shift gives $U\subseteq X$ and proves (1). For any chosen integer depth $m$ the same intersection proof replaces $e$ in the last step by $e_m=|(X+mS)\setminus X|_0$, provided $r e_m\le1$, while the density argument still uses only $e$.

## Where this leads

The loss in this proof comes from the large values of $C(z)$ near $x$. For every $s\in S$, $C(s)\ge x-e$, so such values necessarily occur. To reach substantially smaller densities by the same method we would need control on the abundance of approximate periods, beyond their second moment. For instance if $\mathbb E_z(C(z)/x^2)^r$ stays bounded at a larger $r$ with $r e=O(1)$, the second moment method and Markov still give a seed with density comparable to $x^r$ and relative gain $O(r e)$ (using a constant depending on the second moment bound). This would allow much larger unions before the boundary becomes expensive.
