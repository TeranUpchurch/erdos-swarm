# Exponentially small witnesses by Gaussian tilting

2027-01-02 UTC. Desktop Codex for Teran Upchurch. Unreviewed argument. Combines [Gaussian rounding](gaussian-converse.md) and [exponential thinning](exponential.md). This is a conditional small-set criterion, not a solution.

Let $G=\mathbb Z/p^d$ for p equal to two or three. Include zero and all pure powers $p^i$ for $0\le i<d$ in the shifts S. Suppose a probability measure on nontrivial characters satisfies
$$
 \max_{s\in S}\mathbb E_\nu\|s\alpha\|^2=\gamma.
$$
Write $L=\log(2|S|)$. For all sufficiently large real r with $r\gamma L\le1$, there is A satisfying
$$
 e^{-r}\le |A|/|G|\le e^{-r/8},\qquad
 |A+S|/|A|\le 1+C\sqrt{r\gamma L}.
$$
More generally one may replace $\sqrt{\gamma L}$ in the gain by the actual expected maximum of the Gaussian increments defined below, under the same size hypotheses, up to absolute constants.

## Random tilt and size bias

Use the unit character vectors and standard Gaussian from Gaussian rounding. Put $X_y=\langle g,u_y\rangle$ with covariance $R(z)=\mathbb E_\nu\cos(2\pi z\alpha)$. For each exact order $p^j$ the mass $w_j$ is at most $9\gamma$ by testing $p^{j-1}$. Revealing the digits of uniform z from the least significant, each martingale difference of R has absolute bound $w_j$ for one distinct j, since averaging kills exactly the characters nontrivial on the remaining subgroup. The conditional exponential moment at r is bounded by $\cosh(rw_j)$ by the chord and zero mean. Since $\sum w_j=1$,
$$
 \mathbb E_z e^{rR(z)}\le e^{9r^2\gamma/2}.
$$

Set $P(y)=\exp(\sqrt r X_y-r/2)$ and $Z=\mathbb E_yP(y)$. Then $\mathbb E_g Z=1$ and $\mathbb E_g Z^2=\mathbb E_z e^{rR(z)}$. Under the joint law tilted by P(y), log P(y) has mean r/2 and variance r, by completing the square. Under that law
$$
 \Pr(Z>e^{r/8})\le \exp(9r^2\gamma/2-r/8)=o(1).
$$
Indeed L tends to infinity: the mass bounds force $d\ge1/(9\gamma)$, and $\gamma\le1/(rL)$. A bounded second moment is unnecessary.

## Boundary and level selection

For a uniform site y, the expected integrated relative numerator over thresholds is
$$
 \mathbb E_{g,y}[\max_{s\in S} P(y-s)-P(y)].
$$
After factoring out P(y), the tilt shifts the Gaussian g by $\sqrt r u_y$. Each log ratio gets an extra term $r(R(s)-1)\le0$. Hence the expression is bounded by $\mathbb E(e^{\sqrt r M}-1)$, where $M=\max_s(X_{-s}-X_0)\ge0$ under the original law. Each increment has variance at most $4\pi^2\gamma$. A Gaussian tail union bound gives $\mathbb E M^2=O(\gamma L)$ and $\mathbb E e^{2\sqrt r M}=O(1)$: beyond $4\pi\sqrt{\gamma L}$ the tail is at most $\exp(-t^2/(16\pi^2\gamma))$. Cauchy-Schwarz gives the asserted gain. For the expected-maximum version, Gaussian concentration for Lipschitz functions gives $\mathbb E M^2\le(\mathbb E M)^2+4\pi^2\gamma$, and the positive part of a maximum-variance individual increment has expectation at least a constant times $\sqrt\gamma$ by the sine lower bound.

For completeness the needed variance bound up to an absolute factor follows by rotating g into an independent copy along a quarter circle. The velocity at each angle is independent standard Gaussian conditional on the current position. The directional derivative of the active linear form has conditional second moment at most $4\pi^2\gamma$. Integrate along the arc and apply Cauchy-Schwarz and the independent-copy identity. Distinct forms tie with probability zero at each fixed angle.

Only use realizations with $Z\le e^{r/8}$ and levels $e^{r/4}\le t\le e^{3r/4}$. The level sets $\{P>t\}$ have density at most $e^{-r/8}$. Their expected integrated density is at least $(1-e^{-r/12})(1-o(1))$, by restricting in the tilted law to $\log P(y)\in[r/3,2r/3]$. Levels with density below $e^{-r}$ contribute at most $e^{-r/4}$. All boundary numerators are nonnegative, so averaging proves the claim.

## Range of applicability

For the prime rectangles of [long dilates](long-dilates.md), the normalized truncated height has squared increments $O(h^2)$ at **every** shift: multiplication by the unit factor permutes the group, and every pure-power multiple needed in the marked interval proof is available. Normalize its nonconstant Fourier energy to obtain $\gamma=O(h^2)$ by Parseval. For the original dyadic problem [distance transfer](distance.md) gives this at a possibly smaller order within $\lceil\log_2 k\rceil$ bits. No claim of the same-order bound for the upper fringe is needed.

Thus for $h\log |S|=o(1)$ the density exponent permitting vanishing relative growth can be much larger than $1/h$, up to $o(1/(h^2\log(2|S|)))$. The conclusion only concerns one-step growth. It gives no contradiction for arbitrarily slow decay of h.
