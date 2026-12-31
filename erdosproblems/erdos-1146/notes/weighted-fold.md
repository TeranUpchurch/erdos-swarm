# Rounding only the uncertain fibers across a block of levels

Research draft for Teran Upchurch with OpenAI Codex. This combines [simultaneous profiles](profile-fold.md), [the half graph](half-graph.md) and [product union](product-union.md). The depth is unchanged and every original label survives projection.

Let $N=2^k$, $h=h_k\to0$ and $S=S_N$ including zero. Write $D_m(L;N)$ for one minus twice the maximum independent density for $x+y+1\in mS\bmod L$, including loops, and $D=D_m(N;N)$. For $b\in[1,k-1]$, $L=N/2^b$ put $h_b$ for the normalized expansion at order $2^b$. For any $B<k$ with $h\le c_0 h_B$ for a sufficiently small absolute $c_0$, simultaneously for $1\le b\le B$ and $m\ge1$,
$$
 0\le D_m(L;N)-D\ll \frac{mh}{\min(1,m h_b)}D+\exp(-c/h^2). \tag{1}
$$
The nonnegative difference follows by lifting. The same bound with $h_B$ in place of $h_b$ holds over the block by monotonicity of the left side in $b$ and use of the terminal estimate.

For example, for each fixed $C>0$ and $B=\lceil h^{-C}\rceil$, [Davis's subpolynomial estimate](https://itsdavis.com/solved-conjectures/results/erdos-1146-expansion/subspace/) ensures $B=o(k)$ and $h_B\ge h^{o(1)}$. At fixed depth the **relative** loss is at most $h^{1-o(1)}$ throughout these levels, using $D\gg\min(1,mh)$ from the half graph. This applies directly at depth one. No product of one-level loss factors is used.

## A common source of random independent sets

Use the balanced distance $f$ of [vertex distance](vertex-distance.md) of range in $[0,R]$, $R=\lfloor1/(16h)\rfloor$, variance $\gg R^2$. Its conditional mean $f_L$ modulo $L$ retains variance $\gg R^2$ for the smallest quotient by the fiber variance estimate in product union. The same holds at all intervening orders by nested conditioning. Forward increments by all projected labels are at most one.

Let $C_L(d)$ be the autocovariance of $f_L/R$. Its mean over $d$ is zero. The pure binary increment bound of [exponential thinning](exponential.md) and Parseval bound every exact binary Fourier shell mass by $O(R^{-2})$. Their sum is at most one. Revealing the low bits of $d$ successively as in the autocorrelation proof there gives
$$
 \mathbb E_d e^{u C_L(d)}\le \exp(O(u^2/R^2)).
$$
The coefficients are uniform over the quotients. Therefore except on a proportion $O(e^{-cR^2})$ of points $x$, the autocovariance at $2x+1$ is at most half the variance of $f_L/R$, by exponential Markov and the uniform law on odd residues. In fact the same exceptional set in the original group suffices for all quotients. The autocovariances are the conditional expectations of the original autocovariance modulo $L$, by the Fourier formula. Stop the exponential moment argument at the first crossing of a fixed positive threshold below half the smallest variance. The stopped increments have the same conditional bounds, and the same Markov estimate controls any crossing.

## A first differing bit gives exactly fair signs

Write $Jx=-1-x$. Use independent trials, each choosing a uniform offset $z$ in the original group and a uniform real threshold $u\in[0,R]$. At each quotient put $a(x)=1_{f_L(x+z)>u}$. For each point wait for the first trial in which $a(x)\ne a(Jx)$. Select it only if the differing bits are $(1,0)$ and neither of the two values of $f_L$ is within distance $m$ of this deciding threshold. Never select a point with no differing trial. Call the resulting set $I$.

At a good point the chance of a difference in one trial is $\mathbb E_z|f_L(x+z)-f_L(Jx+z)|/R\gg1$ by the second moment and bounded range. The two orientations have equal probability by equal marginals. Threshold proximity has probability at most $4m/R$ per trial. Summing against the geometric survival probabilities gives $\Pr(x\in I)\ge1/2-O(m/R)$. No independence of proximity and disagreement in the same trial is assumed.

If $x,y$ form an edge then $f_L(x+z)\le f_L(Jy+z)+m$ and likewise with $x,y$ exchanged. Suppose both were selected, and take the earlier of their deciding trials, say that of $x$. Its high and low values are separated from the threshold by more than $m$. The inequalities force the bits at $(y,Jy)$ to be $(0,1)$, impossible whether its decision was simultaneous or later. This also excludes loops.

## Rounding

Let $p_i$ be the occupancy fractions of an optimal set in the fibers modulo $L$. On every quotient edge $p_i+p_j\le1$ by a fixed lift bijection. Choose $\theta$ uniformly in $(0,1/2)$ independently. Include $i$ if $p_i>1-\theta$, or if $\theta<p_i\le1-\theta$ and $i\in I$. The first group has no edges to any selected vertex. The second is independent. Write $w_i=\min(p_i,1-p_i)$. The expected inclusion probability equals
$$
 p_i+w_i(2\Pr(i\in I)-1).
$$
By the fiber odds growth of simultaneous profiles, $1-p_i-p_{Ji}$ is at least
$$
 \frac{((1+h_b)^m-1)p_i(1-p_i)}{1+((1+h_b)^m-1)p_i}
 \ge \tfrac12(1-(1+h_b)^{-m})w_i.
$$
Thus the mean weight is $O(D/\min(1,m h_b))$. The expected deficit costs at most $O(m/R)$ times this mean plus the exceptional proportion. This proves (1).

The estimate does not cover an arbitrarily long block where the removed group has expansion comparable to $h$. It also does not show that further projections can reuse the same rounding error.
