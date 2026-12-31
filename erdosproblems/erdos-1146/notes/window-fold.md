# One reflected set for all short intervals in a band

Research draft for Teran Upchurch with OpenAI Codex. This combines [occupancy projection](occupancy-fold.md) with [interval projection](interval-fold.md). The first step rerandomizes the original independent set. The estimate is independent of the ratio between the original and local lengths.

Let $N=2^k$, let $A$ be independent at depth $2r+1$ in the reflected graph and put $D=1-2|A|/N$. Use normalized Fourier coefficients. For an integer $1\le L\le N$ define
$$
 V(L)=\sum_{\|a/N\|\ge 1/L}|\widehat{1_A}(a)|^2 .
$$
If $V(L)>0$, there is another independent set $I$ at the **same depth** for which every interval $[a,b)\subset[0,L)$ with endpoints in $rS_N$ satisfies
$$
 (b-a) D_1(b-a)\le (b-a)-2|I\cap[a,b)|\le C L D/V(L). \tag{1}
$$
Here we require $L\in rS_N$ as an integer. The same bound holds for the sum over any disjoint family of those intervals. The local sets are obtained by restriction from a single realization, with no separate translations before taking the restrictions. We make no assertion of optimality of $I$ on the full group.

Consequently high variance at frequencies above $1/L$ controls every cheap difference of endpoints of size comparable to $L$, however small $L/N$ is. One can also simply take the single interval $[0,L)$.

## Local cancellation of the convolution

Use the first decisive trial from occupancy projection with $p=1_A$ on the original group. Let $H(x)=\mathbb E_z|p(x+z)+p(x-z)-1|$. Then
$$
 1-2\Pr(x\in I)=D/H(x),\qquad H(x)\ge D.
$$
Since the expression in absolute values is $0,1$ or $-1$, the square bound there is an equality. Restrict the Fourier expansion to the high frequencies defining $V=V(L)$, writing
$$
 C(x)=\sum_{\|a/N\|\ge1/L}\widehat p(a)^2 e^{2\pi i\,2ax/N}.
$$
The omitted nonconstant terms in the convolution each have real part at least minus their squared mass. Hence $H(x)\ge2V+2\operatorname{Re}C(x)$.

Every arc of length $1/(16L)$ in the frequency circle carries at most $O(D)$ of the high squared mass. Pick one high frequency there and the smallest binary power $s$ taking its distance from zero to at least $1/4$. The resulting distance is at most $1/2$ and $s\le L$. All other frequencies in that arc have translated distance at least $3/16$. Parseval for $p(\cdot+s)-p$ gives the claim, since $A$ and $A-s$ are both disjoint from $-1-A$ and their symmetric difference has density at most $2D$. After doubling the frequencies the arc bound persists up to a factor of two by taking preimages.

For independent uniform $i,j\in[0,2L)$, the law of $i-j$ has mass at least $1/(4L)$ at each integer in $[0,L)$. Thus
$$
 L^{-1}\sum_{0\le x<L}|C(x)|^2\le4\mathbb E|C(i-j)|^2\ll D V.
$$
Indeed a pair of doubled frequencies at circle distance $u$ contributes at most the product of its two masses times $\min(1,(4Lu)^{-2})$ by the geometric series, using one at zero. For each fixed first frequency, group the others by distance in increments $1/(16L)$ and sum the convergent inverse-square bound with the arc estimate. No spacing between consecutive nonzero coefficients is assumed.

Outside $O(LD/V)$ points of the interval we therefore have $|C(x)|\le V/2$ and $H(x)\ge V$. The expected deficit count in $[0,L)$ is $O(LD/V)$. Choose a realization attaining at most that. All subintervals and gaps with eligible endpoints have nonnegative deficit by interval projection, which proves (1).

## The two directions of projection

At a dyadic cut $L$ the occupancy test controls frequencies whose character orders divide $L$. The window test controls frequencies at distance at least $1/L$ from zero. Any need for large loss in both tests therefore forces mass at small nonzero real frequencies with high character order. Such frequencies exist. The estimates alone do not rule them out.

In particular, if $L=2^{k-d}$ and $d=o(k)$, loss of all the high mass along a sequence of vanishing deficits forces failure of the real auxiliary problem. Apply the real-window estimate in [vertex corners](vertex-corners.md) to $-A$ at $n=k$ with $d$ replaced by $\max(1,d)$. Its input gain is at most $D$, since $-A+S_N$ avoids $1+A$ (equivalently $-1-A+S_N$ avoids $A$). The low band carries variance bounded below. This use of the real problem still leaves its expansion open.
