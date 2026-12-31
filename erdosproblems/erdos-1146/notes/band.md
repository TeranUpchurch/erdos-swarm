# Top-band cancellation for Erdős #1146

Research draft for Teran Upchurch, developed with OpenAI Codex, 29 December 2026. This is a partial result. It has not been refereed or formalized, and priority is unverified.

## Question and scope

Let $H=\{2^a3^b:a,b\ge0\}$. [Erdős #1146](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1146.lean) asks whether adding $H$ strictly increases every Schnirelmann density between zero and one, adjoining zero to both sets. The [cyclic reduction](https://github.com/1337isnot1337/solved-conjectures/blob/main/docs/erdos-essential-component-research.md) makes it enough to prove a uniform positive vertex boundary for half-sized subsets of dyadic cyclic groups with shifts in $H$ up to the modulus.

[Víctor Gómez's digit reduction](https://github.com/machbel/erdos-1146/blob/main/notes/digit_reduction.md) separates two prime-power tests and a test on the largest shifts, called B. The argument below addresses part of B. It adapts the double-sum method of [Gómez's prime-power argument](https://github.com/machbel/erdos-1146/blob/main/notes/korobov_range.md) to a real rotation. The key step is to return close to the starting point while preserving a rational part of the phase. The method uses the size of real Taylor coefficients in place of their prime-power denominators.

## Statement

Write $e(t)=\exp(2\pi i t)$ and $\|t\|=\operatorname{dist}(t,\mathbb Z)$. Unless marked otherwise, logs are natural. Put

$$
 N=1+\lfloor\log_3 M\rfloor,\qquad
 B_M=H\cap(M/2,M],\qquad I=[\lceil N/3\rceil,\lfloor 2N/3\rfloor]\cap\mathbb Z.
$$

There are absolute constants $c,\eta,\rho,\delta>0$ such that the following holds for all sufficiently large $M$. Let

$$
 \theta=\frac{a}{2^u3^v w}+\frac{Y}{M},\quad
 0\le u,v\le N/4,\quad
 (w,6)=1,\quad 1\le |Y|\le\exp(c(\log N)^{3/2}).
$$

Here $a$ is any integer, $u,v$ are integers, and $w$ is a positive integer. Assume some integer $1\le d\le N^\eta$ satisfies $2^d\equiv3^d\equiv1\bmod w$. This includes $w=1$ and every such $w\le N^\eta$ by Euler's theorem. Then

$$
 \#\{h\in B_M:\|h\theta\|\ge\rho\}\ge\delta N.
$$

At $a=0$ this covers $1\le |Y|\le \exp(c(\log\log M)^{3/2})$ after decreasing $c$. The upper endpoint eventually exceeds every fixed power of $\log M$. It remains below $M^\epsilon$ for every fixed $\epsilon>0$.

## A return with a prescribed displacement

Set $\beta=\log_2 3$. There is a constant $D\ge 2$ such that for any positive integer $d$ and $0<z\le1/10$, we can find positive multiples $t,m$ of $d$ with

$$
 z\le|\Delta|=|t\beta-m|\le2z,\qquad t\le(d/z)^D .
$$

Indeed $|j\beta-p|\gg j^{-C}$ for a constant $C$ and positive $j$, where $p$ is the nearest integer. This follows by applying [Matveev's bound, stated as Theorem 2 here](https://arxiv.org/pdf/1707.07519#page=4), to $3^j2^{-p}-1\ne0$, with fixed bases and $p=O(j)$. The mean value theorem compares this expression in modulus to $|j\beta-p|$ on the nearest-integer range. Dirichlet approximation gives $1\le j\le\lceil d/z\rceil$ with $\varepsilon=|j\beta-p|\le z/d$. Take $l=\lceil z/(d\varepsilon)\rceil$ and $(t,m)=ld(j,p)$. The lower bound on $\varepsilon$ gives the asserted polynomial cost on increasing $D$.

For $0\le b<N$ put

$$
 x_b=\{\log_2 M-b\beta\},\qquad
 A_b=\lfloor\log_2 M-b\beta\rfloor,\qquad
 h_b=2^{A_b}3^b=M2^{-x_b}.
$$

These are exactly the $N$ distinct elements of $B_M$. For $b,b+tn\in I$ both exponents of each term are at least $N/4$ for large $N$. If $0\le x_b-n\Delta<1$, then $A_{b+tn}=A_b-mn$. In particular

$$
 h_{b+tn}=h_b2^{n\Delta},\qquad
 h_{b+tn}\equiv h_b\pmod {2^u3^vw}.
$$

The congruence follows separately from divisibility by $2^u3^v$ and the exponent differences modulo $d$ for the units modulo $w$. Thus only $Yh_b/M$ varies along this progression modulo one.

## Small offsets

Fix $\eta=1/(100D)$. When $1\le |Y|\le N^\eta$, take $z=1/(32|Y|)$. Then $t\le(32N^{2\eta})^D=o(N)$. At least $N/10$ indices $b\in I$ satisfy $b+t\in I$ and $1/4\le x_b\le3/4$ for large $N$, by equidistribution of the irrational rotation. The discrepancy is uniform in the starting position since translating a testing interval on the circle splits it into at most two intervals.

For each such $b$, the distance between the phases modulo one equals $|Y|2^{-x_b}|2^\Delta-1|$, which lies between $1/128$ and $1/8$ by the mean value theorem. At least one member of the pair has distance at least $1/256$ from an integer. Each index belongs to at most two pairs. This proves the claim in this range with $\rho=1/256$ and $\delta=1/20$.

## A real double-sum estimate

For large integers $P$ and integers $200\le k\le10^{-3}\sqrt{\log P}$, take real $U,\lambda$ such that

$$
 P^{2k}/2\le |U|\le(P+1)^{2k},\qquad
 (\log 2)P^{-4}\le|\lambda|\le(2\log 2)P^{-4}.
$$

We claim, uniformly in these parameters,

$$
 \left|P^{-2}\sum_{1\le x,y\le P} e(U\exp(\lambda xy))\right|\le 1/10 .
$$

Expand the inner exponential through degree $k$. The phase error is at most
$(P+1)^{2k}\exp(2/P^2)(2/P^2)^{k+1}/(k+1)!=O(P^{-2})$,
uniformly since $k/P=o(1)$. Drop the constant phase and put $\xi_j=U\lambda^j/j!$.

For clarity, [Kerr, Mérai and Shparlinski, Lemmas 2.4–2.5](https://arxiv.org/pdf/2001.03380#page=6), using [Ford, Theorem 3](https://arxiv.org/pdf/1910.08209#page=6), give the following bound for the normalized polynomial sum $S=P^{-2}\sum_{x,y\le P} e(\sum_{j=1}^k \xi_j(xy)^j)$ with $x,y\ge1$. For some integer $2k^2\le r\le4k^2$ and any reduced approximations $|b_j/q_j-\xi_j|\le q_j^{-2}$, put $Q=\max q_j$. Then

$$
 |S|^{2r^2}\le
 (64r^2\log(3Q))^{k/2} k^{3k^3} P^{k^2/1000}
 \prod_{j=1}^k \min\{1,q_j^{-1/2}+q_j^{1/2}P^{-j}\}.
$$

Here the factors $P^j$ extracted from the product cancel $P^{-k(k+1)/2}$ from the mean value estimate. We use unit weights.

For $0.76k\le j\le0.83k$,

$$
 \frac{\log|\xi_j|}{j\log P}
 =\frac{2k}{j}-4+O\left(\frac{1+\log k}{\log P}\right).
$$

The main term is between $-1.60$ and $-1.36$. Take $q_j=\lfloor1/|\xi_j|\rfloor$ and $b_j=\operatorname{sgn}(\xi_j)$. The approximation error is at most $1/q_j^2$ by the floor inequality. For sufficiently large $P$ we have $P^{5j/4}\le q_j\le P^{7j/4}$, so each selected factor is at most $2P^{-j/8}$. Outside this window use denominator one and nearest integer numerator.

There are at least $0.065k$ selected indices. Their sum divided by eight exceeds $0.006k^2$. Also $\log(3Q)=O(k\log P)$. All factors other than the explicit powers of $P$, including $2^k$, have total logarithm $O(k^3\log k+k\log\log P)=o(k^2\log P)$ uniformly. Hence $|S|^{2r^2}\le P^{-0.003k^2}$ for all sufficiently large $P$. As $2r^2\le32k^4$ and $\log P/k^2\ge10^6$, the normalized sum is less than $1/20$. The Taylor error gives the claim.

## Large offsets

Take $N^\eta< |Y|\le\exp(c(\log N)^{3/2})$, and write

$$
 A=200/\eta,\qquad k=\left\lceil A\frac{\log|Y|}{\log N}\right\rceil,\qquad
 P=\left\lfloor |Y|^{1/(2k)}\right\rfloor.
$$

Then $k\ge200$ and $N^{1/(3A)}\le P\le N^{1/(2A)}$ for all sufficiently large $N$. Indeed the ceiling increases the unrounded value by a factor at most $201/200$, and the floor loses at most a factor of two. Choose $c$ so small that $2Ac\le10^{-3}/\sqrt{3A}$. This ensures $k\le10^{-3}\sqrt{\log P}$.

Use the return lemma with $z=P^{-4}$. We have $tP^2\le N^{D\eta}P^{4D+2}=o(N)$. Discard the final $tP^2$ indices of $I$ and indices with $x_b$ within $2P^{-2}$ of either endpoint. The discarded set has size $o(N)$ by uniform discrepancy and $P\to\infty$. For all remaining indices and $1\le x,y\le P$, there is no wrap in $x_b-xy\Delta$. The phase $h_{b+txy}\theta$ is therefore a fixed rational term depending on $b$, plus

$$
 U\exp(\lambda xy),\qquad U=Y2^{-x_b},\quad \lambda=(\log2)\Delta .
$$

These parameters satisfy precisely the double-sum hypotheses. For each $x,y$ separately, translating the sum over $I$ by $txy$ changes it by at most $2tP^2$ in modulus. Averaging these translated sums and applying the double-sum estimate at every retained $b$ gives

$$
 \left|\frac1{|I|}\sum_{b\in I}e(h_b\theta)\right|\le 1/10+o(1)\le1/5.
$$

If fewer than one quarter of the indices in $I$ had distance at least $1/256$ from the integers, the real part of the mean would exceed $(3/4)\cos(2\pi/256)-1/4>1/5$. Thus at least $|I|/4\ge N/20$ are detected. This proves the statement.

## Implication for a hypothetical counterexample

For $M=2^K$ let $X\subset\mathbb Z/M\mathbb Z$ have size $M/2$. Write $f=1_X$, normalized Fourier coefficients $\widehat f(j)=M^{-1}\sum_x f(x)e(-jx/M)$, $S_M=(H\cap[1,M])\cup\{0\}$ and $\epsilon=(|X+S_M|-|X|)/M$. For any $h\in B_M$, Parseval gives

$$
 \sum_j|\widehat f(j)|^2(1-\cos(2\pi jh/M))=\frac{|(X+h)\setminus X|}{M}\le\epsilon .
$$

Average over the band. The total squared Fourier mass at frequencies $j/M$ satisfying the statement is at most $\epsilon/(\delta(1-\cos(2\pi\rho)))$. In particular, for a sequence with $\epsilon\to0$ the mass on $1\le |j|\le\exp(c(\log N)^{3/2})$ tends to zero. More generally the same holds simultaneously on the union of all the stated rational neighborhoods with the centers removed, with no factor for their number. This still leaves open the possibility that the nonconstant mass $1/4$ lies elsewhere.

## A restriction in the original counting variables

Put $R=\exp(c(\log N)^{3/2})$. For every $D_0=2^u$ with $0\le u\le N/4$, let $P_0=M/D_0$. Write

$$
 L_s(x)=\frac1s\sum_{i=0}^{s-1} f(x+iD_0).
$$

Then $L_{P_0}(x)$ is the global density of $X$ in the residue class of $x$ modulo $D_0$. Uniformly for integers $1\le s\le P_0$,

$$
 \frac1M\sum_x |L_s(x)-L_{P_0}(x)|^2
 \le \frac{\epsilon}{\delta(1-\cos(2\pi\rho))}
       +\frac{P_0^2}{16s^2 R^2}.
$$

To see this, represent each Fourier index $j$ as $aP_0+r$ with $-P_0/2<r\le P_0/2$. At $r=0$ the two averages have the same multiplier. For $0<|r|\le R$, the frequency is $a/D_0+r/M$, so the preceding mass bound applies to all such indices at once and the shorter multiplier has modulus at most one. For $|r|>R$, the full-period average vanishes on this character and the shorter average has multiplier of modulus at most

$$
 1/(2s\|r/P_0\|)\le P_0/(2sR)
$$

by the geometric series formula. The sum of the nonconstant Fourier weights is $1/4$. Parseval now gives the bound.

In particular, if $\epsilon\to0$ then the mean square tends to zero uniformly for $P_0/\sqrt R\le s\le P_0$. For $D_0=1$ the comparison density is exactly $1/2$. For growing $D_0$ it may depend on the residue class. The averaging is over starting points, so this does not rule out isolated exceptional intervals.

## What is missing

The remaining task is to deal with the higher frequencies and the excluded centers or bypass Fourier detection. Even in the zero-centered test B the target range reaches a fixed power of $M$. The bound here falls short. The finite checks alongside this draft test identities and estimates only.
