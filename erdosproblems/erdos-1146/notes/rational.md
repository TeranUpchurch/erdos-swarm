# A reduction to all bounded positive rational slopes

Working draft for Teran Upchurch with OpenAI Codex. This extends [the affine window](affine.md) to every pair of positive integer coefficients, all inverse branches and repeated additions. It does not establish the required expansion.

For dyadic $L$, let $S(L)$ consist of zero and all $2^i3^j\le L$, viewed as integers before reduction. For an integer $K\ge2$ define a relation on $\mathbb Z/L$ by
$$
 x\longrightarrow y\quad\text{if}\quad
 b y\equiv a x+s\pmod L,\qquad
 1\le a,b\le K,\quad s\in K S(L).
$$
Here $K S(L)$ denotes sums of $K$ elements with repetitions. Take **all** solutions, without any invertibility restriction. Write $R_{L,K}(B)$ for the union of the destinations from $B$. In particular zero translation allows both directions for any slope by exchanging the coefficients.

**Claim.** The following are equivalent.

1. The infimum of the normalized dyadic expansion constants $h_k$ of [distance.md](distance.md) is zero.
2. There exist dyadic $L\to\infty$, $K\to\infty$, and sets $B$ of densities between $1/100$ and $1/3$ such that $|R_{L,K}(B)\setminus B|_0\to0$.

The second assertion implies the first by taking $a=b=1$ and using single shifts. For the forward implication we prove, for each fixed $K$, the existence at arbitrarily large dyadic orders of such sets with error at most $2/K$. This order of quantifiers suffices.

## Growth before shortening the group

Take orders $N=2^k$ with $h=h_k\to0$. For each fixed positive integer $r$ there are inputs $X$ with density between $1/5$ and $1/2$ and
$$
 |(X+rS(N))\setminus X|_0=O_r(h).
$$
Indeed choose a minimal-ratio set $U_0$ of density $u_0\le1/2$ and growth ratio at most $1+2h$ as in [vertex-distance.md](vertex-distance.md). Explicitly, if a minimizer of $h$ has density at most half use it, since each subset has at least its growth ratio. Otherwise the negated exterior of its neighborhood has density $(1-x)(1-hx)$ and growth ratio at most $1+h x/(1-hx)$, and we minimize the growth ratio among nonempty subsets thereof. The translates argument of [distance.md](distance.md) gives $|U_0+rS(N)|_0\le(1+2h)^r u_0$. As in [dilates.md](dilates.md), union at most $O(1/u_0)$ translates to reach the desired density if necessary. The boundary of a union is contained in the union of the boundaries.

For every fixed integer $M\ge1$ we can then find a seed $U$ with
$$
 1/(40M)\le u=|U|_0\le1/(4M),\qquad
 e=|(U+rS(N))\setminus U|_0=o(1).
 \tag{1}
$$
Use the successive intersections of translates of $X$ in [dilates.md](dilates.md), stopping below $1/(4M)$. The choice uses the shift 1. For fixed $M$ the number of intersections is bounded, and the boundary for $rS(N)$ of an intersection is contained in the union of those boundaries. We take $N$ large after fixing $r,M$.

## A finite box of multipliers

List the primes $\ell\le K$ and put $C=\lceil\log_2 K\rceil$. For an integer $T$ let
$$
 D=\left\{\prod_{\ell\le K}\ell^{i_\ell}: C\le i_\ell<C+T\right\},\qquad
 D^+=\left\{\prod_{\ell\le K}\ell^{i_\ell}:0\le i_\ell<T+2C\right\},
$$
with products over primes. Every $m\in D$ is divisible by all $1\le a\le K$ and $mb/a\in D^+$ whenever $1\le a,b\le K$. By unique factorization $|D^+|/|D|=(1+2C/T)^{\pi(K)}$. Fix $T$ so this ratio is at most $1+K^{-2}$. Put $M=|D|$. Choose $P=2^c>\max D^+$ and let $L=N/P$. All these parameters except $L,N$ are fixed in the large-order limit. In (1) use $r=Kc$.

Choose $w$ uniform modulo $N$. For $y$ represented in $[0,L)$ set
$$
 B_w=\{y:\exists m\in D,\ w+my\in U\bmod N\}.
$$
The estimates of [affine.md](affine.md) use only that all the distinct positive multipliers are less than $P$. In detail, for $0<|m'|<P$ the distribution of $m'y$ with $y$ uniform in the short window can be changed to uniform modulo $N$ by adding $m'jL$ for a uniform $0\le j<P$, then an independent uniform integer below $2^{v_2(m')}$. Each adjustment is a sum of at most $c$ powers of two modulo $N$. Thus the mean absolute change in the test of membership after a uniform translate is at most $4ce$. With $m'=m$ the mean absolute deviation of the density of one copy from $u$ is at most $4ce$. With $m'$ a difference of distinct multipliers, the expected intersection is at most $u^2+4ce$ by first substituting $z=w+my$ in the two tests. Pairwise inclusion-exclusion therefore gives
$$
 \mathbb E |B_w|_0\ge Mu-M^2u^2/2-o(1)\ge 7/320-o(1).
$$
The probability of density above $1/3$ tends to zero by the bound on deviations and $Mu\le1/4$. Thus the probability of density in $[1/100,1/3]$ is at least $1/40$ for all sufficiently large $N$, since the expected density is at most $1/100$ plus $1/3$ times this probability plus $o(1)$.

## All destinations with a common exceptional set

If $y\in R_{L,K}(B_w)$ choose a witness $x,m,a,b,s$ and integer $j$ such that
$$
 by=ax+s+jL,\qquad w+mx\in U.
$$
Using the integer representatives and $0\le s\le KL$ gives $|j|\le 2K$. Because $a\mid m$, this implies
$$
 w+(mb/a)y-(m/a)jL\in U+rS(N).
 \tag{2}
$$
Indeed $(m/a)s$ is a sum of at most $Kc$ allowed shifts. Express $m/a<P$ in binary and use $2^iL\le N$ for $0\le i<c$. This is where allowing repeated additions before shortening is essential.

For each fixed $y,m,a,b,j$, (2) without $w+(mb/a)y\in U$ has probability at most $(1+c)e$. The shift by a multiple of $L$ costs at most $ce$ in one direction by binary expansion modulo $N$, and the enlargement costs $e$. Sum this error over $M K^2(4K+1)$ choices. There is **no** factor depending on the number of possible $s$ or the number of inverse images of $y$. The remaining tests with $mb/a\in D$ imply $y\in B_w$. All other tests together cost at most $|D^+\setminus D|u\le1/(4K^2)$. Thus
$$
 \mathbb E_w|R_{L,K}(B_w)\setminus B_w|_0
 \le 1/(4K^2)+o(1).
$$
Choose $N$ sufficiently large. Since the probability of balanced density is at least $1/40$, conditioning gives a balanced $B$ with boundary at most $11/K^2$. This is at most $2/K$ for $K\ge6$, which suffices for a diagonal sequence. For smaller $K$, use the conclusion at $K=6$ by inclusion.

## What this changes

One can now seek a **single fixed** $K$ for which the above directed graphs have a uniform lower bound for the boundary of sets of densities in $[1/100,1/3]$. The coefficients may include primes other than 2 and 3. The relation still uses only positive slopes and nonnegative smooth translations. Neither negative slopes nor unrestricted subtraction of the shifts is justified. The constants depend strongly on $K$. Taking $K$ to grow at a prescribed rate in $L$ is not justified by the argument.
