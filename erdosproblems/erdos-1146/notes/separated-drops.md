# Prescribed thresholds with a gap on both sides

Research draft for Teran Upchurch with OpenAI Codex. This gives a margin version of [random shattering](random-shattering.md). The terminology of partial concepts is discussed by [Alon, Hanneke, Holzman and Moran](https://web.ics.purdue.edu/~hanneke/docs/2021/partial-concepts.pdf). The counting argument is included here.

Under the same symmetric expansion hypothesis, choose any $K=K(R)$ with $C\log R\le K=o(R)$ for a sufficiently large absolute $C$. With probability bounded below in terms of $\delta$, a sample of $N=R^4$ uniform independent points contains
$$
 d\gg_\delta R/(K\log R)
$$
points such that every binary pattern on them is realized by a **single** $s\in S(L)$ with
$$
 f(x)-f(x+s)\ge K\quad\text{at ones},\qquad
 f(x)-f(x+s)<K/2\quad\text{at zeros}.
$$
At $K=C\log R$ the dimension is at least of order $R/\log^2 R$. The gap at every selected point is at least $K/2$. Thus a function uniformly within $K/10$ of $f$ still admits the same threshold patterns at $3K/4$.

## Many conflicting partial patterns

Take the $\rho$ of (1) in random shattering and $n=\lfloor(\rho R/(4K))^2\rfloor$. The clipped coarea proof of (1) applies directly since $n<\rho R\sqrt n$. With probability at least $\rho$ one label gives total drop exceeding $\rho R\sqrt n$. The terms below $K$ contribute at most $nK\le\rho R\sqrt n/4$. Hence at least $m=\lfloor\rho\sqrt n/2\rfloor$ of the first $n$ points have drops at least $K$ for that label. Choose a witness using those points alone. By the tail bound of [drop patterns](drop-patterns.md), the probability that any remaining point has drop at least $K/2$ for that witness is $O(N e^{-aK/2})=o(1)$ with $C$ sufficiently large.

Condition on all $N$ points, then select the distinguished $n$ positions uniformly. By exchangeability, with probability at least $\rho/4$ over the sample, a fraction at least $\rho/4$ of the $n$-subsets have such a witness with low drops everywhere outside the subset. Greedily retain good subsets with pairwise intersection less than $m$. Each retained subset excludes at most a fraction
$$
 \binom nm(n/N)^m\le(en^2/(mN))^m
$$
of all subsets. Since $m\asymp_\delta\sqrt n$ and $n\le R^2$, this is at most $(O_\delta(1)/R)^m$. Thus there are at least $\exp(c_\delta m\log R)$ retained subsets for large $R$.

Write one partial word per witness, using 1 for a high drop, 0 for a low drop, and a star otherwise. Two retained words have opposite definite bits somewhere since each has at least $m$ ones inside its own subset and is zero outside it.

## Counting with stars

Suppose $M\ge2$ partial words on $N$ positions are pairwise conflicting in this sense. A coordinate has at least $M(M-1)/(2N)$ conflicting pairs, by summation. Restricting to definite zeros there or to definite ones gives two subfamilies each of size at least $M/(4N)$. Repeat on each child, producing a complete binary tree of depth at least $\lfloor\log M/\log(4N)\rfloor$ with nonempty leaves.

The number of subsets shattered using definite bits at a node is at least the sum of the corresponding counts for its two children. Indeed any subset shattered on either side is shattered at the parent, and those shattered on both sides can also be augmented by the splitting coordinate. Neither child can shatter a subset containing that coordinate. Thus the root shatters at least as many subsets as the number of leaves. If its maximum shattered size is $d$, the number is at most $\sum_{j=0}^d\binom Nj\le(eN)^d$ for $d\ge1$. Apply this to the retained words. Even when the displayed floor gives zero there are two conflicting words and hence $d\ge1$. It follows that $d\gg_\delta m/\log R$ as claimed.

The obstruction is conditional. A proof excluding this kind of separated shattering for smooth shifts would reduce the search for a negative answer to the symmetric case. It would not establish a uniform gap by itself.
