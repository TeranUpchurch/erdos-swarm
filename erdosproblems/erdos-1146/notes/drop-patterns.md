# A reverse-direction test using patterns of large drops

Research draft for Teran Upchurch with OpenAI Codex. The test below separates a question about the orientation of the smooth shifts from the question of expansion with both orientations. Neither question is settled here.

Let $h=h_k\to0$, $R=\lfloor1/(16h)\rfloor$, $b=R$ and $L=2^{k-b}$. Take the balanced distance in [vertex distance](vertex-distance.md) at order $2^k$, truncated at $R$. Average it on fibers modulo $L$ to obtain $f$ on $G=\mathbb Z/L$. As in [product union](product-union.md), $\operatorname{Var}f\gg R^2$ since $h=o(h_b)$ by the [Davis bound](https://itsdavis.com/solved-conjectures/results/erdos-1146-expansion/subspace/). Its values are in $[0,R]$, and $f(x+s)-f(x)\le1$ for every projected smooth shift through $2^k$.

For dyadic integers $t$ from 1 through $R$, let $d_t$ be the largest size of a point set on which the family
$$
 \mathcal D_t=\{\{x:f(x)-f(x+s)\ge t\}:s\in S(L)\}
$$
realizes every subset by intersection (the VC dimension). Put $V=\sum_t t d_t$. Let $h^\pm_L$ denote normalized expansion at **order** $L$ by $S(L)\cup(-S(L))$. Then
$$
 h^\pm_L\ll \frac{\sqrt{1+V}}{R}. \tag{1}
$$
In particular if symmetric expansion stays bounded below then $V\gg R^2$ and some $d_t\gg R$. The same conclusion holds even when discarding all thresholds below any fixed constant, with constants in the resulting bound allowed to depend on that cutoff. Thus for some threshold there must be a list of order $R$ points such that one smooth shift can prescribe exactly which of the points have a large drop, for every prescription. The points may depend on the threshold.

## Sampling estimate for small sets

For a finite family of subsets of measure at most $e^{-a t}$, on a finite probability space, and $n$ independent samples, let $M$ be the largest number of hits in any member. Here $a>0$ is fixed, $t\ge1$, and $d$ is the VC dimension. We claim
$$
 \mathbb E M\ll_a d+n e^{-a t/4}. \tag{2}
$$
If $d=0$ all sets agree and this is immediate. We may assume $1\le d\le n$ and $t$ sufficiently large, the other cases following from $M\le n$.

Take $N=\lceil n e^{a t}\rceil$ samples and distinguish the first $n$. If $M\ge m$, choose a witness from those first samples. With conditional probability at least half the remaining samples have at most $2N e^{-a t}$ hits in the witness. The whole witness then has at most $n+2N e^{-a t}\le3N e^{-a t}$ hits. By exchangeability the first $n$ positions can be selected uniformly without replacement from the $N$ positions. The number of traces on those $N$ positions is at most $(eN/d)^d$. Indeed the trace count is at most $\sum_{j=0}^d\binom Nj$ by induction deleting one position, since the traces admitting both choices there form a class of dimension at most $d-1$. Weight the binomial sum by $(d/N)^j$ to get the numerical bound. Repeated sample values cannot increase the dimension.

For each small trace, the probability that at least $m$ of the first $n$ positions hit it is at most $\binom nm(3e^{-a t})^m$ by a union bound. Hence
$$
 \Pr(M\ge m)\le 2(eN/d)^d(3en e^{-a t}/m)^m.
$$
For $m\ge 20(d+n e^{-a t/4})$ and sufficiently large $t$, the second factor raised to $m$ is at most $e^{-atm/2}$. Also
$$
 d\log(eN/d)\le (at+\log(2e))d+d\log(n/d)
 \le (5at/4+\log(2e))d+n e^{-at/4}
$$
by $\log u\le u$. The probability is thus at most $2e^{-atm/4}$. Summing the tail proves (2).

## Translating a distance many times

Each drop set at threshold $t$ has density $O(e^{-a_0t})$ for an absolute $a_0>0$. For $t\ge8$ apply the marked-interval argument of [distance](distance.md) with $\ell=\lfloor t/8\rfloor$. All the required shifts $2^i s$ through $i=\ell$ are present after projection. The mean negative part of each increment is at most one by zero mean and the one-sided bound. For bounded $t$ use the trivial hit count $n$ directly.

For independent uniform $u_1,\ldots,u_n$ set $g(x)=\sum_i f(x+u_i)$. Its forward increments are at most $n$. At fixed $x$ the maximum downward increment over all $s$ is at most
$$
 n+2\sum_t t\max_{D\in\mathcal D_t}\#\{i:x+u_i\in D\},
$$
by dyadic grouping. Its expectation is $O(n+V)$ by (2). Discarding thresholds below a fixed constant only changes the implied constant on $n$.

By integration over sublevel sets of $g$, the symmetric expansion constant times $\tfrac12\mathbb E_{x,y}|g(x)-g(y)|$ is at most the mean over $x$ of the largest increment in either direction from $x$ (use the negative of the minimum difference from $x$ for sublevels). Its expectation over translations is $O(n+V)$.

For uniform $z$, the mean square of $f(w)-f(w+z)$ averaged over $w$ is $\gg R^2$ for a positive fraction of $z$, by the variance identity and bounded range. For each such $z=y-x$, $g(x)-g(y)$ is a sum of independent centered variables with variance of the sum $\gg nR^2$ and fourth moment $O(n^2R^4)$ by expansion. Hölder gives expected absolute value $\gg R\sqrt n$. Average over $x,y$ and choose $n=1+V$ to obtain (1). Finally $\sum_t t\le2R$ gives the shattering conclusion.

The estimate does not exclude the required patterns for actual smooth shifts. Nor would symmetric small expansion alone decide the original issue in the absence of the initial hypothesis $h_k\to0$. A separate symmetric obstruction and a bound on the patterns would together suffice for a positive result.
