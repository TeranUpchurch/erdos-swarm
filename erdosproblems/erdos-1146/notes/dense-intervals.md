# Packing nearly the whole group with one prescribed signed length

Research draft for Teran Upchurch with OpenAI Codex. This uses [interval projection](interval-fold.md) to compare the reflected deficits at nondivisor orders and growing depth. The same large-order maximum set works for all choices of the smaller order. The estimate needs no assumption on the expansion of a removed subgroup.

Let $N=2^k$, $m,r\ge1$ and $L=B-A>0$ with $A,B\in rS_N$ as integer sums. Suppose $B\le N/(8(m+2))$. For $0<\eta<1/4$ suppose $\eta L\ge\sqrt N$. Then for some absolute constant $C$ and all sufficiently large $k$, an integer
$$
 t\le C\left(r\log(2m)+1+\frac{\log(N/(\eta L))}{\log k}\right)
$$
suffices for
$$
 D_{m+t}(N)\ge \left(1-\frac{A+(m+1)B+2L}{N}-\eta\right) D_m(L). \tag{1}
$$
In particular if $m\to\infty$, $mB=o(N)$, $r\log(2m)=o(m)$ and $\log(N/L)=o(m\log k)$ with $L\ge N^{2/3}$, the relative loss and relative depth change both tend to zero. Take $\eta=1/k$.

## A net of positive sums

Every integer $0\le x\le N$ can be approximated from below with error at most $\eta L$ by a sum of at most
$$
 u=\left\lceil C_1\log(N/(\eta L))/\log k\right\rceil
$$
smooth terms through $N$. For completeness, when the current remainder $y$ exceeds $\eta L$, use $\beta=\log_2 3$ and $Q=\lfloor k/8\rfloor$. The fixed-base [Matveev estimate, Theorem 2](https://arxiv.org/pdf/1707.07519#page=4) gives $\|q\beta\|\gg q^{-C_2}$ for integers $q\ge1$ by applying it to $3^q2^{-p}-1$ at a nearest integer $p$ and using the mean value theorem. Dirichlet gives a reduced $p/q$ with $q\le Q$ and $|\beta-p/q|\le 1/(qQ)$, so $q\gg Q^{1/C_2}$. The first $q$ multiples of $\beta$ have circular gaps at most $1/q+2/Q$ by comparison with the rational grid. Choose $0\le j<q$ just below the fractional part of $\log_2 y$ in cyclic order, meaning that $j\beta$ modulo one lies there. With $i=\lfloor\log_2 y-j\beta\rfloor\ge0$ this subtracts $2^i3^j\le y$ leaving at most $k^{-c}y$ for some absolute $c>0$ and large $k$. Iteration proves the net assertion.

## Correcting negative wraps

Set $a_0=A+(m+1)B$. Start intervals at $a=a_0+c$ with $c$ one of the sums in the net. In addition to the cost of $2c$, the required corrections from interval projection have the form
$$
 2a_0+jL=(2-j)A+(2m+2+j)B,\qquad 1-m\le j\le1 .
$$
Both coefficients are nonnegative and at most $2m+3$. Binary expansion of each coefficient expresses this in at most $2r(1+\lfloor\log_2(2m+3)\rfloor)$ smooth terms. Each term is at most $N$ by the bound on $B$. Use two copies of each summand of $c$ for $2c$. Thus it suffices to take $t=2u+2r(1+\lfloor\log_2(2m+3)\rfloor)$. Every endpoint itself is also a sum of at most $t/2$ terms after increasing $t$ if necessary. Indeed $a+L=(m+2)B+c$ and $a=A+(m+1)B+c$ use at most $u+r(2+\lfloor\log_2(m+2)\rfloor)$ terms each. Increase $t$ to twice this latter bound if larger.

Pack disjoint intervals from these starts. Begin at $a_0$. After an interval ends at $b$, if $b+L+\eta L\le N$ choose a net point below $b+\eta L-a_0$ within $\eta L$ and add $a_0$ for the next start. The net argument also works for real targets by the same proof. The gaps total at most $\eta N$, and the final remainder is shorter than $2L$. On each chosen interval the deficit count is at least $L D_m(L)$ by the correction calculation. Each gap, including the initial and final remainders, has nonnegative deficit count since the sum of its endpoints lies in $tS_N$ and reflection in their sum minus one preserves the gap. Summation gives (1).

This controls a wide range of signed smooth differences. For a full proof one must still find orders in this range whose deficit cannot be small, or control losses over further reductions. A generic integer need not have the required short representation.
