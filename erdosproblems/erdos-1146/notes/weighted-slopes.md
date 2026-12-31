# Quantitative rational slopes together with long smooth intervals

Research draft for Teran Upchurch with OpenAI Codex. This strengthens [the fixed-coefficient reduction](rational.md) and [the projected smooth relation](projected-affine.md). The extra primes use a weighted set of exponent vectors, followed by one common threshold.

Suppose the dyadic minima $h=h_k$ tend to zero. Fix $0<c<1/3$ and any fixed $C>0$. Put $H=\lfloor h^{-c}\rfloor$ and $J=\lceil h^{-C}\rceil$. Then at orders $L=2^{k-o(k)}$ there are sets of density between $1/40$ and $1/3$ for which the union of all the destinations
$$
 qy=px+s\bmod L,\quad x\in B,\qquad
 p,q\in\{n2^i3^j:1\le n\le H,\ 0\le i,j\le J\},\qquad s\in H S(L)
$$
has gain $O_{c,C}(1/\log H)$. Every inverse branch is included. The denominator and numerator choices are independent. The conclusion includes all positive integer slopes through $H$ simultaneously.

## Choosing the extra prime factors

Use coordinates indexed by the $d\le H$ primes from five through $H$, put $l=\lceil\log_2 H\rceil$, $w=l^2$, $K=20wl$. Every allowed nonsmooth part has a nonnegative exponent vector of $\ell^1$ norm at most $l$. We need a finite nonempty set $F$ of vectors in $[-K,K]^d$ with
$$
 |F+\{v\in\mathbb Z^d:\|v\|_1\le2l\}|\le (1+O(1/l))|F|.
$$
On the integer lattice take $f(v)=\exp(-\|v\|_1/w)$, and truncate it to zero outside the cube to get $f_0$. At most $2d\exp(-K/w)$ of the total mass is lost by the geometric tail in each coordinate. The maximum of shifted $f_0$ over the indicated ball is at most $e^{2l/w}f$ pointwise. Integrate cardinalities of the strict upper level sets over positive thresholds. The integral for the enlarged sets is at most $1+O(1/l)$ times the original one, so some nonempty level works. This is a single set of exponents working simultaneously for all changes, including decreases.

Translate $F$ by the constant vector $K+l$ in each coordinate. Denote the corresponding set of products of prime powers by $P$. Every product is divisible by the part supported on these primes of every $n\le H$. Its binary length is at most
$$
 B_0=1+H(2K+l)l=O(Hl^4).
$$
The products after multiplying and dividing by the respective nonsmooth parts belong to a common family of size at most $(1+O(1/l))|P|$. Unique factorization applies, and all adjusted coordinates are nonnegative.

## The smooth factors and group size

Put $a=J+l$, $t=al$ and use
$$
 \mathcal M=\{2^i3^j u:a\le i,j<a+t,\quad u\in P\}.
$$
Every $m\in\mathcal M$ is divisible by every allowed $p$. All $mq/p$ lie in an outer family containing $\mathcal M$ of size $(1+O(1/l))T$, where $T=t^2|P|$. This follows by enlarging both smooth intervals to $[0,t+2a)$ and using the exponent ball above. Also $\log(2T)=O_{c,C}(H\log(2l))$ by the cube bound.

Take $d_0=B_0+4(a+t)+2$, $b=2d_0$, $L=2^{k-b}$. Then $\max\mathcal M<2^{d_0}$, so every difference of distinct original multipliers has binary valuation below $d_0$ as well. Both exponents $d_0,b$ grow at most polynomially in $1/h$. The [Davis estimate](https://itsdavis.com/solved-conjectures/results/erdos-1146-expansion/subspace/) gives $b=o(k)$ and $h_b,h_{d_0}\ge h^{o(1)}$. Finally for an allowed $s$, $(m/p)s$ is in $rS(2^k)$ with $r=H B_0$. Indeed expand only the residual nonsmooth part of $m/p$ in binary. Each positive resulting summand is smooth and at most $(m/p)L<2^k$. In particular
$$
 \varepsilon=r h\log(2T)\ll_{c,C} h H^3 l^4\log(2l)
     =o(\min(h_b,h_{d_0},1/l)).
$$

## Projection and selection

Repeat the proof of [projected affine relations](projected-affine.md) using $T$ in place of $t^2$ for the number of tests, $d_0$ for the class depth, $b$ for the projection depth and $r$ for the enlargement depth. To spell out the needed estimates, exponential thinning with product length a sufficiently large constant times $\log(2T)$ gives a seed of density at most $1/(16T)$ and relative gain $O(\varepsilon)$ at depth $r$. A union of translates makes its density $u$ between $1/(8T)$ and $3/(16T)$. Projection at one threshold in $[1/4,3/4]$ gives $V$ of density $v=(1+o(1))u$ with projected depth-$r$ gain $O(u\varepsilon)$. The projection error in density is $O(u\varepsilon/h_b)$.

Trimming to the ceiling of the mean count in each class modulo $2^{d_0}$ loses $O(u\varepsilon/h_{d_0})=o(u)$. The rounding allowance in conditional density $2^{d_0}/L$ is $o(u)$ since $\log T\le d_0\log 2$ and $d_0=o(k)$. The uniform shift $z$ and the union $B_z=\{x:z+mx\in V\text{ for some }m\in\mathcal M\}$ therefore give balanced density with probability bounded below, by the same second moment calculation on the trimmed subset. The event of a new destination implies $z+(mq/p)y$ belongs to the enlargement. The expected gain is bounded by
$$
 T\cdot O(u\varepsilon)+O(T/l)\cdot O(u)=O_{c,C}(1/l).
$$
As before this controls all branches on one common set of destinations. Choose a balanced realization by Markov's inequality.

The argument still leaves $H$ small compared with the binary dimension $k$. A proof requires ruling out these simultaneous relations or using them to construct a global counterexample.
