# Long gaps in binary and ternary slopes

Research draft for Teran Upchurch with OpenAI Codex. This extends [weighted slopes](weighted-slopes.md) to additive combinations of powers far apart. It uses [product union](product-union.md). There is no contradiction yet.

Suppose $h=h_k\to0$. Fix $0<c<1/11$, $H=\lfloor h^{-c}\rfloor$, $t=\lceil\log(2H)\rceil$, and choose **any** smooth integer $X\ge2$. Define
$$
 \mathcal A=\{u+vX^i:0\le u,v\le H,\ u+v>0,\ 1\le i\le H\}.
$$
Put $D=|\mathcal A|$, $K=\lceil10t\log(2D)\rceil$, $d=1+\lceil (2K+1)D(\log_2(2H)+H\log_2 X)\rceil$. Assume $2d<k$ and $h\le c_* h_d$ with the constant of product union. At order $L=2^{k-d}$ there is a set $B$ of density between $1/10$ and $1/2$ for which all destinations from $B$ under
$$
 qy=px+s\pmod L,\qquad p,q\in\mathcal A,\qquad s\in H S(L)
$$
together have gain $O(1/\log(2H))$. This includes every inverse branch.

In particular $\log X$ can grow like any fixed power of $1/h$ by the [Davis lower bound](https://itsdavis.com/solved-conjectures/results/erdos-1146-expansion/subspace/) $h_j\ge j^{-o(1)}$. The order condition also permits other gaps whenever the smaller-order comparison holds. The choice of $B$ depends on $X$.

## Multiplicities of labels

Index the factors in $\mathcal A$ by $a$. The exponent box $[1,t]^D$ gives a multiset of integers $m=\prod a^{e_a}$, each divisible by every $p$. Do not just count distinct products. Different vectors can represent the same integer. For fixed $p,q$ the change of exponents is $-1_p+1_q$, of $\ell^1$ norm at most two. Enlarging a box by all such changes would cost too much in high dimension. Use the following replacement.

Take integer vectors in $[-K,K]^D$ with $K=\lceil 10t\log(2D)\rceil$, weight $\exp(-\|v\|_1/t)$, and translate exponents by $K+1$. As in weighted slopes, the untruncated mass lost to the cutoff is at most $2D e^{-K/t}$. The maximum over all length-two changes of the truncated weight is bounded by $e^{2/t}$ times the untruncated weight. Thus a nonempty upper level $F$ of translated vectors has a common enlargement $F^+$ by all these changes of size at most $(1+O(1/t))|F|$.

For each positive integer $m$ let $n_m,n_m^+$ be its multiplicities in the two families. Since each fixed change of exponents is injective, $n_{mq/p}^+\ge n_m$ whenever $n_m>0$. Sum cardinalities of the integer levels $\{m:n_m\ge j\}$ and their enlarged counterparts over $j\ge1$. Some nonempty original level has outer size at most $(1+O(1/t))$ times its own. These two **sets** meet the ratio requirement of product union.

## Cost of the expansion

Every original label is below $2^d$. The number $T$ of distinct original labels at our level satisfies $\log(2T)=O(D\log(2K+2))$.

Put $E=(2K+1)D$. For every original label choose any exponent representation in $F$, remove the factor $p$, and expand as a polynomial in $X$. The degree is at most $EH$ and the sum of its nonnegative coefficients is at most $(2H)^E$. Expand each coefficient in binary. This gives at most
$$
 (1+EH)(1+E\log_2(2H))
$$
smooth terms, independently of the gap $\log X$. Each term is at most $m/p$, hence after multiplying by a smooth shift through $L$ it is at most $2^k$. Set $r$ to the ceiling of $H$ times the displayed bound. Since $D=O(H^3)$ and $K=O(\log^2(2H))$,
$$
 rh\log(2T)\ll hH^{11}\log^6(2H).
$$
This is $o(1/t)$ by the choice of $c$. Apply product union with $b=d$.

The relation contains the map $x\mapsto x+X^i x$ along with both of its individual summands as slopes. It also includes independent choices of an exponent in the numerator and denominator. The proof does not extend this quantifier to all choices of the common base $X$ on one set.
