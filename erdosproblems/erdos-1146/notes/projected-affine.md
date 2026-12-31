# Long smooth multiplier intervals with all inverse branches on the full problem

Working draft for Teran Upchurch with OpenAI Codex. This combines [exponential thinning](exponential.md) and projection before taking dilates. It extends [long intervals of unit multipliers](long-dilates.md) to the full dyadic problem and improves the range in [the affine window](affine.md).

Use $h_j$ for the minimum normalized expansion on $\mathbb Z/2^j$ by $S(2^j)$, including zero. Suppose $h=h_k\to0$. Take positive integers $t\to\infty$, $r\ge1$, $0\le a\le t/4$, with $k\ge 12t$. Put $b=6t$, $d=3t$, $L=2^{k-b}$. Require
$$
 \varepsilon=r h\log(2t)=o(\min(h_b,h_d)),\qquad a=o(t).
$$
There is a set $B\subseteq\mathbb Z/L$ of density between $1/40$ and $1/3$ such that the union of **all** destinations
$$
 2^{i'}3^{j'}y=2^i3^j x+s\bmod L,\qquad x\in B,\quad
 0\le i,j,i',j'\le a,\quad s\in rS(L)
$$
has gain at most $O(\varepsilon+a/t)$ in density. No solution branch is discarded. The main point is that inversion on a nonunit is avoided. The shorter-order constants enter the hypotheses only.

For instance for any fixed $C>0$ take $t=\lceil h^{-C}\rceil$. The [subpolynomial expansion estimate of Davis](https://itsdavis.com/solved-conjectures/results/erdos-1146-expansion/subspace/) gives $h_b,h_d\ge h^{o(1)}$ and ensures $k\ge12t$ eventually. One may then take $r=\lfloor h^{-1/2}\rfloor$ and $a=\lfloor th^{1/4}\rfloor$ when $C>1/4$. The resulting error is $O(h^{1/4})$. This still allows the exponents to be a vanishing fraction of $k$.

## A seed on a quotient with extra shifts

Use the depth-$r$ version of exponential thinning with product length a sufficiently large constant times $\log(2t)$. It gives a seed of density at most $1/(16t^2)$ and relative gain $O(\varepsilon)$ at depth $r$. Take a union of translates to reach density $u\in[1/(8t^2),3/(16t^2)]$. At each step a translate adds at least half the seed density by averaging, and the gain of the union is at most the sum of the separate gains. Denote the union by $U$ and its enlargement by $Y=U+rS(2^k)$.

Over residues modulo $L$ take conditional densities $p_z,q_z$ of $U,Y$. Within each fiber the multiples of $L$ give the entire order-$2^b$ problem, so
$$
 \mathbb E p_z(1-p_z)\le \mathbb E(q_z-p_z)/h_b\ll u\varepsilon/h_b=o(u).
$$
For each $\theta\in[1/4,3/4]$ the set $V=\{p_z>\theta\}$ has density $v=u+o(u)$, since the pointwise rounding error is at most $4p_z(1-p_z)$. Every projected shift in $rS(2^k)$ maps its input fiber bijectively to its output fiber, so $V+rS(2^k)\bmod L$ lies inside $\{q_z>\theta\}$. Integrating the threshold cost gives a choice with gain $O(u\varepsilon)$. Here and below the larger shifts are retained on the quotient.

## Trimming for nonunit collisions

Write $v_c$ for the conditional densities of $V$ modulo $2^d$. For a uniform threshold on $[0,1]$, let $p$ be the density of classes above the threshold. Their expanded set at order $2^d$ is contained in the corresponding threshold set for the enlarged densities, by the same fiber bijection. Thus $h_d\int p(1-p)\ll u\varepsilon$. The integral equals half the mean absolute difference of two independent copies of $v_c$. Jensen therefore gives
$$
 \mathbb E_c |v_c-v|\ll u\varepsilon/h_d .
$$
Trim each class down to at most $\lceil v L/2^d\rceil$ members when necessary. The density discarded is $O(u\varepsilon/h_d)=o(u)$. With $k\ge12t$ we have $2^d/L\le 2^{-3t}$. The resulting $W$ has density $w=(1+o(1))u$ and every class modulo $2^d$ or a divisor has density at most $v+2^{-3t}=(1+o(1))w$. We use this auxiliary set just for estimating density.

## Union and all branches

For uniform $z\bmod L$ let
$$
 \mathcal M=\{2^i3^j:a\le i,j<a+t\},\qquad
 B_z=\{x:\exists m\in\mathcal M,\ z+mx\in V\}.
$$
For its smaller version $B'_z$ formed using $W$, each test has mean density $w$ over $z$. At fixed $z$ its density is at most $(1+o(1))w$ by the class bound for the image of multiplication by $m$. For distinct $m,m'$ the valuation of $m-m'$ is at most $d$ for large $t$. For different binary exponents take the smaller one. For equal exponents use $v_2(3^l-1)\le2+v_2(l)$ for $l>0$. Under independent uniform $x,z$, the variables $z+mx$ and $(m'-m)x$ are independent with the second uniform on the corresponding subgroup. Thus the mean intersection is at most $(1+o(1))w^2$. Inclusion-exclusion gives
$$
 \mathbb E_z |B'_z|_0\ge t^2w-\binom{t^2}{2}(1+o(1))w^2>1/12
$$
eventually, and each smaller density is below $1/4$. Moreover $\mathbb E_z |B_z\setminus B'_z|_0\le t^2(v-w)=o(1)$. Thus $B_z$ has density between $1/40$ and $1/3$ with probability bounded below.

Write $p=2^i3^j$, $q=2^{i'}3^{j'}$ in the claimed relation. A witness $m$ for $x$ is divisible by $p$ as an integer. Multiplying the equation by $m/p$ gives
$$
 z+(mq/p)y=z+mx+(m/p)s\bmod L .
$$
Each summand in the last term is smooth through $2^k$ or zero since $m\le6^{a+t}\le2^{6t}$. The new multiplier lies in the box with both exponents in $[0,t+2a)$. Its difference from the original box has at most $4at+4a^2$ labels. For a destination outside $B_z$, an original label must hit the enlargement outside $V$, or an additional label must hit the enlargement. The expected total gain is therefore
$$
 O(t^2 u\varepsilon+(at+a^2)u)=O(\varepsilon+a/t).
$$
This counts the union over all relations without paying for the number of preimages. Markov and the positive probability of density at least $1/40$ give the claim.

## Remaining issue

For $r\to\infty$ and $a\to\infty$ this gives a common exceptional set for increasing families of simultaneous relations. Showing expansion for one fixed such family would suffice. The construction does not establish such expansion.
