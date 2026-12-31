# A simultaneous bound on the sides of digit triangles

Local research draft for Teran Upchurch with OpenAI Codex. Partial result for Erdős #1146. This needs independent checking. No priority claim.

Use [Cinna Davis's triangles](https://itsdavis.com/solved-conjectures/results/erdos-1146-expansion/subspace/) with the constants of [Javi Lopez](https://github.com/Javilop/erdos-1146-digit-changes). Write $c_{iv}$ for $A_i,B_i,C_i$ at $v=2,3,\infty$ respectively. The rational numbers $\xi_i$ are distinct and integral away from 2 and 3. All that is needed here is
$$
 |\xi_i-\xi_j|_v\le 2^{\max(c_{iv},c_{jv})},\qquad
 r_i=-\sum_v c_{iv}>0.
$$
Indeed $A$ is the negative capped 2-adic order, $B$ is the base-two logarithm of the reduced denominator (a power of three), and $C=\log_2(4|a-\xi|)$ for a common $a$.

For a collection $I$ put $P_I=-\sum_v\min_{i\in I}c_{iv}$, the side of its enclosing triangle. Singletons give $P_i=r_i$. For a pair the product formula gives $r_i+r_j\le P_{\{i,j\}}$.

**Claim.** Fix a sufficiently large integer $K$. Among dyadic $b\ge1$, at most $\exp(O(K\log K))$ admit any collection with
$$
 P_I\le 2048 K b,\qquad r_i\ge b,\qquad
 \sum_{i\in I} r_i>P_I+b .
 \tag{1}
$$
There is no common line or separation requirement. The implied constant is effective. The exceptional bands are shared by all arrays.

## A finite inequality

Let $I$ have at least two elements. Suppose weights $w_S\ge0$ on subsets of size at least two satisfy
$$
 \sum_S w_S(|S\cap J|-1)_+\le |J|-1 \quad(\varnothing\ne J\subseteq I).
 \tag{2}
$$
For any supermodular $f$ on subsets of $I$ vanishing on the empty set and singletons,
$$
 \sum_S w_S f(S)\le f(I).
 \tag{3}
$$
Here supermodularity means $f(A)+f(B)\le f(A\cup B)+f(A\cap B)$. It implies monotonicity in this normalization.

Proof by induction on $|I|$. The polytope is compact since $w_S\le1$. Work at a vertex maximizing the left side. If no proper set of size at least two is tight, only the constraint for $I$ can bind apart from nonnegativity. At most one weight is positive, proving the assertion (also the base case).

Otherwise take a proper tight $T$ of size at least two. Restrict to $T$ by replacing each $S$ by $S\cap T$. Contract $T$ to one point $*$ by replacing $S$ by its image in the quotient. Add weights of matching sets and ignore sets of size below two. Both systems satisfy (2). For a quotient test containing $*$ subtract the tight equality for $T$ from the test for its preimage. For other tests use the original constraint. On the quotient use $g(J)=f(J)$ off $*$ and $g(J)=f((J\setminus\{*\})\cup T)-f(T)$ on sets containing $*$. This is supermodular by taking preimages and subtracting the modular correction. For every $S$,
$$
 f(S)\le f(S\cap T)+g(\operatorname{image}(S)).
$$
For $S$ meeting $T$ this is supermodularity, and otherwise it is equality. The two induction bounds sum to $f(T)+f(I)-f(T)$.

## Choosing a subsystem

Take a witness of (1), retaining the shortest initial segment in any order whose sum exceeds the **original** $P_I+b$. Its size is at most $2048K+2$. The enclosing side can only decrease. Call this shortened set $I$ from now on, with $n=|I|$. Define
$$
 m_v=\max_{i\in I} c_{iv},\quad M=\sum_v m_v,\quad
 l_{iv}=(m_v-c_{iv})/b.
$$
Each spread is at most $P_I$ in the original units, since the three deviations of a point from the coordinate minima sum to $P_I-r_i$. Round each $l$ **down** to a multiple $t$ of $1/(12n)$. Define
$$
 D(J)=\sum_v\left(\sum_{i\in J}t_{iv}-\max_{i\in J} t_{iv}\right).
$$
Before rounding, $bD(I)=(n-1)M+\sum_I r_i-P_I$. Rounding costs at most $1/4$ in $D(I)$. Choose $J\subseteq I$ of size at least two maximizing $D(J)/(|J|-1)=D_*$. Thus
$$
 D_*\ge M/b+3/(4(n-1)).
$$
For pairs the quotient is at most $M/b$ even before rounding. So $d=|J|-1\ge2$.

For each $v$ choose a root $s_v$ maximizing $t$ on $J$, resolving ties by largest $l$. Let $\bar t_v$ average the $d$ nonroot entries. Thus $\sum_v\bar t_v=D_*$. On the vector space of $J$-tuples modulo constants use coordinates rooted at a fixed element of $J$. Use the forms $L_{iv}=X_i-X_{s_v}$, $i\ne s_v$, at each of the three places, and the ordinary coordinate forms elsewhere. Take
$$
 B=8192K,\quad Q=2^{Bb},\quad
 \gamma_{iv}=(\bar t_v-t_{iv})/B,\qquad
 \delta=1/(2nB)
$$
with zero weights elsewhere. Each basis is unimodular. The union consists of incidence rows of a graph with one column suppressed. Every full minor is $0,\pm1$, by the spanning tree criterion (expand at leaves). Thus $\Delta_L=H_L=1$ in [Evertse and Ferretti, §2](https://arxiv.org/pdf/1008.2340#page=8). There are at most $4d$ forms, the weights sum to zero at each place and the sum of local maxima is at most $3(2048K)/B\le1$.

For the nonzero difference vector $x$ of the $\xi_i$ in $J$, the twisted height (2.13) satisfies
$$
 H_{L,\gamma,Q}(x)
 \le \prod_v 2^{m_v-b\bar t_v}
 \le 2^{-3b/(4(n-1))}\le Q^{-\delta}.
$$
Indeed $|L_{iv}(x)|_v\le 2^{m_v-bt_{iv}}$ by choice of root, and all outside factors are at most one.

## The exceptional space is zero

Use the weights of subspaces in (2.19) and (2.20) of Evertse and Ferretti. For any subspace $U$ over the algebraic closure of dimension $e$ in the difference coordinates, let $L=U^\perp$ be its annihilator in the space of zero-sum coefficient vectors on $J$. For $S\subseteq J$ let
$$
 f(S)=\dim\{z\in L:\operatorname{supp}(z)\subseteq S\}.
$$
This is supermodular by the dimension formula, and vanishes on singletons. Take the sets $S_v(u)=\{i\in J:t_{iv}\ge u\}$ for $u>0$, weighted by $du/D_*$ across the three places. This is a finite system after combining equal sets. The left side of (2) at $J'\ne\varnothing$ is exactly $D(J')/D_*\le |J'|-1$. By (3),
$$
 \sum_v\int_0^\infty f(S_v(u))\,du\le D_*(d-e).
$$
The rank on $U$ of the nonroot forms with $t_{iv}\ge u$ is $(|S_v(u)|-1)_+-f(S_v(u))$, since a nonempty level set contains its root. At each place choose an independent basis on $U$ greedily in decreasing $t$. Its summed $t$ is the integral of this rank, as the chosen forms span at every level. Across the three places the total is at least $dD_*-(d-e)D_*=eD_*$. Hence the minimum summed weight of bases on $U$ is at most $(eD_*-eD_*)/B=0$. This holds for every $U$. The zero space therefore attains the maximal ratio in (2.21) and has minimal dimension among maximizers.

## Counting scales

Apply [Evertse and Ferretti, Theorem 2.3](https://arxiv.org/pdf/1008.2340#page=12) with $R=4d$ (or $4d+1$). Outside $Q<d^{1/\delta}$ there are at most $\exp(O(K))$ intervals $[Q_j,Q_j^{\omega_0})$ with $\omega_0=O(K^2\log K)$ that can contain such a $Q$. Since $\log_2 Q=Bb$, each interval accounts for $O(\log K)$ dyadic $b$. The initial interval also costs $O(\log K)$ such $b$.

There are only $\exp(O(K\log K))$ possible systems. Indeed $n=O(K)$, the entries $t$ have $O(Kn)$ possible values, and there are $3n$ of them. Choosing $J$ and roots costs at most $2^n n^3$. No bound on the actual positions of the exceptional intervals is used. This proves the claim.
