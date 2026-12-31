# Why the rank test needs global information

Fix one destination with incoming edge probabilities $p_i$, source patterns $J_i\subseteq K$ and destination pattern $K$. The largest expected increase of any normalized increasing submodular test $F$ with $F(\varnothing)=0,F(K)=1$ is exactly
$$
 \max_{t\in K}\Pr[t\notin J_i].
$$
Indeed order $K$ arbitrarily and let $w_t$ be the successive marginal increases. They are nonnegative with sum one. Inserting just $J_i$ in the same order gives $F(J_i)\ge\sum_{t\in J_i}w_t$ by diminishing returns. The maximizing singleton indicator attains the bound. This is a local optimization. The [comparison theorem](rank-compare.md) uses one test shared by all destinations.

## Actual smooth shifts with small local optimum

Take $N=2^k$ with $k\ge 12$ and the usual $S$ reduced modulo $N$. Use destination zero and $X=G\setminus(-S)$, $Y=X+S$. Then $Y=G\setminus\{0\}$. Indeed a missing point would translate $-S$ into itself, hence stabilize it. Every nontrivial subgroup contains the half-turn, so test the member 3. The odd number $3+N/2$ is greater than one and not divisible by 3. Thus the half-turn cannot stabilize $S$. In particular zero is in the second layer with $K=S\setminus\{0\}$.

Use sources $-s_i$ with $s_i=2^{8i}$, selected below, equally weighted. All lie in the first layer and all doubles are allowed. The missing labels at source $i$ are precisely $t\in K$ with $t+s_i\in S$ modulo $N$. We select indices making these missing sets disjoint.

To avoid wrapping, restrict the test to sources whose powers are smaller than the smallest positive gap from $N$ to a smooth number below $N$.

More precisely choose an increasing sequence of $k$ for which $2^k$ exceeds every smaller smooth number by at least $2^{\lfloor k^{1/3}\rfloor}$. Such a sequence exists by the following elementary count. For $K_0\le k\le 2K_0$ a pair $2^a3^b<2^k$ within $2^{\lfloor k^{1/3}\rfloor}$ must have $a\le(2K_0)^{1/3}$ by divisibility. The resulting $3^b$ is relatively within $2^{(2K_0)^{1/3}-K_0}$ of $2^{k-a}$. There is at most one distinct value of $k-a$ with this property for large $K_0$ if two such exponents differ by at most $K_0/2$: division would give a positive power of three at absolute distance below one from a positive power of two. Splitting the range into four intervals therefore leaves only $O(K_0^{1/3})$ excluded values of $k$. Use only $8i<\lfloor k^{1/3}\rfloor$ on this sequence.

Now no sum reaches $N$. For $t=2^a3^b$ with $b>0$ and $a\ne8i$, the odd part of the sum exceeds one and is not divisible by 3. For $b=0$ and unequal exponents we need $1+2^{|a-8i|}=3^c$. The only possible gaps are one and three. For a gap at least three reduction modulo eight forces even $c$, and the two factors $3^{c/2}\pm1$ must be consecutive even powers of two, hence 2 and 4. Gap two gives 5. Thus each missing label has $|a-8i|\le3$ for a unique possible index. Each $s_i$ is itself missing, proving the optimum equals the reciprocal of the number of selected indices.

This is a local example only. It makes no assertion of optimal expansion, full supply at other destinations or recurrence through many layers.
