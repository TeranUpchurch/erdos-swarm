# Simultaneous comparisons using diminishing returns

Use the minimizing pair and normalization of [transport](transport.md), including its inequality (5). For a point outside $X$ record the set of labels $J_X(v)=\{s\in S\setminus\{0\}:v-s\in X\}$. Define $J_Y$ similarly. Let $F$ be any nonnegative increasing submodular function on label sets, zero on the empty set. Thus adding one label has nonincreasing marginal value as the prior set grows. Define
$$
 a=N^{-1}\sum_{v\notin X} F(J_X(v)),\qquad b=N^{-1}\sum_{v\notin Y} F(J_Y(v)).
$$
Then
$$
 R'b-Ra\le\mu\epsilon b .
$$
In particular the error is relative to the observed second-layer statistic. This includes vector-space dimension over any field, even with repeated vectors, as well as capped label counts. All label assignments must be fixed across points.

## Proof with an order-dependent improvement

Insert labels in any order. At insertion of $s$, let $I$ be the earlier labels and $D_s(A)=F(A\cup\{s\})-F(A)$ for $A\subseteq I$. For $t>0$ let $a_{s,t}$ be the density of points in $(X+s)\setminus X$ with $D_s(J_X(v)\cap I)\ge t$. Define $b_{s,t}$ using $Y$. Their integrals summed over insertions are $a,b$ by telescoping.

Remove the counted points from $X+s$ and $Y+s$ respectively. The remaining first set plus $S$ lies in the remaining second set. Indeed a remaining point either belongs to $X$ or has marginal below $t$. Adding any allowed shift maps the first case into $Y$, and in the second case every earlier active label persists in the destination pattern, so the marginal stays below $t$. Applying (5) with deviations $-a_{s,t},-b_{s,t}$ gives
$$
 R'b-Ra\le\mu\sum_s\int a_{s,t} b_{s,t}\,dt.
$$
Every $a_{s,t}$ is at most $\epsilon$ since $X+s\subseteq Y$. This proves the assertion.

## Consequence for transported edges

For a record with the first-to-second layer flow of [transport](transport.md), $J_X(e)\subseteq J_Y(e+s)$ on an edge. The transported mass weighted by the increase in $F$ is at most
$$
 b-\rho a+20\mu\epsilon^2 F(S\setminus\{0\})
 \le \mu\epsilon b/R'+20\mu\epsilon^2 F(S\setminus\{0\}).
$$
Here the source shortage is charged at the maximum value, and destination capacity is one. For vector rank, the edge label $s$ is in the destination pattern, so a label outside the source span costs at least one. This controls the mass of such edges for any fixed representation. The challenge is choosing a low-dimensional representation where many edges have labels outside that span. High rank alone incurs a proportional error.

[Exact checks](check_rank_compare.py) cover uniform and binary vector ranks in two orders on small minimizing pairs with nonempty exterior. Separately [binary comparisons](check_binary_comparison.py) exhaust nonconstant indicator functions modulo rotation through order 16. The smallest one-step ratio of [translated sorting](translate-sort.md) there is 1 for smooth labels and 16/25 for binary labels. These finite results give no uniform bound.
