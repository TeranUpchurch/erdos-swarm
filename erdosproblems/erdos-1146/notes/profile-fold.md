# A simultaneous projection for several depths of the reflected graph

Working draft for Teran Upchurch with OpenAI Codex. For an order $N$ write $S_N$ for zero and the smooth steps through $N$. Let $\alpha_j(N)$ be the maximum density of $A$ with $(A+A+1)\cap jS_N=\varnothing$ modulo $N$, and put $D_j(N)=1-2\alpha_j(N)$. This uses [the reflected graph](half-graph.md), including its diagonal constraints.

Split $N=LQ$ with $L,Q$ powers of two, both at least two. Let $h_Q$ denote the minimum normalized expansion on the group of order $Q$ (here the subscript is the order). Write $\rho=1+h_Q$, $m\ge1$ and
$$
 b_t=(1+\rho^{t/2})^{-1},\qquad
 f_m(x)=\frac{1-x}{1+(\rho^m-1)x},\qquad
 g_t=1-b_t-f_m(b_t)\quad(0\le t\le m).
$$
Then
$$
 D_m(N)\ \ge\ g_0 D_m(L)+
 \sum_{t=1}^{m-1}(g_t-g_{t-1})D_{m-t}(L).
 \tag{1}
$$
All terms have nonnegative coefficients. One may strengthen the $D_j(L)$ by using the larger set of projected labels $S_N\bmod L$ in that graph. The direction is important. More labels give fewer independent sets and higher deficits.

## A family of simultaneous thresholds

Fix $A$ independent at depth $m$ and let $P_i=\{a:i+La\in A\}$ for representatives $0\le i<L$, of relative sizes $p_i$ in the group of order $Q$. If $i+j+1$ is a sum of $m-t$ projected labels modulo $L$, choose a lift of that sum $w$. Then
$$
 (P_i+P_j)\cap\big((w-i-j-1)/L+tS_Q\big)=\varnothing
 \quad\bmod Q .
$$
Indeed the $t$ added labels multiplied by $L$ are available in $S_N$. Thus a translate of $-P_i+tS_Q$ avoids $P_j$. Its density grows in odds by at least $\rho^t$ as in [forbidden sums](forbidden-sums.md). Consequently $p_j\le f_t(p_i)$, also when a fiber is empty or full. The unique fixed point of this decreasing function is $b_t$. The set $\{i:p_i>b_t\}$ is therefore independent in the projected graph at depth $m-t$, with the claim holding simultaneously for every $0\le t\le m$.

Pair each residue with $-1-i$. This is a perfect pairing since $L$ is even. On a uniform pair let $x$ be the larger density and $y$ the smaller. The empty lift $w=0$ gives $y\le f_m(x)$ and $y\le b_m$. Thus for every $t$ at most one density exceeds $b_t$, and
$$
 \Pr(x\le b_t)\ge D_{m-t}(L).
$$
Also $1-x-y\ge g_t$ on this event. In fact $x+\min(x,f_m(x))$ is increasing on $[0,1]$. Below $b_m$ it equals $2x$ and above $b_m$ its derivative is $1-\rho^m/(1+(\rho^m-1)x)^2\ge0$. This proves monotonicity of the $g_t$ as well. Sum the nested indicator bounds and average to obtain (1), since $D_0(L)=0$ and a maximum $A$ gives mean deficit $D_m(N)$.

## Exact finite profile

For small $Q$, replace $b_t$ by the largest possible value of $\min(p,q)$ among all pairs of sets of densities $p,q$ with $(-P+tS_Q)\cap V=\varnothing$ (using $V$ for the second set). Replace $g_t$ by the minimum $1-p-q$ among such pairs at depth $m$ with $\max(p,q)\le b_t$. The proof using nested events is unchanged and includes boundary equalities. For $Q=2$ and $m\ge1$ the resulting bound is $D_m(N)\ge D_{m-1}(L)$ when $m\ge2$.

## Limitation

Since $g_0=1/2-1/(1+\rho^m)$ and $g_m=1-2b_m$, every individual projection gives a quantitative restriction. But even the sum of coefficients in (1) is at most $g_m<1$. Iterating this bound alone can lose a factor. In particular an abstract family with depth-independent deficits constant across all orders and arbitrarily small is consistent with this inequality at positive depths. Such abstract profiles need not be attainable by actual sets.
