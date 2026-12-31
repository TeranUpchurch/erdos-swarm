# A sharper comparison across all shortest-path layers

Draft for Teran Upchurch with OpenAI Codex. This uses the exact supply idea of [relative-flow.md](relative-flow.md) in reverse. It needs minimality in the given group only. Neither the doubling cutoff nor a record on smaller groups is assumed.

Use the notation of [transport.md](transport.md) and the layers $L_j$ of [prefix.md](prefix.md). Put $\ell_j=|L_j|_0$, so $\ell_1=\epsilon$. Write
$$
 c=\frac{R+\mu\epsilon}{R'}=\rho+\frac{\mu\epsilon}{R'} .
$$
The following comparison also holds if $c<1$. For $\mu\le1/32$, $1\le m\le n$, $n\mu\le1/4$,
$$
 0\le c^{n-m}\ell_m-\ell_n\ll n^2\mu\epsilon^2 .
 \tag{1}
$$
For any fixed priority tree for shortest words the law of the first $m$ labels on uniform $L_n$ has total variation distance $O(n^2\mu\epsilon)$ from the law on uniform $L_m$ when both exist. The same probability error applies to the existence of a representation containing an $m$-term subsum in an arbitrary prescribed set. The constants are independent of the tree and the test. This improves the $O(n\mu)$ comparison in the prefix note for $n\mu=o(1)$. It does not couple all distinct trees at once.

## Reverse supply controls every layer

For $U\subseteq E$ let $V=X\cap(U-S)$, and write $u,v$ for the two densities. Since $(X\setminus V)+S\subseteq Y\setminus U$, (5) of the transport note gives $Rv-R'u\ge-\mu uv$. Hence $v\ge u/c$. Fractional Hall supplies one unit from every point of $E$ to $X$ with capacity $c$. This is precisely the assignment required by the prefix proof. In particular
$$
 d_j=\ell_j/c^{j-1}
$$
is nonincreasing for all $j$, even beyond the stated range. No lower bound of one on the capacity was used. Empty trailing layers are assigned size zero.

## Cancellation in the sum of consecutive differences

Set $a_j=|X+jS|_0-x=\sum_{i=1}^j\ell_i$, $a_0=0$. Applying the union inequality (6) in the transport note with $H=jS$ gives
$$
 |a_{j+1}-\epsilon-\rho a_j|\le\mu a_j(a_{j+1}-\epsilon)/R'.
$$
For $j\le n$, $c^j$ and $c^{-j}$ are bounded by absolute constants since $|\log c|\le2\mu$. Monotonicity gives $a_j\ll j\epsilon$.

Indeed $a_{j+1}-\epsilon=\sum_{i=1}^j\ell_{i+1}$, so
$$
 0\le c a_j-(a_{j+1}-\epsilon)
   =\sum_{i=1}^j c^i(d_i-d_{i+1})
   \ll j^2\mu\epsilon^2 .
$$
This bounds $\epsilon-d_{j+1}$ by $O(j^2\mu\epsilon^2)$ directly, proving (1). A linear bound would require another argument. The union inequality controls a difference of successive cumulative sizes, not their deviation from a geometric sum.

For a test let $u_i$ be its mass on layer $i$ in ambient normalization. By the prefix proof applied to both outcomes,
$$
 0\le c^{n-m}u_m-u_n\le c^{n-m}\ell_m-\ell_n .
$$
Dividing by $c^{n-m}\ell_m$ bounds the absolute difference in conditional probabilities by $(d_m-d_n)/d_m$. When $d_m<\epsilon/2$ the claimed big-O bound follows from the trivial probability bound and $\epsilon-d_m\ll n^2\mu\epsilon^2$. Otherwise use $d_m\ge\epsilon/2$.

The one-sided mass estimate is sharper for rare events. At any depth,
$$
 u_n\le \rho^{n-m}\exp((n-m)\mu\epsilon/R)\,u_m .
$$
Indeed $c/\rho=1+\mu\epsilon/R$. Here the exponent really is linear in depth. This controls growth of a fixed prefix family after taking out the drift $\rho$, even when its mass is far below the additive error in (1).

## Quadratic error for a rare event

There is a further improvement. Fix a depth $j$ and a length-$j$ word $w$ of sum $h$. Let $t_w$ be the ambient density of points $v$ on $L_{j+1}$ with chosen prefix $w$, and $b_w$ that of points on $L_j$ with chosen word $w$. Translate the former points by $-h$ to get a subset $U_w$ of $E$ of density $t_w$. Every $u\in X\cap(U_w-S)$ has $u+h$ on $L_j$ with chosen word $w$. Indeed it can reach one of those $v$ in one step, so an earlier word or shorter path would contradict the choice at $v$. The **unrelaxed** reverse supply inequality thus gives
$$
 R't_w\le R b_w+\mu t_w b_w .
$$
Summing over the length-$j$ words selected by a test on the first $m\le j$ letters gives
$$
 R'u_{j+1}\le R u_j+\mu\sum_w t_w b_w\le R u_j+\mu u_{j+1}u_j .
$$
This holds separately for either outcome. The intermediate sum retains information about how dispersed the prefixes are. For $n\mu\le1/4$ the earlier coarse estimate gives $u_j\le e^{1/2}u_m$ throughout. Iteration of $u_{j+1}\le\rho(1+\mu u_{j+1}/R)u_j$ yields
$$
 u_n\le \rho^{n-m}\exp\big(e^{1/2}(n-m)\mu u_m/R\big)\,u_m .
$$
The mass $u_m$ replaces the whole boundary density. This is a one-sided result. A lower estimate of the same precision would need to rule out prefixes that stop extending.
