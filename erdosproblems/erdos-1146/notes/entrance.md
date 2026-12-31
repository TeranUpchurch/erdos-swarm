# Removing zero from the restricted neighborhood

Working note for Teran Upchurch with OpenAI Codex on Erdős #1146. Partial result only.

Let $X,Z$ be a minimizing pair as in [transport.md](transport.md). Write $P_i=X+iS$, $L_i=P_i\setminus P_{i-1}$, $Y=P_1$, $E=L_1$, $N=|G|$, and use normalized sizes $|A|_0=|A|/N$. Assume $0\in S$.

For a nonempty $H\subseteq S$ put
$$
 M_j(H)=P_j\setminus (X+H+(j-1)S),\qquad d_j=|M_j(H)|_0.
$$
Here **zero need not belong to $H$**. A missing point may be inside $X$. Suppose $H$ contains a shift $h$ with $-h\in lS$, for an integer $l\ge1$. We claim, uniformly as $(l+1)\mu\to0$,
$$
 d_1 \le (l+1)(1+O(l\mu))\,|E\setminus(X+H)|_0
       +O\big(\mu (l+1)^2\epsilon^2\big).
 \tag{1}
$$

## Proof

For $1\le j\le l+1$, $d_j=O(\epsilon)$ because $X+h+(j-1)S$ has size $|P_{j-1}|$ and $|L_j|_0=O(\epsilon)$. The latter estimate follows from (2) of [layers.md](layers.md). In particular $X+H+(j-1)S$ has density within $O(j\epsilon)$ of $x$.

Use $\Phi$ of [layers.md](layers.md). For the pair
$$
 (X+H+(j-1)S,\ X+H+jS)
$$
write $F_j$ for its affine expression. For the pair $(P_j,P_{j+1})$ write $F_j^*$. The arbitrary-union inequality (6) of [transport.md](transport.md) gives $|F_j|+|F_j^*|\ll\mu j^2\epsilon^2$. Subtracting yields
$$
 R'd_{j+1}-R d_j=F_j^*-F_j.
$$
To get the quadratic estimate, recenter at $h$. The pair $(P_{j-1}+h,P_j+h)$ has affine expression $F_{j-1}^*$. Enlarge this pair by all translates generating the pair for $F_j$. This enlargement is valid because $h\in H$. The two total increments are bounded by $|L_j|_0,|L_{j+1}|_0$ respectively. The marginal bound in [transport.md](transport.md) gives
$$
 F_j\le F_{j-1}^*+O(\mu\epsilon^2),\qquad
 R d_j-R'd_{j+1}\le F_{j-1}^*-F_j^*+O(\mu\epsilon^2).
$$
Multiply by $\rho^{-(j-1)}$ with $\rho=R/R'$ and sum from $1$ to $l$. The right side is $O(\mu(l+1)^2\epsilon^2)$ by summation by parts since $F_0^*=0$, $|F_j^*|\ll\mu j^2\epsilon^2$ and successive weights differ by $O(\mu)$. It follows that $d_1\le\rho^{-l}d_{l+1}+O(\mu(l+1)^2\epsilon^2)$.

Finally $X\subseteq X+H+lS$ by the assumption on $h$. Within each $L_i$, $1\le i\le l+1$, the points missed by $X+H+lS$ are missed by $X+H+(i-1)S$. By (2) of [prefix.md](prefix.md) with $m=1$, their fraction of the group is at most $R^{i-1}|E\setminus(X+H)|_0$. Sum and use $\rho^{-l}R^l=1+O(l\mu)$ to get (1).

## Application to powers of two and three

Take any record tending to zero. Write $d=a=\lceil\mu^{-\alpha}\rceil$, $b=3d$, $0<\alpha<1$. With $T$ from [layers.md](layers.md), take $H=T\setminus\{0\}$. The shift $h=2^{k-b}3^a$ belongs to $H$ and has an inverse expressible by at most $b$ powers of two, since $2^k-h=2^{k-b}(2^b-3^a)$. The incoming estimate at layer zero of the reflected problem gives
$$
 |E\setminus(X+H)|_0\ll\mu K^2\epsilon^2.
$$
Indeed none of the missed points can be transported into $X$ using $T$. As $K=\mu^{-o(1)}$, (1) implies
$$
 |Y\setminus(X+H)|_0\ll\mu b^2\epsilon^2=o(\epsilon).
$$
Thus almost every point of $Y$, with error small even on the boundary scale, comes from $X$ via a **positive** smooth shift divisible by $2^d3^a$ and of size at most $2^k(3/8)^d$. By reflection the corresponding conclusion holds for $Z$ in the opposite direction. This does not rule out the two systems of predecessors coexisting.

## Multiplicity throughout the enlarged set

Fix an integer $D\ge1$, let $m=\lceil\sqrt{8D}\rceil$ and $l=b+m$, and assume $l\mu=o(1)$. Then
$$
 \left|\{y\in Y:\#\{t\in T\setminus\{0\}:y-t\in X\}\le D\}\right|_0
 \ll \mu\epsilon^2\big((l+1)(D+1)K^2+(l+1)^2\big).
 \tag{2}
$$
For example, take $\alpha=1/2$ above. For any fixed $0<\eta<4/3$, one may take $D=\lfloor\mu^{-4/3+\eta}\rfloor$ and the right side is $o(\epsilon)$. This controls exceptional points in all of $Y$, including those in $X$ itself.

To see this, the following set $I$ lies in $T\setminus\{0\}$ for sufficiently small records:
$$
 I=\{2^{k-b-u}3^{a+v}:0\le u\le m,\quad 0\le v\le\lfloor u/\log_2 3\rfloor\}.
$$
Indeed $m+b+d<k$ by the growth of $k$ in [paths.md](paths.md), and $3^v\le 2^u$. Its members are distinct by unique factorization. There are at least $\sum_{u=0}^{m}u/2\ge2D$ members, each with additive inverse in $lS$ by binary expansion.

Independently sample each positive member of $T$ with probability $1-e^{-1/D}$ to get a set $F$. Adjoin to it one independently uniform member of $I$ to get $H$. At a point with at most $D$ positive predecessors in $T$ the chance that $H$ misses them all is at least $1/(2e)$. On $E$ the mean missed density is at most $O(D\mu\epsilon^2 K^2)$ by (2) of [growth.md](growth.md) with $j=1$, $p=1/D$ and $B_1=1$. Here zero cannot give a predecessor from $X$ at a point of $E$. Average (1) to conclude (2).
