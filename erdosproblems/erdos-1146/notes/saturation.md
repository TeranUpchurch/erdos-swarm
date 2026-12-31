# Rigidity at a saturated conditional increment

Update. The loss in (3) can now be reduced to order $\sqrt J$ by [lifting the offsets](root-saturation.md). The [matching construction](paired-frequencies.md) precludes a smaller order under the same assumptions.

Research draft for Teran Upchurch with OpenAI Codex on Erdős #1146. This is independent of the entropy approach. It supplies a necessary local constraint, with a quantitative obstruction still missing.

Let $N=2^k$ and $f$ be a real function on $\mathbb Z/N$ satisfying $f(x+s)-f(x)\le1$ for every positive 3-smooth $s\le N$. Distances in [distance.md](distance.md) have this property. For $3\le i< k$, set $M=2^{k-i}$ and take any shift
$$
 s=2^{i-3}3^b,\qquad b\in\{0,1\}.
$$
Use any representative $x$ of a class modulo $2^i$. Put
$$
 F(z)=f(x+2^i z),\quad G(z)=f(x+s+2^i z),\quad
 \delta=1+\mathbb E F-\mathbb E G
$$
on $\mathbb Z/M$. Let $J$ be the largest integer with $3^b9^J\le8M$. For $b=1,M=2$ we have $J=0$, so in what follows assume $J\ge1$.

## All lifts have the same slack

Let $t_j=3^b(9^j-1)/8$. The $J+1$ smooth shifts $9^j s$ give
$$
 H_j(z)=1+F(z)-G(z+t_j)\ge0,\qquad \mathbb E H_j=\delta .
$$
For $\delta=0$, every $H_j$ vanishes identically. Because $t_1=3^b$ is odd, this forces $G$ constant on its class and $F=G-1$ on the original one. For integer-valued $f$ and $\delta>0$ at most a fraction $(J+1)\delta$ of points can fail any of the equalities.

More generally $t_{j+1}-t_j=3^b9^j$. On subtracting consecutive slacks,
$$
 \mathbb E_z|G(z+3^b9^j)-G(z)|\le2\delta,\qquad 0\le j<J.
 \tag{1}
$$
The same inequality holds for $F$ by first shifting the arguments so the two $G$ terms agree. This is a simultaneous series of $L^1$ bounds. Equivalently every shift mentioned here satisfies the bound separately.

## A uniform Fourier coefficient bound

For $P=F$ or $G$ and every nonzero frequency $a\bmod M$,
$$
 |\widehat P(a)|\le 54\delta .
 \tag{2}
$$
Indeed put $\alpha=3^ba/M\bmod 1$. Since $\|\alpha\|\ge1/M$ and $9^{J-1}>8M/(81\cdot3^b)$, at least one $0\le j<J$ has $\|9^j\alpha\|\ge1/54$. Otherwise the distances multiply by nine at every step without crossing $1/2$, giving final distance greater than $8/243>1/54$. Use (1) and $|e^{2\pi i t}-1|\ge4\|t\|$ to obtain even $27\delta$.

There is also a bound on the sum of squared coefficients without counting frequencies. If $P$ has range of length $R$ then
$$
 \operatorname{Var} P\le (54^2/8) J R\delta.
 \tag{3}
$$
For each of the $J$ shifts the mean squared difference is at most $2R\delta$. By Parseval, summing over shifts detects every nonconstant frequency with multiplier at least $(4/54)^2$. This proves (3).

## Blocks on which every pair can be compared

For any $l\ge1$ with $l\le k-i$ and $2^l\le J+1$, write $F_l,G_l$ for the conditional means in classes modulo $2^l$ in the $z$ coordinate. Then
$$
 \max G_l\le1+\min F_l,\qquad
 (\max G_l-\mathbb E G)+(\mathbb E F-\min F_l)\le\delta .
$$
In fact $t_0,\ldots,t_{2^l-1}$ give every residue modulo $2^l$, because $v_2(9^u-1)=3+v_2(u)$ for $u>0$ by the binomial theorem. Average each lift comparison on the desired residue class. Consequently $\mathbb E|G_l-\mathbb E G|$ and $\mathbb E|F_l-\mathbb E F|$ are at most $2\delta$. Unlike a bound for a single coefficient, this controls all conditional refinements in that block at once.

## Version for the actual set boundary

Let $Y=X+S(N)$ and now put $F=1_X$ on the source class and $G=1_Y$ on the target class with the same coordinates as above. The slacks are $H_j(z)=G(z+t_j)-F(z)$ and $\delta=\mathbb E G-\mathbb E F$. The same proofs give (1)–(3) with $R=1$, and the block inequality becomes $\min G_l\ge\max F_l$. In particular if the source density is $u$, then
$$
 \delta\ge 8u(1-u)/(54^2 J).
$$
At zero slack both classes are full or both empty.

The unsolved issue is to use several such inequalities on the **same** boundary. A factor $J$ appears in (3) because the detection index can vary between frequencies. Even proving that most of the individual conditional increments are strictly below one would fall short of a bound on the total variance.
