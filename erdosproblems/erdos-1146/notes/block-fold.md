# Projecting the reflected graph onto an arbitrary block of binary digits

Research draft for Teran Upchurch with OpenAI Codex. This gives a conserved sum of variance contributions across a partition with no change in graph depth. It extends [occupancy projection](occupancy-fold.md) from initial segments of digits to all contiguous blocks. We keep the original shift cutoff after scaling.

Let $N=2^k$, $A$ independent at depth $m\ge1$, $D=1-2|A|/N$ and $V_j$ the variance of its occupancy fractions modulo $2^j$. For $0\le a<b\le k$ let $T_{a,b}$ be the optimal deficit at order $2^{b-a}$ for edges
$$
 x+y+1\in mS_{2^{k-a}}\pmod{2^{b-a}} .
$$
Put $W=V_b-V_a$. Then
$$
 T_{a,b}\le \frac{D}{2W}+O((D/W)^2) \qquad (W>0). \tag{1}
$$
The leading coefficient is for the particular rounding scheme below. In particular any block carrying a fixed positive amount of the variance has deficit $O(D)$ independently of its position, length or the expansion of any other group. The two sides of every cut exhaust $V_k=(1-D^2)/4$ exactly, so at least one side has deficit at most $4D/(1-D^2)+O(D^2)$ as $D\to0$.

## The two embeddings need different offsets

Write $P=2^b$, $M=2^a$, $L=P/M$, and let $p$ be the occupancy function modulo $P$. For each trial use uniform $z\bmod P$ and uniform $u\in(0,1)$. At local $x$ compare
$$
 p_{Mx+z},\qquad 1-p_{M(x+1)-1-z}
$$
to $u$. Stop for that vertex at the first trial when exactly one value is above $u$, including it if the first value is above. On an edge $x,y$ the two cross sums of indices plus one both equal $M(x+y+1)$ modulo $P$. They are projected labels at depth $m$ because multiplication by $M$ takes each defining step to an allowed original step. Thus the two corresponding occupancies sum to at most one by the lift bijection. A positive decision forces a negative one across each edge in that trial, and the earlier-decision argument gives independence. The offset $M-1$ avoids a parity restriction that a single affine embedding would encounter.

The sum of the two occupancy means minus one is $-D$. As in occupancy projection $D>0$. The expected deficit is the mean over $x$ of $D/H(x)$ with
$$
 H(x)=\mathbb E_z|p_{Mx+z}+p_{M(x+1)-1-z}-1|\ge D.
$$

## A martingale containing precisely the block

Write the Fourier series of $p-\overline p$ with frequencies $\alpha$ of exact order $2^j$ for $1\le j\le b$. Denote its coefficients by $c_\alpha$. The shell mass $w_j=\sum_{\operatorname{ord}(\alpha)=2^j}|c_\alpha|^2=V_j-V_{j-1}$ is at most $D/2$. Indeed these are the original indicator coefficients on that shell, and translation by $2^{j-1}$ acts by $-1$ on the shell. The symmetric difference has density at most $2D$ by independence at zero and at that shift.

Lower-bound the absolute value in $H$ by the square. The nonconstant convolution terms of orders through $2^a$ have total real part at least $-V_a$. Hence
$$
 H(x)\ge 2W+2C(x),\qquad
 C(x)=\sum_{j=a+1}^b\sum_{\operatorname{ord}(\alpha)=2^j}
 c_\alpha^2 e^{2\pi i\alpha(M(2x+1)-1)} .
$$
The contribution $C_0$ at $j=a+1$ is constant with absolute value at most $D/2$. Each successive shell at $j>a+1$ is real and depends on the first $j-a-1$ low bits of $x$. Its sign reverses upon flipping the last of these bits. Thus $Z=C-C_0$ has mean zero, variance at most $\sum w_j^2\le DW/2$, and $\Pr(|Z|>t)\le 2\exp(-t^2/(DW))$ by multiplying the conditional cosh bounds.

## Averaging the reciprocal

It suffices to consider $W\ge4D$, as the implied absolute constant can cover all smaller ratios. On $|Z|\le W/2$, the lower bound is at least $3W/4$, and expanding its reciprocal gives
$$
 1/H(x)\le 1/(2W)-(C_0+Z)/(2W^2)+O((C_0+Z)^2/W^3).
$$
The expectation of the linear term in $Z$ on this event costs at most $O(D/W^2)$ by zero mean and $\mathbb E[|Z|1_{|Z|>W/2}]\le2\mathbb E Z^2/W$. The constant and quadratic errors have the same bound. On the complement use $D/H\le1$ and the exponentially small tail. This proves (1).

## What the partition gives

For any partition $0=a_0<\cdots<a_l=k$ and an optimal original set, (1) gives
$$
 \frac{1-D^2}{4}\le\sum_{i=1}^l
 \left(\frac{D}{2T_{a_{i-1},a_i}}+O(D)\right).
$$
Indeed the quadratic inequality in $W/D$ gives $W\le D/(2T)+O(D)$ for every block, also for zero mass. The same argument applies to fractional covers by blocks with nonnegative weights covering each digit at least once. This statement alone still permits gradual dispersion over arbitrarily many blocks. For a small number of blocks it gives a direct choice of smaller reflected instance with all the scaled labels retained. It does not require switching to a new optimum at intermediate steps.
