# A projection inequality using the actual occupancy at every order

Research draft for Teran Upchurch with OpenAI Codex. This replaces the auxiliary distance in [weighted projection](weighted-fold.md) by the very set being projected. There is no comparison assumption on the two expansion constants, and no asymptotic estimate from outside the project is needed.

Let $N=2^k$, $m\ge1$ and $A$ independent for $x+y+1\in mS_N$. Put $D=1-2|A|/N$. For every dyadic $2\le L\mid N$, let $p$ be the conditional density of $A$ modulo $L$, $w_x=\min(p_x,1-p_x)$, $V_L=\operatorname{Var}p$ and
$$
 H_L(x)=\mathbb E_{z\bmod L}|p_{x+z}+p_{x-z}-1|.
$$
Write $D_L$ for the optimal deficit on this quotient with **all** original labels retained at depth $m$. Then
$$
 D_L\le\min\left(\mathbb E_x\frac{D}{H_L(x)},\
                   D+2\mathbb E_x w_x\frac{D}{H_L(x)}\right). \tag{1}
$$
The denominators are at least $D$ by Jensen. Here $D>0$, since equality would make $A$ occupy exactly one of each reflection pair for zero, and the step one would force invariance under translation by one.

## Select on the first decisive trial

At each independent trial choose uniform $z$ modulo $N$ and uniform $u\in(0,1)$, using the same choices at every order. For vertex $x$ compare $p_{x+z}$ and $1-p_{x-z}$ to $u$. Wait for the first trial when exactly one is larger than $u$. Include $x$ if the first quantity is the larger one. Conditional on deciding, the chance of inclusion is
$$
 \frac{\mathbb E_z(p_{x+z}+p_{x-z}-1)_+}{H_L(x)}
 =\tfrac12(1-D/H_L(x)).
$$
On an edge $x,y$, the pairs $x+z,y-z$ and $x-z,y+z$ are both edges. A fixed lift bijection implies $p_{x+z}\le1-p_{y-z}$ and $p_{y+z}\le1-p_{x-z}$. Hence a positive decision at $x$ forces a negative decision at $y$ in that trial. If both were included, take the earlier decision to obtain a contradiction. This covers loops. The first bound follows by averaging. For the second apply the final rounding step of weighted projection with this set of decisions. Equivalently include $x$ outright if $p_x>1-\theta$, and defer to the decisions if $\theta<p_x\le1-\theta$, for uniform $\theta\in(0,1/2)$. The inclusion chance becomes $p_x-w_xD/H_L(x)$.

## All orders at once

The values $H_L$ increase as the modulus is refined in the following conditional sense. For $L\mid L'$, conditional on $x\bmod L$, averaging $H_{L'}(x)$ over lifts dominates $H_L(x)$. This follows by conditioning also on $z\bmod L$ and using Jensen. More useful for lower bounds is the exact martingale
$$
 C_L(x)=\mathbb E_z (p_{x+z}-\overline p)(p_{x-z}-\overline p),\qquad
 H_L(x)\ge D^2+2V_L+2C_L(x).
$$
The inequality uses $|a|\ge a^2$ for $|a|\le1$. Let $F=1_A-\overline p$ on the original group. The Fourier expansion of $C_L$ is the sum over nonconstant characters of order dividing $L$ of $\widehat F(a)^2 e^{2\pi i(2a)x/N}$. The doubled frequencies mean that $C_L$ is the conditional expectation of $C_N$ given $x$ modulo $L/2$. In particular the order-two term is already constant.

For each shift $s\in S_N$, $A$ and $A+s$ both avoid $-1-A$ after the appropriate choice of sign. More explicitly $A$ and $A-s$ are disjoint from $-1-A$, so their symmetric difference has density at most $2D$. Each nonconstant character has a pure binary shift acting by $-1$, hence $|\widehat F(a)|\le D$. The doubling map has at most two preimages, giving
$$
 \mathbb E C_N^2\le2\sum_{a\ne0}|\widehat F(a)|^4\le2D^2 V_N.
$$
In particular for any $v>0$, off one exceptional set of density at most $8D^2 V_N/v^2$, every order with $V_L\ge v$ satisfies $H_L(x)\ge V_L$. Indeed stop at the first $|C_L|>v/2$ and use conditional Jensen on the terminal square. The exceptional event at any fixed qualifying order has at most the same probability. Thus with $W_L=\mathbb E w_x$,
$$
 D_L\le\min(D/V_L,\ D+2D W_L/V_L)+8D^2V_N/v^2
 \quad(V_L\ge v). \tag{2}
$$
The conditional variances increase with $L$ and $W_L\le2(V_N-V_L)$. For fixed $v>0$, a single comparison bounds every loss by $O_v(D(V_N-V_L)+D^2)$, regardless of the number of intermediate levels. If $V_L$ is bounded below then the entire projection costs at most a constant factor. This also holds when the removed group has very small expansion.

## Where the loss can still occur

A sharp relative increase needs substantial conditional variance loss. The argument gives no uniform lower bound on how much variance survives down to a specified small quotient. It also permits a constant-factor loss each time a constant proportion of the variance disappears and a new optimizer is chosen. The old fixed-scale obstacle is replaced by a question about the distribution of variance over the whole chain.
