# Simultaneous projection and transport through multiple layers

Research draft for Teran Upchurch with OpenAI Codex. This is a necessary condition, not a resolution of #1146. It combines [the translates inequality](transport.md), [the profile estimate](projection.md) and [the path argument](paths.md). Use the same notation $M=2^k,S,X,Y,Z,E,x,z,\epsilon,\mu,R,R',\rho=R/R'$ as in the transport note. Assume the pair is a record and $\mu\to0$. All sizes below are densities unless stated otherwise.

## Consequence

Fix $C_0>0$ and take $d=a=\lceil\mu^{-C_0}\rceil$, $b=3d$. Use only the steps
$$
 T=2^d3^a\bigl(\{0\}\cup\{2^u3^v\le2^{k-d-b}:u,v\ge0\}\bigr).
$$
Write $K=1+h_d^{-1}+h_b^{-1}$ in terms of the normalized vertex expansion constants of [paths.md](paths.md). By the [Davis bound](https://itsdavis.com/solved-conjectures/results/erdos-1146-expansion/subspace/), $K=\mu^{-o(1)}$ and $d+b<k$ for sufficiently small records.

Let $r$ be a positive integer with $r\mu\to0$. There are at least
$$
 \big(1-O(r\mu+\mu\epsilon(r^3+rK^2))\big)|E|
 \tag{1}
$$
vertex-disjoint directed paths of length $2r$ through $E$ using $T$, shortest for the full set $S$. Here $|E|$ in the path count is cardinality. In particular this holds with fractional loss $o(1)$ for every $r=o(\mu^{-2/3})$, since $\epsilon\le\mu/4$. Also for any fixed $0<\eta<2$, all but a vanishing fraction of points of $E$ have at least $\mu^{-2+\eta}$ incoming steps from $X$ in $T$ and as many outgoing steps into $Z$ in $T$.

## The nested sets

Use
$$
 P_i=X+iS\quad (i\ge0),\qquad P_i=G\setminus (Z-(1-i)S)\quad (i\le1).
$$
The definitions agree at zero and one by minimality. In particular $P_0=X$, $P_1=Y$. They are nested with $P_i+S\subseteq P_{i+1}$. Write $p_i$ for their densities, $D_i=P_{i+1}\setminus P_i$, so $D_0=E$. In the range $|i|\le r+3$ the growth argument in [paths.md](paths.md) gives
$$
 |p_i-x|+|p_{i+1}-(1-z)|\ll (1+|i|)\epsilon,\qquad p_{i+1}-p_i\ll\epsilon.
$$
For the second bound one may also use (6) of [transport.md](transport.md), which gives
$$
 |R'(p_{i+1}-(1-z))-R(p_i-x)|
 \le\mu |p_i-x|\,|p_{i+1}-(1-z)|.
 \tag{2}
$$
For negative $i$ apply it to the reflected pair with the roles reversed. Solving for $p_{i+1}-p_i$ shows the second bound, using $\rho=1+O(\mu)$ and $r\mu=o(1)$.

## Threshold profiles

Split into $2^d$ classes $c$ modulo $2^d$. Within each class group points by their residue modulo $2^{k-b}$, giving fibers of size $2^b$. Let $B_i(c,t)$ be the fraction of fibers in class $c$ with occupancy by $P_i$ strictly greater than $0<t<1$. Use uniform probability on classes and thresholds. We claim
$$
 \|B_i-x\|_2\ll (K+1+|i|)\epsilon.
 \tag{3}
$$
Fix $i$ and put $B=B_i$, $C=B_{i+1}$, $\Delta=C-B$. We first show
$$
 \|B-p_i\|_2\ll K\|\Delta\|_2.
 \tag{4}
$$
For fixed $t$, $C(c,t)\ge B(c-s,t)$ for all shifts $s$ in the smaller problem modulo $2^d$, because translation moves fibers bijectively. Let $m$ be a median of $B$ across classes. Applying the expansion inequality to upper level sets of $(B-m)_+^2$, each of measure at most half for positive levels, and integrating gives
$$
 \frac{h_d}{2}\mathbb E_c(B-m)_+^2
 \le\mathbb E_c\big((C-m)_+^2-(B-m)_+^2\big).
$$
For the negative part apply the reversed shifts to lower level sets of $C$ below $m$. Such sets have measure at most half, and their translates are contained in the corresponding lower level sets of $B$. Thus
$$
 \frac{h_d}{2}\mathbb E_c(m-C)_+^2
 \le\mathbb E_c\big((m-B)_+^2-(m-C)_+^2\big).
$$
Factoring the differences of squares and using Cauchy–Schwarz bounds both right sides by $2\|\Delta\|_{2,c}(\|B-m\|_{2,c}+\|\Delta\|_{2,c})$. Since $(m-B)_+\le(m-C)_++\Delta$ and $h_d\le2$ (test a set missing a single point), this bounds the standard deviation across classes by $O(\|\Delta\|_{2,c}/h_d)$.

Write $\bar B,\bar C$ for class means. On a uniform fiber let $p,y$ be the fractions of $P_i,P_{i+1}$. Within the fiber $y\ge p+h_b p(1-p)$. Thus the concavity and integration by parts in [projection.md](projection.md), applied to $F(t)=\int_0^t(\bar B-p_i)$ and $w=F/(t(1-t))$, give
$$
 \log(1+h_b)\|\bar B-p_i\|_2^2
 \le\int_0^1 w(\bar C-\bar B)
 \le4\|\bar B-p_i\|_2\|\Delta\|_2 .
$$
This handles the variance of the class means and proves (4).

For each $(c,t)$, the projected sets with fractions $B,C$ satisfy the smaller record inequality because $P_i+T\subseteq P_{i+1}$. In the quotient after division by $2^d$, multiplication by $3^a$ is an automorphism. Put $\alpha=B-x$, $\beta=C-(1-z)$ and $V=\mathbb E(\alpha^2+\beta^2)$. Then
$$
 L= R'\beta-R\alpha+\mu\alpha\beta\ge0,\qquad
 \mathbb E L\ll\mu((1+|i|)^2\epsilon^2+V)
$$
by (2). Since $L$ is bounded by an absolute constant, $\|L\|_2^2\ll\mathbb E L$. Consequently
$$
 \|\Delta\|_2\ll \epsilon+\sqrt{\mu}\big((1+|i|)\epsilon+\sqrt V\big)
$$
by writing $\Delta-\epsilon=\beta-\alpha$. Also (4) and the triangle inequality give $\sqrt V\ll (1+|i|)\epsilon+K\|\Delta\|_2$. Since $K\sqrt{\mu}=o(1)$ these inequalities imply (3).

## Layer transport

For $U\subseteq D_i$ put $N=(U+T)\cap D_{i+1}$, with densities $u,n$. The set $P_i\cup U$ goes into $P_{i+1}\cup N$ by adding $T$. Its profile lies between $B_i$ and $B_{i+1}$, and the output profile between $B_{i+1}$ and $B_{i+2}$. Both therefore have $L^2$ distance $O((K+1+|i|)\epsilon)$ from $x$, and the latter also from $1-z$. Apply (5) of [transport.md](transport.md) to the projected sets, integrate, and use Cauchy–Schwarz for the product of the two deviations. Subtract (2) to obtain
$$
 n\ge\rho u-O\big(\mu(K+1+|i|)^2\epsilon^2\big).
 \tag{5}
$$

Between $D_{-r}$ and $D_r$ give a vertex in layer $i$ capacity $\rho^{-i}$ and allow only forward edges using $T$. For negative $i$ one can alternatively run the construction backwards from $D_0$, using the reflected problem and multiplier $\rho^{-1}$. Starting with unit mass at each point of $D_0$, (5) gives a transport to the next layer with loss at most a constant times $\mu(K+1+|i|)^2\epsilon^2$ in normalized mass at each step, since $\rho^{-i}=1+O(r\mu)$. This follows from bipartite max-flow/min-cut for every starting distribution bounded by the layer capacities. The reflected construction gives the same bound to the left. Discard the paths lost on either side, joining the two surviving flows at each point of $D_0$ up to the smaller mass. The total mass lost is $O(\mu\epsilon^2(r^3+rK^2))$.

Divide by the maximum capacity, at most $1+O(r\mu)$, and use integral vertex flow to obtain (1). A path starting in $D_{-r}\subseteq P_{1-r}$ cannot reach $D_r$ in at most $2r-1$ steps from $S$ because $P_{1-r}+(2r-1)S\subseteq P_r$. This proves shortestness.

At $i=0$ (5) gives the first-to-second-layer transport of [transport.md](transport.md) with deficit $O(\mu K^2\epsilon^2)$ instead of $20\mu\epsilon^2$. Apply its random subset argument to $H\subseteq T$ only. For large records every step in $T$ doubles into $S$. Thus the fraction of points with at most $D$ incoming steps in $T$ is $O((D+1)\mu K^2\epsilon)$, and reflection gives the outgoing bound. Taking $D=\lceil\mu^{-2+\eta}\rceil$ proves the claimed multiplicities.

## Cancellation for paths using the full shift set

If all steps of $S$ are allowed, the loss in the path count improves to
$$
 O(r\mu+\mu\epsilon r^2).
 \tag{6}
$$
In particular the count is $(1-o(1))|E|$ for **every** $r=o(\mu^{-1})$. For this claim no record condition on smaller moduli is needed. The argument below uses only the minimum in the given group, including for the reflected pair.

Define the affine expression $\Phi(A,B)=R'(|B|_0-(1-z))-R(|A|_0-x)$ where $|\cdot|_0$ denotes density. Suppose $A+S\subseteq B$. On adjoining $X+h$ to $A$ and $Y+h$ to $B$, with density increments $u,v$, one has
$$
 \Phi(A\cup(X+h),B\cup(Y+h))-\Phi(A,B)\le\mu uv.
$$
Indeed the two intersections with the translates are still an admissible pair and have deviations $-u,-v$, so (5) of [transport.md](transport.md) applies. For arbitrarily many such additions the total increase is at most $\mu$ times the product of the two total increments.

For $i\ge0$ set $F_i=\Phi(P_i,P_{i+1})$, $\ell_i=p_{i+1}-p_i$. For arbitrary $U\subseteq D_i$ put $N=(U+S)\cap D_{i+1}$ and denote their densities by $u,n$. Start with the pair $P_i\cup U,P_{i+1}\cup N$ and adjoin the translates indexed by $(i+1)S$. The resulting pair is exactly $P_{i+1},P_{i+2}$. This proves
$$
 F_{i+1}-(F_i+R'n-Ru)\le\mu(\ell_i-u)(\ell_{i+1}-n),
$$
and therefore
$$
 \rho u-n\le c_i=\frac{F_i-F_{i+1}+\mu\ell_i\ell_{i+1}}{R'}.
$$
The right side is nonnegative by taking $U$ empty. Since $F_0=0$, (2) now gives
$$
 \sum_{i=0}^{r-1}c_i=
 \frac{-F_r+\mu\sum_{i=0}^{r-1}\ell_i\ell_{i+1}}{R'}
 \ll \mu r^2\epsilon^2 .
$$
Use the layer transports with these deficits in place of (5), and reflect for the other half. The weights $\rho^{-i}$ are uniformly $1+O(r\mu)$, so the total loss after dividing by $\epsilon$ and scaling to unit capacity gives (6).

For $T$ the intersections in this last argument are only admissible for $T$. A separate projection error for each translate could accumulate, so (6) is asserted only for $S$. No estimate here bounds the number of compatible paths in the other direction. In particular the large exponent triangle can still contain many more than $\mu^{-2}$ shifts.
