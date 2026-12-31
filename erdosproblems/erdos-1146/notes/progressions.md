# Cyclic projection along a smooth progression

Local research draft for Teran Upchurch with OpenAI Codex. Partial result for Erdős #1146. The step of the progression may contain arbitrary powers of three. The argument does not need a subgroup of index equal to the step.

Let $N=2^k$, $G=\mathbb Z/N$ and let $S$ be the smooth shifts through $N$, including zero. Use densities on $G$. For $X$ of density $x\in(0,1)$ put $Y=X+S$, $\epsilon=|Y|_0-x$, $v=x(1-x)$. Let $h_\ell$ be the least normalized expansion by the corresponding shifts on $\mathbb Z/2^\ell$, as in [distance.md](distance.md).

Let $L=2^\ell$, $R=2^b$, and let $m$ be any positive smooth number with $mLR\le N$. Write
$$
 U(w)=\frac{1}{LR}\sum_{i=0}^{LR-1}1_X(w+im).
$$
Then
$$
 h_\ell\left(v-\operatorname{Var} U-b\epsilon\right)
 \le (1+1/R)\epsilon .
 \tag{1}
$$
In particular the mean variance of $X$ on these progressions satisfies
$$
 \mathbb E_w U(1-U)\le \big((1+1/R)/h_\ell+b\big)\epsilon .
$$
The coefficient of $\epsilon/h_\ell$ approaches one, while the loss due to the number of periods is only logarithmic in $R$.

## Proof

For $0\le i<L$ write $p_i(w)$ for the mean of $1_X$ at the $R$ points $w+m(i+jL)$ with $0\le j<R$. Use $y_i(w)$ for the analogous mean of $1_Y$. Write $c_i(w)=\max(y_i(w),y_i(w+mL))$.

For $s=0$ or smooth $s\le L$ we have $p_i(w)\le c_{(i+s)\bmod L}(w)$. Indeed $ms\in S$, and all $R$ terms arrive either in the original stack or in the stack shifted by one period. For uniform $t\in(0,1)$ set
$$
 B(w,t)=L^{-1}\#\{i:p_i(w)>t\},\qquad
 C(w,t)=L^{-1}\#\{i:c_i(w)>t\}.
$$
The cyclic problem at order $L$ gives $C-B\ge h_\ell B(1-B)$ even for empty or full inputs.

The cost of wrapping can be estimated on the boundary scale. Write $z=w+im$. Cancellation of all intermediate terms gives
$$
 c_i(w)-y_i(w)
 = R^{-1}\big(1_Y(z+mLR)-1_Y(z)\big)_+.
$$
Its mean is at most $\epsilon/R$. In fact $X+mLR\subseteq Y$ and $X\subseteq Y$, so the density of $(Y+mLR)\setminus Y$ is at most $\epsilon$, and the opposite difference has equal size. Thus $\mathbb E(C-B)\le(1+1/R)\epsilon$.

We have $\mathbb E_t B=U$. By convexity of the squared norm,
$$
 \mathbb E_w\operatorname{Var}_t B(w,t)
 \le L^{-1}\sum_i\mathbb E_w p_i(1-p_i).
$$
The latter mean equals the average over two uniform indices $j,j'$ in $[0,R)$ of the density of $(X+|j-j'|mL)\setminus X$. Each such offset is a sum of at most $b$ allowed shifts by binary expansion, so it costs at most $b\epsilon$ by subadditivity. The variance decomposition gives (1).

## Longer shifts on the quotient

For $1\le J\le R$ let $h(L;J)$ be the corresponding minimum on $\mathbb Z/L$ using all smooth numbers up to $JL$ and zero. Then
$$
 h(L;J)(v-\operatorname{Var}U-b\epsilon)\le(1+J/R)\epsilon .
 \tag{1a}
$$
Use $c_i(w)=\max_{0\le a\le J} y_i(w+amL)$. Every allowed step wraps at most $J$ times. The excess of the maximum over $y_i(w)$ is bounded by the sum of positive increments along these $J$ consecutive windows, each costing at most $\epsilon/R$ on average. This proves (1a) with no other change.

In fact write $V(M,u)$ for the mean of $P(1-P)$ where $P$ is the density in a length-$M$ progression of step $u$ with uniform start. Keeping the exact variance estimate instead of $b\epsilon$ gives
$$
 0\le V(LR,m)-V(R,mL)\le \frac{1+J/R}{h(L;J)}\epsilon .
 \tag{1b}
$$
The lower bound is the concavity of $P(1-P)$ applied to the $L$ stacks. The upper bound follows from the proof of (1a). In particular $V(R,mL)\le2\epsilon/h_b$ when $b\ge1$, by (1) with one period. This can improve on $b\epsilon$ for large $b$.

## Consequence for the frequency distribution

Let $\nu$ be the distribution of squared nonconstant Fourier coefficients of $1_X$, normalized by $v$. For $z\in\mathbb R/\mathbb Z$ put $D_M(z)=M^{-1}\sum_{j=0}^{M-1}e^{2\pi i jz}$. Parseval identifies $\operatorname{Var} U/v$ with $\mathbb E_\nu|D_{LR}(m\alpha)|^2$. In particular for $A\ge1$,
$$
 \Pr_\nu\left(\|m\alpha\|\ge A/(LR)\right)
 \le \frac{(1+1/R)/h_\ell+b}{1-1/(4A^2)}\frac{\epsilon}{v}
 \tag{2}
$$
by the geometric series estimate. All these inequalities hold with the same $\nu$. There is no justification for taking the probability of a union over all $m$ with this bound.

The remaining issue is to control $\operatorname{Var}U$ for at least one progression, or use a combination of progressions with costs that stay bounded across all scales.
