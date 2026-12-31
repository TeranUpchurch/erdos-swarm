# A pointwise inequality for every displacement

Research draft for Teran Upchurch with OpenAI Codex. This strengthens the averaged [tight flow](tight-flow.md) calculation. It applies at every vertex, with the same weighted Laplacian for every word and no loss depending on the size of the generating set.

Use the flow $w_t(x)$, its logarithmic potential $v$ and the centered heights $h$ from tight flow. Define
$$
 \mathcal L g(x)=\sum_t w_t(x)(g(x+t)-g(x))
          +\sum_t w_t(x-t)(g(x-t)-g(x)).
$$
For $d\in jS$ let $A(x)=\exp(v_{x+d}-v_x)$ if $f(x+d)=f(x)+j$, zero otherwise. It is the weight product along any expression of $d$ by $j$ terms. Then
$$
 \mathcal L A(x)+j A(x)\ge0. \tag{1}
$$
At any point with $A(x)>0$ the left side equals
$$
 \sum_{t:w_t(x-t)>0} w_t(x-t)
       \frac{(A(x)-A(x-t))^2}{A(x-t)}
 + A(x)\sum_{t:w_t(x-t)=0}w_t(x+d-t). \tag{2}
$$
No denominator in the first sum vanishes.

## Proof

At a zero of $A$ inequality (1) is automatic. Else put $y=x+d$. The outgoing part of $\mathcal L A$ is $A(x)(O(y)-O(x))$ by the product rule $w_t(x)A(x+t)=A(x)w_t(y)$. For an incoming edge at $x$, appending the word to it and permuting steps gives $A(x-t)>0$ and $w_t(y-t)=w_t(x-t)A(x)/A(x-t)$. Since incoming weight minus outgoing weight is $h$ and $h(y)-h(x)=j$, adding $jA(x)$ to the outgoing part gives $A(x)(I(y)-I(x))$, where $I$ is incoming weight. Adding the incoming part of the Laplacian and simplifying gives (2).

For example the positive semigroup $\exp(u\mathcal L)$ satisfies $\exp(u\mathcal L)A\ge e^{-ju}A$ for $u\ge0$ by differentiation. Positivity follows by adding a large scalar multiple of the identity before expanding the matrix exponential. Every nonnegative linear combination of products with the same length obeys (1).

## Uniform bounds within incompatible families

Suppose $U\subset S$ and $s+t\in S$ for all $s,t\in U$, including repeats. Put $W=\sum_{s\in U}w_s$. At a maximum point $x$ with $W(x)>0$, each outgoing step $t\in U$ of positive weight has $W(x+t)=0$, since a second such rise would contradict the shortcut. Thus $\mathcal L W(x)\le-W(x)^2$. Also for every active $s\in U$, $w_s(x-s)=0$ and $w_s(x+s-s)=w_s(x)$, so the second sum of (2) includes $w_s(x)^2$ after multiplication by $A(x)=w_s(x)$. Therefore
$$
 W(x)-W(x)^2\ge\sum_{s\in U}w_s(x)^2,\qquad
 \max W\le\frac{|U|}{|U|+1}.
$$
In particular $w_s\le1/2$ everywhere if $2s\in S$. For smooth labels $s,2s$ with $4s$ in range the total is at most $2/3$. This controls concentrations at a single point as well as averages.

## Arbitrary subfamilies at a maximum

For arbitrary $U\subset S$ and $x$ maximizing $W$, put $B_t=\{s\in U:s+t\in S\}$. In particular when $t$ is an active step and $B_t=U$, the full loss $W(x)w_t(x)$ is charged at that step. When $B_t$ is proper, weight can instead transfer to other labels, so the same argument cannot simply charge their individual losses using only the maximum of the sum.

These pointwise tests still allow many labels without shortcuts between them. A bound on $O$ independent of the order would prove the positive answer because its mean equals the variance. No such bound is established here.
