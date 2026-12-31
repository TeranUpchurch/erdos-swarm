# An exact flow at maximum variance and the cost of missing squares

Research draft for Teran Upchurch with OpenAI Codex. This changes the objective from maximizing the count of disjoint rises in [rise matching](rise-matching.md) to weighting the rises of a variance maximizer. The weights obey a product rule on every tight square. There is no full solution.

Let $G$ be a finite abelian group and $S$ a generating set including zero. Maximize variance over integer functions satisfying $f(x+s)-f(x)\le1$ for all $s\in S$. A maximum exists after fixing the minimum to zero by finite directed diameter. Any real admissible function can also be rounded by flooring after a common uniform offset, preserving the inequalities and having original expectation at every site. Convexity of variance gives the same supremum. For the smooth problem, uniform boundedness of these maxima is equivalent to positive expansion by [vertex distance](vertex-distance.md).

Write $h(x)=f(x)-\overline f$, $V=\mathbb E h^2$, $N=|G|$. An edge $x\to x+s$ is tight when its increment equals one. All sums of weights below use counting measure.

## A positive flow with a product rule

For any nonempty proper set $U$ closed under following tight edges, $f-1_U$ is admissible. Thus
$$
 \sum_{x\in U}h(x)\ge |U|(1-|U|/N)/2>0.
$$
In particular the undirected tight graph is connected. There exist real numbers $v_x$ such that the weights
$$
 w_s(x)=\exp(v_{x+s}-v_x)
$$
on tight edges and zero on other edges satisfy
$$
 \sum_s(w_s(x-s)-w_s(x))=h(x).
$$
To prove this, minimize $\sum_{x\to y}\exp(v_y-v_x)-\sum_x h(x)v_x$ over mean-zero vectors, with the first sum over tight edges. This function is coercive. Otherwise take a sequence of unbounded norm on a fixed sublevel and extract a limiting unit direction. A positive increment along an edge in that direction would force exponential growth. Hence the limiting vector is nonincreasing along tight edges. Its negative is nonconstant and nondecreasing, so decomposing that negative into a constant plus positive multiples of closed upper levels gives strictly positive inner product with $h$. This implies linear growth of the objective along the sequence, a contradiction. At a minimum the gradient vanishes since its sum is zero. Dotting the divergence equation with $h$ gives total weight $NV$.

Whenever one ordering of a tight path exists from a point, every permutation of its labels is tight there since the total rise equals its length. The product of the weights along every such ordering is the same by cancellation of the exponent differences.

## An identity for any length

Let $X_s$ act on the orthonormal point basis by $X_s e_x=\sqrt{w_s(x)}e_{x+s}$. These operators commute by the product rule. With $H$ diagonal with entries $h(x)$, we have
$$
 \sum_s [X_s,X_s^*]=H,\qquad [H,X_s]=X_s,
$$
using $[A,B]=AB-BA$. For any product $T$ of $j$ operators, or a linear combination of products of length $j$,
$$
 \sum_s\|[X_s^*,T]\|_{\rm HS}^2=j\|T\|_{\rm HS}^2. \tag{1}
$$
Indeed the adjoint of the map $Z\mapsto[X_s^*,Z]$ in the Hilbert-Schmidt inner product is $Z\mapsto[X_s,Z]$. Since $[X_s,T]=0$, the double commutator is $[[X_s,X_s^*],T]$. Sum and take the inner product with $T$.

## The outgoing weights remain close along long paths

Fix a word of length $j$ and sum $d$, and put $A(x)=\|Te_x\|^2$ for its product $T$. For $A(x)>0$ every outgoing label at $x+d$ is also outgoing at $x$, by moving the last step to the front. Moreover
$$
 \sum_{x:A(x)>0} A(x)
 \sum_{s:w_s(x)>0}
 \frac{(w_s(x)-w_s(x+d))^2}{w_s(x)}
 \le j\sum_x A(x). \tag{3}
$$
Indeed the column at $x+s$ of the commutator in (1) has squared norm
$$
 (\sqrt{A(x+s)w_s(x+d)}-\sqrt{A(x)w_s(x)})^2 .
$$
Since $A(x+s)w_s(x)=A(x)w_s(x+d)$ by commutation, this gives precisely the claimed term when $w_s(x)>0$. Omitting columns only decreases the sum. In particular the entire weight of labels lost between the two ends has weighted mean at most $j$. This works for each word separately, without summing over all label choices.

## Consequence for missing squares

For $j=1$, sum (1) over $T=X_t$. Write $O(x)=\sum_s w_s(x)$ for the outgoing weight. We get
$$
 \sum_x\sum_{s,t:\ f(x+s+t)\ne f(x)+2} w_s(x)w_t(x)\le NV. \tag{2}
$$
In fact at a point with both outgoing steps tight, apply $[X_s^*,X_t]$ to $e_{x+s}$. Its second term has magnitude $\sqrt{w_s(x)w_t(x)}$. The first vanishes when the square is missing. The test columns $x+s$ are distinct for fixed $s,t$. All remaining terms in (1) are nonnegative. Since $\sum O(x)^2\ge NV^2$, under a random starting point weighted by $O(x)^2$ and two independent outgoing labels with probabilities proportional to their weights, the square fails with probability at most $1/V$ when $V>0$.

For each individual label with $2s\in S$, $X_s^2=0$. Its self-commutator therefore has squared norm $2\sum_x w_s(x)^2$. Applying (1) just to $T=X_s$ gives $2\sum_x w_s(x)^2\le\sum_x w_s(x)$. In the smooth problem this applies to all positive labels through half the order.

The estimate does not force incompatible sums to have positive weight independent of $V$. For binary powers alone the digit sum permits many complete squares. Further use of the actual smooth labels is necessary.
