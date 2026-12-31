# Preserving every value while balancing the projection

Research draft for Teran Upchurch with OpenAI Codex. This gives a second projection tree, aimed at low loss. The maximum identities of [the sorted tree](sorting-tree.md) are not assumed for this new tree. There is an exact correction to them.

## All legal two-child reorderings

Use the same integer potential $g$ on order $2D$ and projected labels. As before $l\le u$ are the low and high values over each residue modulo $D$, differing by one on $B$ and equal elsewhere. Join $x,y\in B$ whenever $y=x+s\bmod D$ for some label and $l(y)=l(x)+1$. Treat connectivity as undirected.

At each pair distribute its two values between the two children in either order. Both children are admissible **if and only if** the choice is constant on each connected component of this graph. When both ends are mixed, the only possible violation is a low source followed by a high destination with low values differing by one in the forward direction. If exactly one end is mixed, either choice is already one of the two sorted comparisons. Thus the claim holds. In the original group each tight edge between mixed pairs must send the high lift to the high lift, since otherwise it also sends the low lift to the high lift. Consequently every walk in a component has a consistent lift, including each individual realization of a projected edge.

For component sizes $b_i$, put
$$
 \Delta(g)=D^{-1}\min_{\sigma_i=\pm1}\left|\sum_i \sigma_i b_i\right|.
$$
The minimum is zero for an empty list. It is at most the largest component fraction by greedy signing, and can be smaller. Making a minimizing choice at every node, the proof of the variance identity now gives
$$
 4\operatorname{Var} f=\Sigma\Delta(g)^2. \tag{1}
$$
Here the sum is over this newly constructed tree. In particular a uniform bound on the sum of squared largest component fractions, or just on the squared discrepancies, for a suitable choice of admissible reorderings would settle the positive direction. The identities concern the actual original projected labels at each node.

## Accounting for asymmetric children

Write $v_1,v_2$ for the chosen children and $d_x=(l(x)+u(x))/2$. The variance difference of the children is
$$
 \operatorname{Var} v_1-\operatorname{Var} v_2
 =2D^{-1}\sum_i\sigma_i\sum_{x\in B_i}(d_x-\overline d)
$$
when a positive sign gives child one the high value. Let $V_D$ be the maximum variance of an admissible integer function on the quotient with these labels. Then every choice satisfies
$$
 \operatorname{Var}g - V_D
 \le \frac{(\sum_i\sigma_i b_i)^2}{4D^2}
 -\left|D^{-1}\sum_i\sigma_i\sum_{x\in B_i}(d_x-\overline d)\right|. \tag{2}
$$
Indeed the larger child variance is their average plus half the absolute difference. For strict variance gain the right hand side must be positive for every signing. Thus near cancellation of sizes requires even stronger cancellation of centered height sums.

In particular if $D$ is even, **a signed size sum of one precludes strict gain**. Then $|B|$ is odd, so $2D\overline d$ is odd. Multiplying the signed centered sum inside the absolute value, including its factor $D^{-1}$, by $2D^2$ gives an odd integer. Its absolute value before scaling is at least $1/(2D^2)$, whereas the first term is $1/(4D^2)$. If a signed size sum is two, strict gain requires $\overline d$ to be a half integer (including integers). Indeed the signed sum of uncentered $d_x$ is integral, and $\overline d$ is a multiple of $1/D$ since $|B|$ is even. Any nonzero second term is then at least $1/D^2$.

## The cost of adapting the tests

At a node with a test $T\subset tS$ containing zero, let $e_T$ be the original competition indicator of the sorted tree. Define $e'_T$ similarly using the actual children instead of the two starts upstairs, namely
$$
 e'_T(x)=\min(M_Tv_1(x),M_Tv_2(x))-M_Tl(x).
$$
It is again zero or one and the maximum of the two envelopes is still $M_Tu$. Hence for fixed $T$,
$$
 \Sigma\mathbb E(e_T-e'_T)=2\mathbb E(M_T f-f)\le2t .
$$
The term $e'_T$ counts splitting the preferred high targets between the children. It is zero if at each $x$ all maximizing pairs are mixed and their high values go to the same child, or a maximizing pair is constant, with either condition checked separately for each $x$. One may enforce this by joining the mixed maximizing targets whenever none of the maximizing pairs is constant. This may enlarge the components, an explicit cost in (1).

The same upper bound holds with node-dependent tests when each child uses a subset of the test inherited from its parent, and each local pair $e_T,e'_T$ uses the parent's own test before thinning. This follows by telescoping, since replacing a child's inherited test by a subset can only decrease its envelope. In particular the sorted tree permits adaptive thinning with the original bound on total positive competitions. Arbitrary enlargement is not justified.

No uniform estimate on (1) is proved. Binary powers alone permit the binary digit sum, with mixed pairs connected by tight edges at every level and unbounded variance. Any proof must use the other labels.
