# Exact shared costs for the whole binary projection tree

Research draft for Teran Upchurch with OpenAI Codex. This switches from discarding singleton fibers in the reflected graph to sorting both lifts of an integer distance. One budget counts competing maxima over **all** labels at every stage. Another gives an exact identity for each translation. The remaining issue is lower bounding these costs from the variance.

Take $N=2^k$, $S=S_N$ including zero and an integer $f$ with $f(x+s)\le f(x)+1$ for $s\in S$. By [vertex distance](vertex-distance.md) arbitrarily large variance is necessary for failure and by its incoming estimate it suffices for failure. At each node of order $2D$ replace the function $g$ by the two functions on residues modulo $D$
$$
 l(x)=\min(g(x),g(x+D)),\qquad u(x)=\max(g(x),g(x+D)).
$$
Both satisfy the same forward inequality for every original label by the lift bijection. Since $D$ is an original step and interchanges the lifts, $u-l$ takes values zero and one. Put $\delta=\mathbb E_x(u-l)$ at this node. For any node statistic $b$ let $\Sigma b$ denote its sum over all internal nodes with weight $2^{-j}$ at tree depth $j$, counting both children even if identical.

## Variance account

The multiset of values is preserved, and the difference of child means is $\delta$. Total variance therefore gives
$$
 4\operatorname{Var} f=\Sigma\delta^2 . \tag{1}
$$
This includes every level without changing the optimization problem at an intermediate level.

## One budget for competitions between labels

Fix a nonempty $T\subseteq tS$ containing zero, $t\ge1$. Write $M_T g(x)=\max_{s\in T}g(x+s)$. At a quotient point $x$ define
$$
 e_T(x)=\min(M_Tg(x),M_Tg(x+D))-M_T l(x).
$$
It is always zero or one. Indeed minimum of maxima dominates maximum of minima. Also $\max(M_Tg(x),M_Tg(x+D))=M_Tu(x)\le M_Tl(x)+1$. The event $e_T(x)=1$ occurs exactly when the two starts each reach a high lift at the largest possible height, and none of the maximizing target pairs has both lifts at that height. Equivalently, among maximal targets the lifts of the chosen steps prefer both orientations. A single target pair with two different step lifts can give this event.

Sorting the two original maxima now gives an exact excess at the lower child. Subtract the unchanged mean of $g$ and telescope to obtain
$$
 \Sigma\mathbb E e_T=2\mathbb E(M_T f-f)\le2t. \tag{2}
$$
There is no factor for the number of labels or levels. Replacing $g$ by $-g$ and $T$ by $-T$ gives the same budget for competing minima. Both versions concern the same tree, with the children interchanged. In particular for any distribution of subsets $T$ fixed independently of the node, their expected cost has the same bound. The actual maximizing steps can depend on the node and the starting point.

## A separate exact test for every offset

For an arbitrary residue $s$, consider the two pairs above $x$ and $x+s$ modulo $D$. Let $c_s(x)$ be one if both are mixed and translation by $s$ interchanges low and high, zero otherwise. The mean over the two lifts of the squared increments before sorting exceeds its counterpart after sorting by exactly $c_s(x)$. In the only nontrivial case the two differences $b-1,b+1$ become $b,b$. Thus
$$
 \Sigma\mathbb E c_s=\mathbb E|f(x+s)-f(x)|^2. \tag{3}
$$
In particular this is bounded absolutely for pure powers of two by the tail in [exponential thinning](exponential.md). For any smooth $s\le N/R$ when the range is at most $R$, the same holds by [the marked interval bound](distance.md). For unrestricted uniform $s$ the left side averages to $\tfrac12\Sigma\delta^2$ since the target pair and lift are uniform. This recovers twice the variance.

## A sharper test with only two labels

For $T=\{0,s\}$ the event $e_T(x)=1$ is exactly $c_s(x)=1$ together with equality of the two low heights. In fact a larger of two unequal low heights supplies a whole pair at or above the other high height. Thus
$$
 \Sigma\mathbb E[c_s(x)1_{l(x)=l(x+s)}]=\mathbb E|f(x+s)-f(x)|.
$$
For every allowed $s$ this is at most two without any cutoff, by zero mean of the increment. This does not assert that all crossings are counted by the full maximum test. Another label can hide the competition.

For a positive answer it would suffice to prove that some common choice or distribution of tests forces total competitions growing without bound whenever (1) diverges, with fixed $t$. The identities do not show this. In particular, local height differences can hide crossings and a test chosen separately at every node does not telescope.
