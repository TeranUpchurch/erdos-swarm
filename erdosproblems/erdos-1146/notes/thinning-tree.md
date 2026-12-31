# What the projection loses when the available shifts shrink

Research draft for Teran Upchurch with OpenAI Codex. This implements the thinning in [balanced reordering](balanced-tree.md) on the [sorted tree](sorting-tree.md). It gives an additional bound on fluctuations between siblings.

At a node $g$ take $T$ containing zero and put $b(g)=\mathbb E(M_Tg-g)$. Each child can use any subset of the inherited labels containing zero, chosen separately. Write $c(g)=\mathbb E e_T/2$ for the competition cost and $r(g)$ for the mean over both children and their sites of the decrease in the maximum after pruning. For one-step tests this decrease is exactly the indicator that there was a rise and every rising label was deleted. Set $j(g)=(b(u)-b(l))/2$ with $u,l$ the sorted children and put $a=c+r$. The two child values are $b(g)-a(g)\pm j(g)$ by the sorting identity.

Use $\Sigma$ for summation weighted by the probability of visiting each internal node on a fair branch. Since leaf gains vanish, telescoping the first and second powers yields
$$
 \Sigma a=b(f),\qquad
 \Sigma j^2=\Sigma(2b a-a^2)-b(f)^2\le 2b(f)-b(f)^2\le1 .
$$
Here $0\le b\le1$. Thus both the loss and the squared fluctuation across siblings have bounded totals even for adaptive thinning. The subset restriction matters.

For a positive answer it would suffice to bound the squared mixed fractions from sorting in total by a constant times these two accounts plus a bounded error, for some nested tests. This is false for binary powers alone. For the digit sum both children have identical gains at every level with the standard cutoff, and variance grows linearly in the number of digits.
