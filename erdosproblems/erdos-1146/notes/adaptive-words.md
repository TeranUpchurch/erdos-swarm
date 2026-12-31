# Optimizing the two endpoints locally

Use an arbitrary subset $X$ of the group of order $2^k$. Read low bits one at a time. After any prefix $r$ of length $a<k$ one can stop or continue to both children, with stopping mandatory at $a=k-1$. At a stop choose any $0\le b<k-a$ and use the conditional profile $p_{r,t}$ of [window words](window-words.md). Write $m=2^{k-a-b}$. Use the odds expansion constant $\nu$ at order $m$ with labels $S_{2^{k-a}}$ projected modulo $m$. Put
$$
 B_j(r,b)=2^{-b}\sum_{t=1}^{2^b}\frac{(1+\nu)^j p_{r,t}}{1+((1+\nu)^j-1)p_{r,t}}.
$$
For complete expansion replace the summand by the indicator of positive input, for $j\ge1$.

Let $U_j$ consist of destinations reachable from $X$ using $j$ shifts all divisible by the stopped prefix modulus of the destination. Then
$$
 |X+jS|_0\ge |U_j|_0\ge\sum_{\rm stops}2^{-a} B_j(r,b).
$$
The destination and the entire restricted path stay in a single stopped class. Within that class adding a projected shift bijects the remaining high indices of the corresponding fibers. Each rank therefore expands independently, exactly as for a fixed window. Disjointness of the stopped classes proves the sum. One can additionally restrict the cutoff at each stop by reducing the projected label set used to compute $\nu$ accordingly. This argument needs neither a record nor strong expansion at either deleted end.

To optimize, take the maximum of the best stopping value and the average of the two optimized child values. This gives a lower bound for full growth. A single fixed tree bounds its own restricted coverage. The optimizing tree cannot certify coverage for an arbitrary other tree.

At one step a simpler score for the growth above conditional input density is $h$ times half the expected absolute difference of two independent fiber densities in the class, where $h$ denotes ordinary normalized projected expansion. Indeed the mean of $p_{r,t}(1-p_{r,t})$ over thresholds counts ordered pairs whose first occupancy reaches the threshold and whose second does not. This score dominates $h$ times the conditional fiber variance.

[Checker](check_adaptive_words.py) tests every permitted tree and choice of upper endpoints on all inputs containing zero at order eight and a deterministic sample at sixteen. At order sixteen the optimized value exceeds the best global fixed pair in eight smooth cases across one and two steps. The missing step is a uniform lower bound on the optimized growth, or a structural classification of inputs that evade it. At a stop the decision cannot depend on unrevealed higher bits.
