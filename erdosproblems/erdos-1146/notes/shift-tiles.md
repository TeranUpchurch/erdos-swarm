# Comparing an arbitrary list of smooth translates

Let $X$ minimize ordinary normalized expansion $h$ under $S$, with $Y=X+S$, densities $x,y$, gain $e=y-x$ and $v=x(1-x)$. Choose a nonempty list $H=(h_1,\ldots,h_m)$ in $S$ and enlarge the shifts to
$$
 T=\{d:\exists\pi\text{ a permutation},\ d+h_i-h_{\pi(i)}\in S\ \forall i\}.
$$
This includes $S$ via the identity. In general a permutation need not be an involution.

For each threshold from 1 to $m$, use points covered at least that often by the translates $X+h_i$, and similarly for $Y$. For each $d$ its matching maps distinct covering indices to distinct covering indices at the destination. Thus all thresholds satisfy the enlarged shift constraint. Let $p$ be the input density at a uniform threshold. Then
$$
 h(T)(v-\operatorname{Var}p)\le e,\qquad
 \operatorname{Var}p\le\min\{xe,(m-1)e^2\}.
$$
Indeed the mean densities are $x,y$. Every input threshold lies inside $Y$, so $p\le x+e$. The mean gives $p\ge x-(m-1)e$, and also $p\ge0$. Now bound the variance by the product of deviations to the two endpoints by averaging the nonnegative product of distances to those endpoints.

Consequently
$$
 0\le h^{-1}-h(T)^{-1}\le x,\qquad
 0\le h^{-2}-h(T)^{-2}\le (m-1)/2.
$$
The second inequality follows from the first variance bound on the loss of the reciprocal, using $(h^{-1}+h(T)^{-1})\le2v/e$. The first estimate is independent of the number of translates. Different lists may give different threshold sets, so pooling all their shifts is unjustified.

[Search](search_shift_tiles.py) exhausts four distinct members of $S$ and tests the three pairings and six four-cycles by intersecting bit masks. Outside $S$ no fixed point is possible. It checks the maximum total count by direct permutation enumeration at the winning list. For $H$ a subgroup this construction simply adds $H$ to $S$ and amounts to quotienting.
