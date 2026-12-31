# Adding shifts by comparison on the original group

For a generating family $S$ containing zero on a finite abelian group write $h(S)$ for the minimum of the gain in density divided by input density times its complement. Given any $t$, set
$$
 T=S\cup\{d:d-t,d+t\in S\}.
$$
Suppose $t$ is a sum of $l$ signed members of $S$. Then
$$
 0\le h(S)^{-2}-h(T)^{-2}\le l^2/2.
$$
In particular a single smooth shift $t=1$ adds both 5 and 7 via 4,6,8 for all sufficiently large dyadic groups. On a group of even order the half-turn comparator adds all half-turn translates if the half-turn itself is available.

## Proof

Let $X$ minimize the ratio, $Y=X+S$, with densities $x,y$, and put $v=x(1-x)$, $e=y-x$, $m=|(X+t)\setminus X|/|G|$. Use the union and intersection of $X$ with $X+t$ as the two inputs, and do the same for $Y$. Adding any original label sends each copy into its corresponding output. Adding a new label sends each copy into the opposite output, so the enlarged family works for both comparisons at once.

The average output excess is $e$ and the average input variance is $v-m^2$. Thus $h(T)(v-m^2)\le e$, valid even for empty or full children. Subtracting squares gives
$$
 h(S)^{-2}-h(T)^{-2}
 \le (2v m^2-m^4)/e^2\le 2v l^2,
$$
since the translation defect is subadditive, symmetric, and at most $e$ on $S$. This proof uses both outputs before replacing them by their actual neighborhoods. It also works with any simultaneous collection of new labels sharing this offset. The bound applies sequentially with signed costs computed in the current family.

## A limitation and a target

Each step at most doubles the number of labels, because every new label lies in $S+t$. Thus filling the group from the original smooth family requires at least $k-O(\log k)$ steps. Paying the universal constant per step in that strategy cannot yield a uniform estimate. The sharper loss above suggests looking for many steps with small normalized translation defects at the respective minimizing inputs, or for one comparison that adds a family already known to have uniform expansion.

[Exact checker](check_midpoint_growth.py) tests every nonempty proper input at orders 4, 8 and 16 for each genuinely enlarging offset in the smooth and binary families, along with the inverse-square inequality.
