# Simultaneous stability under multiplication and addition

Research draft for Teran Upchurch with OpenAI Codex. Partial reduction of the two prime cases of Erdős #1146. This addresses the difficulty at the end of [endpoints.md](endpoints.md) by changing the candidate set. It gives no assertion of invariance for the original minimizer.

Let $p,q$ be 2 and 3 in either order, $G=\mathbb Z/p^d$, and $S_n$ the rectangular family from [endpoints.md](endpoints.md). Write densities as $|A|_0$ and $\partial A=(A+S_n)\setminus A$. Let
$$
 h=\min_{0<|A|_0<1}\frac{|\partial A|_0}{|A|_0(1-|A|_0)}.
$$
For small $h$ and integers $2\le t\le n/2$ with $th\log^3(2t)$ sufficiently small there is a set $B$ with density bounded away from zero and one by absolute constants such that
$$
|(B+S_{n-t})\setminus B|_0\ll th\log(2t),\qquad
 \left|\left(\bigcup_{|j|\le a}q^j B\right)\setminus B\right|_0\le 2a/t   \quad(a\ge1).
 \tag{1}
$$
Thus an arbitrarily bad sequence with $d=o(n)$ exists if and only if one exists with the additional requirements of balanced density and a vanishing joint boundary under the unit multiplier and all the translations. Indeed $h\ge1/(2d)$ by the translation argument in [endpoints.md](endpoints.md), so we may take $t=\lfloor h^{-1/2}\rfloor$ for small $h$ on such a sequence. Even $a=o(t)$ simultaneous multiplier steps then have vanishing cost.

## Producing a small seed

There is an input $X$ of density $x\in[1/5,1/2]$ with $|\partial X|_0\ll h$. Start with a minimizer. If its density exceeds $1/2$, use the negated exterior of its enlarged set. This has density $z=(1-x_0)(1-hx_0)$ for the original density $x_0$, and relative boundary at most $h/(1-h)$. We now have a set of density $u\le1/2$ and boundary at most $2hu$. If $u<1/5$, take a union of translates until the density first reaches $1/5$, at each step taking a translate that adds at least $4u/5$ by averaging. This takes $O(1/u)$ steps and gives density below $2/5$. The union boundary is bounded by the sum of the individual boundaries.

Put $b=1/(4t)$. Starting at $A=X$, while $|A|_0>b$ choose a translate $X+s$ whose intersection with $A$ has density within $|\partial X|_0$ of $x|A|_0$. This is possible since the latter is the mean over $s$ and consecutive intersections differ in density by at most $|\partial X|_0$, using $1\in S_n$. Replace $A$ by this intersection. For $th$ sufficiently small each step retains between $1/10$ and $3/5$ of the current density. Since $\partial(A\cap(X+s))\subseteq\partial A\cup(\partial X+s)$, after $O(\log(2t))$ steps the final set $U$ has $1/(40t)\le u=|U|_0\le 1/(4t)$ and $e=|\partial U|_0\ll h\log(2t)$.

## Controlling collisions of dilates

Choose a uniform $w\in G$ and put
$$
 B_w=\bigcup_{i=0}^{t-1}q^{-i}(U+w).
$$
The total density is at most $tu\le1/4$. The union of the shifts by $q^j$, $|j|\le a$, adds at most $2a$ copies, costing at most $2au$. The translation boundary under $S_{n-t}$ is at most $te$ because $q^i S_{n-t}\subseteq S_n$ for $0\le i<t$.

For $0\le i<j<t$, the expected intersection of the two copies is the probability that $q^i y-w$ and $q^j y-w$ both belong to $U$ for independent uniform $y,w$. The first point is uniform independent of $y$ and the difference is uniform on $p^sG$ with $s=\min(d,v_p(q^{j-i}-1))$. Hence the expected intersection is the mean square of the densities of $U$ on the residue classes modulo $p^s$. This is bounded by $u(u+2s p^s e)$. Indeed any two classes are related by an offset expressible as a sum of at most $2s$ powers of $p$. The total density lost by translation is at most $2s e$, so their conditional densities differ by at most $2s p^s e$. Multiply the resulting bound on the maximum by the mean.

Since $s\le 2+v_p(j-i)$ by the binomial theorem, $p^s$ grows at most linearly in the lag. The mean of $s p^s$ over lags below $t$ is $O(\log^2(2t))$, by grouping lags according to $v_p$. Summing over ordered pairs gives
$$
 \mathbb E_w \sum_{i<j}|q^{-i}(U+w)\cap q^{-j}(U+w)|_0
 \le \tfrac12 t^2 u^2+O(t^2 u e\log^2(2t)).
$$
Thus if $ht\log^3(2t)$ is sufficiently small, there is a $w$ with $|B_w|_0\ge tu/2\ge1/80$, by the first two terms of inclusion-exclusion. This yields (1) with the logarithmic factor specified above.
