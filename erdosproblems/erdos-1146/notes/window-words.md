# Shortest paths with every label in the same window

Use the minimizing pair $X,Y$ and the parameters of [transport](transport.md), with $N=2^k$. For $a,b\ge0$ and $a+b<k$, put $m=2^{k-a-b}$, and use the smaller label set $T=2^a S_m$ (representatives strictly below $m$). Require only that the minimizing ratio at $m$ is at least $\mu$, interpreting complete expansion as infinite. All letters must be divisible by $2^a$ and smaller than $2^{k-b}$.

For each $r$ modulo $2^a$ and $1\le t\le2^b$, let $p_{r,t}$ be the proportion of $i$ modulo $m$ for which at least $t$ points
$$
 r+2^a(i+mj),\qquad 0\le j<2^b
$$
belong to $X$. Write $p$ for the random entry with uniform indices, so $\mathbb E p=x$, and set $W=\operatorname{Var}p$.

Let $c=(1+\mu(1-x))/(1+\mu x)$ as in [reverse supply](sharp-prefix.md), $D=(1+\mu)^n$, $F_n(z)=Dz/(1+(D-1)z)$. The proportion of the full group in $X+nS$ but absent from $X+nT$ is at most
$$
 x+\epsilon\sum_{i=0}^{n-1} c^i-\mathbb E F_n(p)
 \le x+\epsilon\sum_{i=0}^{n-1} c^i-F_n(x)+D(D-1)W.
$$
In particular, when $n\mu\le1/4$, this is $O(n^3\mu\epsilon^2+n\mu W)$. On the outermost layer, any surviving representation must be shortest. This differs from testing whether just one letter can be placed in a window.

## Proof

Adding a particular member of $T$ sends the $j$ indices bijectively to the next fiber, including the carry. Every threshold set therefore grows at least by the smaller shift system, so a profile entry $z$ becomes at least $F_1(z)$ by solving the minimizing inequality. Iterate the increasing map, whose odds multiplier is $1+\mu$. Averaging gives the lower bound for restricted growth. The full layers have successive upper bounds $\epsilon c^{i}$ by reverse supply. Taylor's theorem gives the second inequality since $|F_n''|\le2D(D-1)$.

For the order estimate, put $x_i=F_i(x)$. The first increment is $\epsilon$, and successive increments have ratio
$$
 (1+\mu)/[(1+\mu x_i)(1+\mu x_{i+1})].
$$
Since $x_i-x\le i(1+\mu)^i\epsilon$ and $c-F_1'(x)=\mu^2x(1-x)/(1+\mu x)^2$, the difference of that ratio from $c$ is $O((i+1)\mu\epsilon)$. All partial products are bounded in the stated range. Telescoping products and summing gives the cubic term.

For fixed $a,b$, $W=O_{a,b}(\epsilon^2)$. Indeed shifts within the $j$ fibers cost at most $b$ binary moves and move at most $b\epsilon$ of the whole group out of $X$. Averaging over such shifts bounds the mean of $u(1-u)$ for fiber occupancy fractions $u$ by $b\epsilon$. A nonconstant fiber has $u(1-u)\ge 2^{-b-1}$, so even within a fixed residue the proportion of nonconstant fibers is $O_{a,b}(\epsilon)$. The residue means differ by at most $2^a a\epsilon$ by translating between any two residues by a nonnegative difference modulo $2^a$. This proves the assertion, but costs grow rapidly with the deleted widths.

[Exact checker](check_window_words.py) tests both the entrywise inequality and the total missing mass through order 16. The main gap is obtaining small $W$ when the surviving window is narrow enough to force a contradiction. The argument does not let the window depend on the destination.
