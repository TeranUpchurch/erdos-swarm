# What the neighborhood comparison cannot decide by itself

Research example for Teran Upchurch with OpenAI Codex. This is **not a counterexample to #1146**. The construction omits genuine shifts. It tests [the positive restricted neighborhood comparison](full.md) separately from the other properties of a minimizing pair.

There are dyadic orders $M=2^k$ and families $F\subset S$ obtained from the actual smooth shifts by deleting a vanishing fraction of them, with the following properties.

* A set $X$ of density $1/2$ has boundary of order $n^{-1/2}$ under $F$, for a parameter $n\to\infty$.
* Simultaneously for each $1\le j\le n$ and every sequence of the positive restricted families specified below, the density of $(X+jF)\setminus (X+T_1^++\cdots+T_j^+)$ is at most $2n2^{-g}$, where $g=2^n$. The restrictions include all the fixed polynomial widths in the inverse boundary ratio used in [full.md](full.md).
* Restoring just **one** omitted smooth shift makes the boundary of this same $X$ tend to $1/2$.

## Construction

Let $n$ be odd and at least three, $g=2^n$, $w=(5n+2)g$, $k>2w$. Use binary positions numbered from zero. Select
$$
 p_i=k-5g(n+1-i),\qquad i=1,\ldots,n,
$$
and let $f$ count the selected ones. Set $t=(n-1)/2$ and $X=\{f\le t\}$. Retain zero and every smooth shift $h=2^u3^v<M$ satisfying
$$
 h<2^{k-w}\qquad\text{or}\qquad 3^v<2^g.
$$
This is $F$. At most $(w+1)(1+\log_3 M)$ shifts were omitted by counting possible $u$ for each $v$. There are $\gg k^2$ shifts in $S$, by taking $u\le k/3$ and $v\le k/4$. We will choose $k$ with $w/k\to0$.

For each step we may choose $0\le d\le g$, $1\le b\le g$, $a\ge0$ with $3^a<2^b$. Define
$$
 T^+=F\cap\{2^{d+u}3^{a+v}:u,v\ge0,\ 2^u3^v\le2^{k-d-b}\}.
$$
It contains the small shift $2^d3^a$ and each $2^{p_i}3^a$. These inclusions use $p_i\le k-5g$ and $p_i>d$. The choices may vary at every step.

Call a target word $y$ good if for each $i$ both blocks
$$
 [p_i-g,p_i-1],\qquad [p_i+g,p_i+2g-1]
$$
contain a one. At most $2n2^{-g}$ of the words are bad as a fraction of $M$.

## Upper bound for membership

Suppose $y$ is good and belongs to $X+jF$, $1\le j\le n$. Subtract the ordinary integer sum of the $j$ shifts, reducing the result modulo $M$. If a selected one at $p_i$ becomes zero, some shift must have a set bit in $[p_i-2g,p_i]$. Indeed, in the absence of such a bit all contributions modulo $2^{p_i+1}$ sum to less than $j2^{p_i-2g}\le2^{p_i-g}$. The first good block ensures that no borrow reaches $p_i$.

A shift below $2^{k-w}=2^{p_1-2g}$ hits none of these intervals. Every other retained shift has all its set bits within $g$ consecutive positions, so it hits at most one interval. Consequently $f(y)\le t+j$.

## Lower bound for membership

Conversely, suppose $y$ is good and $f(y)\le t+j$. Choose $\max(0,f(y)-t)$ selected ones to clear. Assign each to a different step. At the step with parameters $d,a,b$ assigned position $p_i$ subtract $2^{p_i}3^a$. This number is odd after division by $2^{p_i}$ and less than $2^{p_i+g}$. The second good block stops any borrow before the next selected position. These subtractions clear precisely the chosen selected ones.

At unused steps subtract $2^d3^a$. Their sum is at most $n2^{2g}<2^{p_1-g}$, so no borrow reaches the first selected bit. The resulting word is in $X$. This proves equality of both membership tests with $f(y)\le t+j$ on every good target, uniformly for all listed choices.

For $j=1$ the boundary density under $F$ therefore equals
$$
 2^{-n}\binom{n}{t+1}+O(n2^{-g})\asymp n^{-1/2}.
$$
The ratio of the boundary to the product of the two side densities has the same order. In particular all fixed powers of its reciprocal are eventually below $g$.

## The omitted shift

For fixed $n$, put $z=1/2+\sum_i 2^{p_i-k}$, which does not depend on $k$. By density of the positive orbit of the irrational rotation by $\log_2 3$, choose an integer $v$ as large as desired with
$$
 z<2^{\{v\log_2 3\}-1}<z+2^{p_1-k-g}.
$$
The required interval is inside $(1/2,1)$. The density follows also from the pigeonhole principle by iterating an arbitrarily small nonzero rotation in either direction. Choose $3^v\ge2^g$ and take $k>\lfloor v\log_2 3\rfloor+1$ as large as necessary, in particular $k>nw$. Then
$$
 h=2^{k-1-\lfloor v\log_2 3\rfloor}3^v
 =2^{k-1}+\sum_i2^{p_i}+e,\qquad 0<e<2^{p_1-g}.
$$
It is omitted from $F$. For uniform $x$ the probability of a carry from the lower digits into position $p_i$ when adding $h$ equals $(h\bmod 2^{p_i})/2^{p_i}$. This is at most $2^{-g}+2\cdot2^{-5g}$. Outside a fraction $O(n2^{-g})$ all selected bits therefore flip. Then $f(x+h)=n-f(x)$, so $(X+h)\setminus X$ has density at least $1/2-O(n2^{-g})$.

The example uses a set defined by a few leading digits. It gives no reason to expect one shift to flip an arbitrary candidate cut. In particular the choice of $v$ depends on the word length, and no bound adequate for words of length comparable to $k$ follows.
