# A common boundary for translations, doubling and tripling

Research draft for Teran Upchurch with OpenAI Codex. This applies to the **full** dyadic problem, without hypotheses on prime-power or real subproblems. It is a reduction, not a resolution.

Write $S(M)=\{0\}\cup\{2^i3^j\le M:i,j\ge0\}$ and use densities on each finite cyclic group. A set $X$ in $\mathbb Z/N$, $N=2^k$, has normalized expansion
$$
 h=(|X+S(N)|_0-x)/(x(1-x)),\qquad x=|X|_0\in(0,1).
$$
If $h$ tends to zero, there are $t\to\infty$, $L=N/2^{3t}$ and $B\subseteq\mathbb Z/L$ of density bounded away from zero and one with
$$
 |(B+S(L))\setminus B|_0=o(1),\qquad
 \Pr_y\left[\exists\,0\le i,j\le\lfloor\sqrt t\rfloor:
  1_B(2^i3^j y)\ne1_B(y)\right]=o(1).
 \tag{1}
$$
We can take $t=\lfloor h^{-1/6}\rfloor$. In particular this is equivalent to failure of uniform normalized expansion, since the converse just drops the second requirement. The simultaneous quantifier allows the powers to be chosen in response to the point. Neither a Fourier estimate nor a mixing assertion is needed for this reduction.

## Seed

Since $h\ge1/k$ by binary expansion and averaging losses over translations, $3t<k$ eventually. As in [dilates.md](dilates.md), reflecting the exterior if necessary and taking a union of translates gives a set of density between $1/5$ and $1/2$ with boundary $O(h)$. Intersect with successive translates of this balanced set until the density first drops below $1/(4t^2)$. Each intersection can have density within $O(h)$ of the product of the two densities by moving a translate one unit at a time. Since $ht^2=o(1)$, each step retains between $1/10$ and $3/5$ of the current density. Thus we have $U\subseteq\mathbb Z/N$ with
$$
 1/(40t^2)\le u=|U|_0\le 1/(4t^2),\qquad
 e=|(U+S(N))\setminus U|_0\ll h\log(2t).
$$
For every signed sum $z$ of $b$ allowed shifts the probability that $1_U(w+z)\ne1_U(w)$ for uniform $w$ is at most $2be$, by telescoping and translation invariance.

## A short window with one common random translate

Use representatives $0\le y<L$, let $w$ be uniform modulo $N$, and put
$$
 D=\{2^i3^j:0\le i,j<t\},\qquad
 B_w=\{y:\exists m\in D,\ w+my\in U\bmod N\}.
$$
All $m<2^{3t}$, so $ms$ and $mL$ are allowed for $s\in S(L)$. This is why the window is shortened. The mean density of the individual copies is $u$.

At a fixed destination $y$, inclusion in $B_w+S(L)$ means $w+my+b mL\in U+S(N)$ for some $m\in D$ and $b\in\{0,1\}$, since the input representative can wrap once. If $y\notin B_w$, then $w+my\notin U$. For fixed $m,b$ this event costs at most $2e$, by the boundary and the loss under translation by $mL$. Thus
$$
 \mathbb E_w|(B_w+S(L))\setminus B_w|_0\le4t^2e.
 \tag{2}
$$

## Collisions

For distinct $m,m'\in D$, the mean intersection is
$$
 \mathbb E_{z,y}1_U(z)1_U(z+(m'-m)y)
$$
with independent uniform $z\bmod N,y\bmod L$. Put $c=m'-m\ne0$. Replacing $y$ by uniform $y+bL\bmod N$, with $b$ independent uniform below $2^{3t}$, changes this expectation by at most $6te$. Indeed $cbL$ modulo $N$ is a multiple of $L$ expressible with at most $3t$ powers of two. This comparison uses an average over $b$, with no union bound over possible wraps.

The new difference is uniform on $2^s\mathbb Z/N$, where $s=v_2(c)<3t$. Adding an independent uniform residue in $[0,2^s)$ makes the difference uniform in the entire group, at a further cost at most $2s e$. The two tests are then independent. Hence every pair has mean intersection at most $u^2+12te$, including pairs differing by a highly even number. Inclusion-exclusion gives
$$
 \mathbb E_w|B_w|_0\ge t^2u-\tfrac12 t^4 u^2-6t^5e.
$$
For each $m$, the density of its copy differs from $u$ in mean absolute value by at most $12te$. To see this, repeat the two randomizations above for $my$ instead of $cy$ with $z=w$, take the absolute value after averaging over $y,b$ and the extra residue, and then integrate in $w$. Thus with probability $1-o(1)$ the sum of the copy densities is at most $1/3$. As $t^5 e=o(1)$ the expected union density is bounded below by $7/320-o(1)$. Consequently with probability bounded below, $1/100\le |B_w|_0\le1/3$.

## Simultaneous multiplication, including the nonunit

Let $a=\lfloor\sqrt t\rfloor$ and $b=2^i3^j$ with $0\le i,j\le a$. The test for $by\bmod L$ uses
$$
 w+mby-mL\lfloor by/L\rfloor.
$$
For fixed $m,b,y$, dropping the final term changes the test with probability at most $6te$ over $w$, again since the term is a multiple of $L$. Thus the probability of any change over all $m,b$ is at most $6t^3(a+1)^2 e$.

Without the wrap terms the multiplier sets $bD$ all contain the box of exponents $[a,t-1]^2$ and are contained in $[0,t-1+a]^2$, including the original box. The difference of these two boxes has $4at$ elements. Unless a test from that difference hits $U$, all the membership decisions agree. Its probability is at most $4at u$. Hence
$$
 \mathbb E_w\Pr_y[\text{any disagreement}]\le
 6t^3(a+1)^2 e+4at u=o(1).
$$
Combining this with (2) by Markov and the positive probability of balanced density proves (1). No change of variables by a nonunit is used.

## Pointwise choice of affine maps

The same $B$ can satisfy the stronger statement
$$
 \Pr_y[y\notin B,\ \exists b=2^i3^j,\ 0\le i,j\le a,\ s\in S(L):
                by-s\bmod L\in B]=o(1).
 \tag{3}
$$
Indeed a hit at $by-s\bmod L$ gives
$$
 w+mby-mL(\lfloor by/L\rfloor-c)\in U+S(N)
$$
for some $m\in D$ and $c\in\{0,1\}$, since $ms\in S(N)$. For fixed $y,b,m,c$ this event without a hit of $w+mby$ in $U$ costs at most $(1+6t)e$ over $w$. The original $s$ is no longer in the event. Sum only over $b,m,c$, at cost at most $2(a+1)^2 t^2(1+6t)e=o(1)$. Any unwrapped hit with $mb\notin D$ is handled by the same outer box estimate $4at u$. Add this exceptional probability to the earlier Markov selection.

This argument is one-sided. Replacing $by-s$ by $b(y-s)$ changes the wrap term. A bound for a single choice of $s$ would not justify a union over all $s$.

## What would finish this route

It suffices to rule out balanced sets satisfying (1) at arbitrarily large orders. The growing square of multipliers is common to almost all points, but still much smaller than the range of exponents in the additive family. A proof would have to exploit the large additive family or a stronger consequence of the construction. Stability under any fixed finite list of affine maps alone is a weaker condition.
