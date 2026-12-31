# Reducing the saturation loss from J to its square root

Research draft for Teran Upchurch with OpenAI Codex. This strengthens (3) in [saturation.md](saturation.md). It is a local result for the actual shifts. A constant loss under these hypotheses is excluded by [cross-classes.md](cross-classes.md).

Use the notation of the saturation note. For $J\ge1$ put $T=\{3^b(9^j-1)/8:0\le j\le J\}$ on $\mathbb Z/M$. For every set $A$ of density $u$,
$$
 |A+T|_0-u\gg u(1-u)/\sqrt J .
 \tag{1}
$$
In particular the set slack in that note is at least this large for the source density. For real $F,G$ with $G(z+t)\le1+F(z)$ for $t\in T$ and $\delta=1+\mathbb E F-\mathbb E G$, either $P=F$ or $P=G$ satisfies
$$
 \mathbb E|P-P'|\ll \sqrt J\,\delta,\qquad
 \operatorname{Var}P\ll R\sqrt J\,\delta ,
 \tag{2}
$$
where $P'$ is an independent copy and $R$ is the length of the range of $P$.

## Removing the offset by an eightfold lift

Scale by the inverse of $3^b$ modulo $M$, a power of two. Write $T_0=\{(9^j-1)/8:0\le j\le J\}$ and still use $A$ for the scaled input. Let $B=A+T_0$ and $\eta=|B|_0-u$. Both $0$ and $1$ belong to $T_0$.

In $\mathbb Z/(8M)$ take $U=\{8a+d:a\in A,\ 0\le d<8\}$. Adding $9^j$ adds $(9^j-1)/8$ in the upper coordinate and increments the lower digit, with one carry if $d=7$. Thus $U+\{0,1,9,\ldots,9^J\}$ is contained in the eight copies of $B$ together with a possible extra copy of $(B+1)\setminus B$ on digit zero. Since $A+1\subseteq B$, that extra set has density at most $\eta$ in the upper coordinate. The gain on the lift is at most $9\eta/8$.

## Pure powers of nine

Put $N=8M$, $S=\{0,9^0,\ldots,9^J\}$. Here $9^J>N/27$. Let $h$ minimize normalized vertex expansion for $S$, and take a minimizing set $X$ of density $x$ with $v=x(1-x)$. It suffices to consider $h$ small. With $r=\lfloor1/(8h)\rfloor$ take $f$ the directed distance from $X$ truncated at $r$. The truncation proof in [distance.md](distance.md) uses only minimality and zero membership, so
$$
 \operatorname{Var} f\ge 3vr^2/4,\quad D_s=f(\cdot+s)-f\le1,\quad
 \mathbb E(D_s)_-=\mathbb E(D_s)_+\le3v,\quad \mathbb E D_s^2\le6rv
$$
for every $s\in S$.

For $s=9^j$ and $1\le l\le J-j$, mark drops $g=(D_s)_->32l$ in an interval of $9^l$ increments along $s$. Each gap between marks, including the ends, has total increment at most $8l$ by base-nine expansion of its length (when there is a mark). With $a\ge1$ marks the total increment is at most $8l(a+1)-\sum_{\rm marks}g\le-\frac12\sum_{\rm marks}g$. Since $9^l s\in S$, averaging gives
$$
 \mathbb E[g\,1_{g>32l}]\le 6v\,9^{-l}.
$$
Count positions with multiplicity. Splitting at $32,64,\ldots,32(J-j)$ yields
$$
 \mathbb E D_s^2\ll v(1+r9^{-(J-j)}).
$$
Indeed the middle ranges cost at most $192v\sum_{l\ge1}(l+1)9^{-l}$, the first costs at most $96v$, and the last costs at most $6rv9^{-(J-j)}$. Use the crude bound directly for $j=J$.

Every nonzero frequency $\alpha$ modulo one on this group has $\|9^j\alpha\|\ge1/27$ for some $0\le j\le J$. Otherwise distances multiply by nine up to the end, contradicting $\|\alpha\|\ge1/N$ and $9^J>N/27$. Parseval and $|e^{2\pi i t}-1|\ge4\|t\|$ now give
$$
 vr^2\ll\operatorname{Var}f\ll\sum_{j=0}^J\mathbb E D_{9^j}^2\ll v(J+1+r).
$$
Thus $r\ll\sqrt J$ and $h\gg1/\sqrt J$. The lift proves (1).

## From sets to functions

For each real threshold $a$ the set $\{G>a\}-T$ lies in $\{1+F>a\}$. Reflection gives the same expansion estimate for $-T$. Also $\{1+F\le a\}+T\subseteq\{G\le a\}$. The difference of the output and input densities in both tests is $\Pr(1+F>a)-\Pr(G>a)$, whose integral over $a$ is $\delta$. For a variable $P$ the integral of $\Pr(P>a)\Pr(P\le a)$ equals $\mathbb E|P-P'|/2$. This proves (2) since $2\operatorname{Var}P=\mathbb E(P-P')^2\le R\mathbb E|P-P'|$.

The estimate still grows with the depth of the residual dyadic group. It does not give uniform global expansion.
