# Two lifted paths and a count without collisions

Update. [Plünnecke routing](plunnecke-paths.md) obtains the stronger count $|E|\ge 2m|B|$ by allowing a different pairing. No estimate for a prescribed pairing is needed.

Working draft for Teran Upchurch with OpenAI Codex. Use $N=2D$, $S=S_N$, $R(x)=-1-x$, $m\ge1$. Suppose $A$ is independent for the depth-$m$ reflected graph. The holes are $E=G\setminus(A\cup R(A))$. Let $d_A(z)$ be the first $i$ with $z\in A-iS$.

Form the [deck conflict graph](deck-matching.md) with projected labels $mS\bmod D$. Write $B$ for the singleton lifts in $A$. For every conflict between $x,y\in B$ there is an expression
$$
 x+y+1=D+s_1+\cdots+s_m\bmod N,\qquad s_i\in S .
$$
Indeed the alternative lift is forbidden. The projected sum has minimum length exactly $m$ even using every projected label. Otherwise one can correct the lift with at most one extra step $D\in S$. In particular there is no zero or deck step in any such expression.

## Every ordering is forced at consecutive levels

For a subword of length $i$ let $p$ be its sum and let $q$ sum the remaining $m-i$ labels. Set $z=x-p$. Then
$$
 d_A(z)=i,\quad d_A(z+D)=i+1,\quad
 d_A(R(z))=m-i+1,\quad d_A(R(z+D))=m-i .
 \tag{1}
$$
In fact $z+D=R(y)+q$. Each displayed value has the stated upper bound by direct subtraction, using $D$ once when needed. The distance sum at any reflected pair is at least $m+1$ since otherwise $A+A+1$ meets $mS$. Thus the upper bounds are exact. In particular $z,z+D$ are both holes for $1\le i<m$. This applies to every expression, every order, and every choice of endpoints with the conflict. For fixed $i$ a common layer is forced even when two different paths meet.

## A disjoint count over offsets

For $b$ in $mS\bmod D$ let $B_b$ consist of the $x\in B$ having a neighbor via the projected sum $b$. When $B_b$ is nonempty all these edges must use the same lift $w_b\in mS$ of $b$ as a word sum, since both lifts in $mS$ would forbid the edge. Write
$$
 P_i(b)=\{p\in iS:w_b-p\in(m-i)S\},\qquad
 Z_i=\bigcup_{b:B_b\ne\varnothing}(B_b-P_i(b)).
$$
The sets $Z_i$ and $Z_i+D$ for $0\le i\le m$ are jointly disjoint. The pair of distances in (1) is $(i,i+1)$ or $(i+1,i)$ and uniquely identifies which set is involved. Also $R(Z_i+D)=Z_{m-i}$ by exchanging endpoints. For maximum $A$, Hall gives $Z_0=B$ (the matching proof uses only translation by $D$ preserving independence), hence $|Z_m|=|B|$. In the extreme layers only $Z_0+D$ and $Z_m$ count as holes. Thus
$$
 |E|\ge 2|B|+2\sum_{i=1}^{m-1}|Z_i|
 \ge 2|B|+2(m-1)\max_b|B_b| .
 \tag{2}
$$
Take the maximum as zero if the conflict graph is empty. To see the last bound fix a single $b$ and one prefix per depth. Translation of the whole set $B_b$ is injective. No assumption that distinct expressions or distinct sums give disjoint points at one depth is used.

## A stronger count from random partial sums

For each $b$ with edges choose one expression for $w_b$. Give each $x\in B$ a distribution $\pi_x$ on its incident labels $b$. At depth $i$ choose $x$ uniformly, sample $b$ by $\pi_x$, then sample a uniform $i$-element subset of positions in that expression. Let $p$ be the resulting sum. If the law of $x-p$ has collision probability $\kappa_i$, then $|Z_i|\ge1/\kappa_i$ by Cauchy–Schwarz. Consequently for nonempty $B$,
$$
 |E|\ge2|B|+2\sum_{i=1}^{m-1}\kappa_i^{-1}.
$$
The issue is controlling collisions across different labels at the same depth. Even a matching of endpoints does not guarantee disjoint paths. The estimates are necessary conditions and do not establish uniform expansion.
