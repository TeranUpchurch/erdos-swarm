# Long ranges of redundant prime-power shifts

Working draft on Erdős #1146 for Teran Upchurch with OpenAI Codex. This is a necessary condition for either prime case in [vertex-corners.md](vertex-corners.md). It deals with sets, including their repeated enlargements.

Let $p,q$ be 2 and 3 in either order. On $G=\mathbb Z/p^d$ write
$$
 S_l=\{0\}\cup\{p^i q^j:0\le i<d,\ 0\le j<l\}.
$$
Use densities $|U|_0$. Minimize $\mu_l=(1-x-z)/(xz)$ over nonempty pairs $X,Z$ satisfying $(X+S_l)\cap Z=\varnothing$, where $x,z$ are their densities. Set $\mu_l=\infty$ in the absence of such pairs.

If the prime case has small expansion along $d=o(n)$, then $\mu_n\to0$. Indeed $S_n$ is contained in the shifts through $p^d2^n$ for $q=2$. For $q=3$, replace the clock $n$ by $\lfloor n/2\rfloor$ so the same containment holds. The normalized expansion $h$ of a set gives a pair ratio $h/(1-hx)$ when $hx<1$. Conversely if $\mu_n\to0$ with $d=o(n)$, the shifts through $p^d 2^{\lfloor n/4\rfloor}$ reduce into $S_n$ for large $n$, giving the prime case of that note.

## A slowly changing range

Fix $0<\kappa<1$ and $t=\lfloor n^{1-\kappa}\rfloor$. For such a hypothetical sequence, there is an $l\in[n/2+2t,n]$ for which
$$
 \eta=1-\mu_{l-2t}/\mu_l\ll n^{-\kappa}\log n.
 \tag{1}
$$
Indeed $\mu_j$ is nondecreasing. It is at least $1/(2d)$ since every translation is a sum of at most $2d$ powers of $p$ and a uniform translation has mean loss $x(1-x)\ge xz$. Sum the log differences on the disjoint intervals of length $2t$ descending from $n$ and contained in $[\lceil n/2\rceil,n]$. Their total is at most $\log(2d)$ when $\mu_n\le1$.

Put $S=S_l$, $T=q^t S_{l-2t}$ and take a minimizing pair $X,Z$ for $S$. Write $\mu=\mu_l$, $\epsilon=\mu xz$, $Y=X+S=G\setminus Z$. The minimum for $T$ is $\mu'=(1-\eta)\mu$, since multiplication by $q$ is an automorphism. Then for every fixed $A>0$,
$$
 \sup_{1\le j\le A/\mu}|(X+jS)\setminus(X+jT)|_0
 \le (1+2\mu)e^{2A}\eta xz .
 \tag{2}
$$
The same holds for $Z$ with negative shifts. In particular, on **one common set of points** all the representations in the smaller family work for arbitrary choices of the ranges that contain $T$ and are contained in $S$, at fixed $j$. There is no union bound over choices or sequences. For instance the $j$ families can be $q^{a_i}S_{l-t}$ with arbitrary $0\le a_i\le t$. At depth one the sharper direct bound on the missed density is $\eta\epsilon$, by applying the $\mu'$ inequality to $X$ and the exterior of $X+T$.

To prove (2), for any $B\subseteq Y$ put $V=X\cap(B-T)$ and $\beta=|B|_0$, $v=|V|_0$. Since $(X\setminus V)+T\subseteq Y\setminus B$,
$$
 \epsilon-\beta+v\ge\mu'(x-v)(z+\beta).
$$
Thus $\beta\le(1+\mu)v+\eta\epsilon$. Use the minimum-cost transport from [full.md](full.md) with free edges in $T$, all other edges in $S$ of cost one, and receiving capacity $1+2\mu$. It is feasible by minimality, as the exterior of any $U+S$, $U\subseteq X$, contains $Z$. For its positive-price set $C\subseteq Y$, complementary slackness gives $|C|_0\ge(1+2\mu)|X\cap(C-T)|_0$. Substitution in the last bound gives $|C|_0\le(1+2\mu)\eta xz$. The lifting proof of that note uses only these edge costs, the capacity and commutativity. Thus the missed density at level $j$ is at most $(1+2\mu)^{j-1}|C|_0$. This proves (2).

## Moving a set and its entire neighborhood

Define operators on sets $D_j(U)=U+jS$ and $H_j(U)=U+jS_{l-t}$. Simultaneously for every $0\le a\le t$,
$$
 q^a H_j(q^{-a}X)\subseteq D_j(X),\qquad
 \left|D_j(X)\setminus\bigcap_{a=0}^t q^a H_j(q^{-a}X)\right|_0
 \le(1+2\mu)e^{2A}\eta xz.
$$
This follows since each such image contains $X+jT$. The statement compares neighborhoods after changing coordinates. It does **not** imply that $X$ and $qX$ agree.

An immediate arithmetic consequence concerns the labels on the actual boundary $E=Y\setminus X$. Except on at most $\eta\epsilon$ of the group, every $e\in E$ has some $s=p^i q^j$ with $t\le j<l-t$ and $e-s\in X$. For each such label and every integer $-t\le a\le t$,
$$
 e+(q^a-1)s\in Y .
$$
Here negative powers act by the unit inverse. The reflected condition holds simultaneously at cost at most $2\eta\epsilon$ overall, with possibly different labels and opposite signs. The labels may depend on $e$. A fixed label valid throughout would be a stronger conclusion.

## Limitation

The removed ends have length growing almost linearly in $n$ for small fixed $\kappa$, but they remain a vanishing fraction of the clock. No extension past the original ends, nor invariance of the set itself under the multiplier, follows from (2).
