# Resolving the collisions by Plünnecke's theorem

Working draft for Teran Upchurch with OpenAI Codex. This resolves the counting gap in [deck paths](deck-paths.md) and yields a projection loss that decreases with depth. The disjoint-path input is classical. See [Green's notes on Plünnecke graphs](https://people.maths.ox.ac.uk/greenbj/papers/icmsnotes.pdf#page=4). The [modern proof of the Lehman–Ron theorem](https://drops.dagstuhl.de/storage/00lipics/lipics-vol325-itcs2025/html/LIPIcs.ITCS.2025.34/LIPIcs.ITCS.2025.34.html) motivated looking for a routing result allowing reassignment of endpoints.

## Routing lemma

Let $S$ be any subset of a finite abelian group. Given a matching from $U$ onto $V$ with $u-v\in mS$ on every matched pair, there exist $|U|$ paths by successive subtractions of $S$ from $U$ to $V$ of length $m$, mutually disjoint within each layer. The pairing can change.

Indeed form the layered addition graph with increments $-S$ and retain just the paths from $U$ to $V$. This is a Plünnecke graph. For two successive subtractions exchange their order. The new intermediate point stays on a complete path, and with the first step fixed the distinct outgoing choices give distinct replacement points. The same argument backwards gives the other commutativity condition. Each subset of $U$ reaches at least as many points in $V$ by the matching. Hence the final magnification ratio is at least one. The disjoint-path theorem applies. In particular one must keep all the possible paths between the two sides, not just those of the given matching.

## The entire singleton set is paid for at every depth

Use the notation of the deck paths note, with $A$ maximum at depth $m$. The [matching](deck-matching.md) takes the singleton lifts $B$ to $R(B)+D$ after applying reflection and deck translation to its targets. All matched displacements belong to $mS$. Apply the routing lemma. Every new endpoint pairing still gives a conflict, so every path vertex in layer $i$ belongs to $Z_i$. Therefore $|Z_i|\ge|B|$ simultaneously for $0\le i\le m$. Counting the disjoint holes in (2) there proves
$$
 |E|\ge 2m|B|.
 \tag{1}
$$
In terms of $D_m(N)=1-2\alpha_m(N)$ from [profile folding](profile-fold.md),
$$
 D_m(D)\le D_m(N)+2|B|/N\le (1+1/m)D_m(N).
$$
Indeed keep only full classes. They are independent even for the projected family. This improves the factor from the one-step projection when $m$ is large. Iterating through $r$ binary digits costs at most $\exp(r/m)$, still too much for $r\gg m$.

## All nearby holes, without any deck hypothesis

The same idea bounds growth of a maximum independent set itself. Take any finite abelian group with reflection $R(x)=c-x$, assume $0\in S$, and require $A+A$ disjoint from $c+mS$. Let $A$ have maximum cardinality and put
$$
 H_t=(A-tS)\setminus A,\qquad E=G\setminus(A\cup R(A)).
$$
For $1\le t\le m$,
$$
 |H_t|\le \min\left(1,\frac{2t}{1+\max(0,m-2t+1)}\right)|E|.
 \tag{2}
$$
To see this, use the conflict relation $x+y\in c+mS$, allowing loops. Every $T\subseteq H_t$ has at least $|T|$ neighbors in $A\cup H_t$. Otherwise remove from $T$ all members with a neighbor in $T$. What remains is independent and has more points than the removed neighbors in $A$, so it can replace them to enlarge $A$. Hall gives a matching from $H_t$ into $A\cup H_t$. Reflect the chosen targets to apply the routing lemma.

Each routed vertex $z$ at layer $i$ has $d_A(z)\le t+i$ and $d_A(R(z))\le t+m-i$ by the prefix and suffix. Since the two distances sum to at least $m+1$, we have $i+1-t\le d_A(z)\le i+t$. Here distance is defined by subtraction from $A$ and may be infinite off its reachable set.

Throughout $t\le i\le m-t$, the two bounds force $z\in E$. Also the starting layer lies in $E$ since $H_t$ is disjoint from $R(A)$ for $t\le m$. A point can occur at most once in each layer and its fixed distance allows at most $2t$ indices $i$. Counting proves (2), including the trivial bound by $|E|$. In particular $|H_1|\le2|E|/m$ for all $m$. This gives slow growth directly for every maximum reflected set, without first passing to a subset minimizing an expansion ratio.
