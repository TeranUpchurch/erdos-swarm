# A cut inequality for the mixed pairs at a record

Research draft for Teran Upchurch with OpenAI Codex. This switches from word counts to the actual arithmetic of the two lifts of a residue. It refines the single projection bound of [projection.md](projection.md).

Write $M=2^k=2D$, $k\ge4$. Use $X,Y=X+S,Z,x,z,\epsilon,\mu,R,R'$ as in [transport.md](transport.md). Suppose the minimum $\mu$ is strictly smaller than the corresponding minimum $\nu$ modulo $D$ for the family $S(D)$ including zero. Set $\Delta=\nu-\mu$.

In the quotient identify $a$ with the pair $\{a,a+D\}$. Let $A$ be the pairs containing exactly one member of $X$ and $B$ the pairs containing exactly one member of $Y$. These are disjoint because $D$ is available. Form a bipartite graph from $A$ to $B$ using differences in $S(D)$ modulo $D$. One may also include any additional edges coming from $S(M)$.

## Arithmetic restriction

Lift $a\in A$ to the unique member $\tilde a$ of $X$ in its pair, and $b\in B$ to the unique member $\tilde b$ of $Y$. For every actual label $s$ on an edge $a\to b$ we have
$$
 \tilde b=\tilde a+s\bmod 2D.
$$
Hence along every closed alternating walk the signed sum of labels is divisible by $2D$, even though the quotient alone would guarantee only divisibility by $D$.

No edge can have two labels differing by $D$. In particular $B$ is disjoint from $A+\{0,D/2,D/8\}$ modulo $D$. This uses $0,D$, the pair $D/2,3D/2$, and $D/8,9D/8$. These are the only duplicate residues. Indeed two positive smooth labels differing by $D$ cannot both be divisible by three. If their binary valuations differ, the smaller valuation is $k-1$, forcing the pair $D,2D$. With equal valuation one obtains $3^b-1=2^h$. Odd $b$ gives valuation one, so $b=1$. Even $b$ gives two powers of two differing by two after factoring into $3^{b/2}\pm1$, so $b=2$.

## Every balanced cut must split target neighborhoods

Assign signs $\sigma_a\in\{-1,1\}$ arbitrarily on $A$. Write $a_*=\sum_{a\in A}\sigma_a/M$. Put a plus sign on a target if it has a positive neighbor, a minus sign if it has only negative neighbors, and choose freely at isolated targets. Use the target signs to define $b_*$ in the same units. Let $q$ be the number of targets with neighbors of both signs divided by $M$.

Form a quotient input by taking the full $X$ pairs and the positive members of $A$ (one quotient point per chosen pair). For the output use full $Y$ pairs and positive members of $B$. This is admissible since every lift translates a full pair to a full pair in the output and every selected mixed source forces its mixed targets positive. The two quotient densities are $x+a_*$ and $1-z+b_*$. The definition of $\nu$ yields
$$
 \Delta xz\le (1+\nu x)b_*-(1+\nu z)a_*+\nu a_*b_* .
$$
Negate the source signs. Negate all target signs except at the split targets, which must remain positive. The two deviations are now $-a_*$ and $-b_*+2q$. Average the two inequalities to obtain
$$
 \Delta xz\le (1+\nu x)q+\nu a_*(b_*-q).
 \tag{1}
$$
Since $|B|/M\le\epsilon$ (every mixed $Y$ pair has one point of the boundary), the last term is at most $\nu |a_*|\epsilon$. Thus any bisection of $A$ with imbalance at most one vertex must split at least
$$
 \frac{M\Delta xz-\nu\epsilon}{1+\nu x}
$$
target neighborhoods. In particular a cut with no split targets cannot balance the input exactly.

## A large connected component is necessary

Give every component a constant sign, so $q=0$. The previous two inequalities show
$$
 \nu a_* b_* \ge \Delta xz+
 |(1+\nu x)b_*-(1+\nu z)a_*|.
$$
Consequently the two imbalances have the same strict sign. By flipping all signs ensure both are positive. Then $b_*\le (1+\nu z)a_* /(1+\nu x-\nu a_*)\le (1+\nu z)a_*$ since $a_*\le x$. Choose component signs greedily to reduce the absolute source imbalance. Its final value is at most the largest source mass $P=\max_C |A\cap C|/M$. Therefore
$$
 P\ge\sqrt{\frac{\Delta xz}{\nu(1+\nu z)}} .
$$
This quantifies the conflict needed for a strict improvement in the expansion ratio. A large connected graph can still have all signed cycle sums divisible by $2D$. What remains is to force either a small balanced cut or a forbidden winding using the actual smooth labels. The lower bounds weaken if consecutive minima are extremely close.
