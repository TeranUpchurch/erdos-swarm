# An exact one-level criterion using an optimized transport block

Use the expansion constant $c(G,S)$ given by the minimum gain divided by the smaller of input and complementary densities. Uniform positivity is equivalent to the target normalized expansion. Let the child have order $2n$, with steps $S$ including zero and $n$. The parent has order $n$ and all projected steps. Fix $0<c\le1$ already valid on the parent.

Draw parent edges from row $x$ to column $y=(x+s)\bmod n$ and mark each by the carry $\lfloor(x+s)/n\rfloor\bmod2$, using canonical representatives. Keep parallel edges. Call a pair of row and column sets $A,B$ coherent if bits can be assigned to their vertices with xor equal to the mark on **every** edge between them. In particular $A,B$ are disjoint as sets of indices because of the two marks on each diagonal.

**Criterion.** The child constant is at least $c$ if and only if the following holds. For each coherent pair and every zero-sum $u\in\{-1,0,1\}^n$ vanishing on $A$, take the minimum $M$ of mass sent from $A$ to $B$ in any nonnegative parent transport with row sums $1+cu(x)$ and column sums 1. Then
$$
 |A|+|B|-2M\ge c|A|.
$$
Only $||A|-|B||<c|A|$ needs testing, by the two capacities. The parent transport may be optimized anew for each pair.

## Proof

Expansion with constant $c$ is equivalent to being able to transport every supply $1+cf(x)$ with $|f|\le1$ and zero sum to unit demands on allowed edges. Indeed the largest sum of $f$ on a subset is its smaller side size. Apply the capacitated Hall criterion. In particular the parent minimum is always defined.

Suppose first that the child expands. On each row in $A$ put $+1$ on the lift selected by its bit and $-1$ on the other. Off $A$ put $u$ on both lifts. Use the resulting function as $f$. Project a child transport by adding the two lifts and dividing by two. The excess of supply on the selected lifts over the other lifts of $A$, after division by two, is $c|A|$. The same signed difference on the columns of $B$ is zero. Contributions across $A,B$ cancel in the subtraction by coherence. The two remaining crossing masses sum to $|A|+|B|-2q(A,B)$ for the projected transport $q$. Minimization gives the assertion.

Conversely let a child input $X$ violate expansion and let $Y=X+S$. Let $A,B$ be the indices with one occupied lift for $X,Y$ respectively. Mark those occupied lifts. The resulting pair is coherent. Choose a balanced sign function maximizing its sum on $X$ with opposite signs at each mixed row and the positive sign on its occupied lift. This is possible: if $|X|\le n$ assign positive signs throughout $X$ and fill the remaining $n-|X|$ positive signs among the completely empty rows. There are enough such sites since $|A|\le n$. If $|X|\ge n$ do the analogous construction with negative signs on the complement. Average the signs over each row to give $u$.

Let $p_x,t_y$ be counts of occupied lifts in the two sets. On every parent edge $t_y-p_x$ is nonnegative and is at least one if exactly one endpoint is mixed. For **any** parent transport $q$ with the required marginals,
$$
 |A|+|B|-2q(A,B)\le\sum_{xy}q_{xy}(t_y-p_x)
 = |Y|-|X|-c\sum_x p_xu(x)<c|A|.
$$
The strict inequality uses the maximizing sign sum $\sum_x p_xu(x)+|A|$. This disproves the criterion.

## Remaining problem

A failure forces every eligible parent flow to carry nearly all of a specified block to a disjoint block of comparable size with consistent carries. It suffices to bound the minimum by constructing one flow that breaks this concentration. The vertical labels force disjointness, but do not by themselves suffice, as seen for binary powers. [Exact checker](check_lift_blocks.py) uses integer-scaled successive shortest augmentations, tests consistency by propagating bits, and compares with direct expansion. Row zero may be placed in nonempty $A$ by translation, since translating both lifts only relabels the bits.
