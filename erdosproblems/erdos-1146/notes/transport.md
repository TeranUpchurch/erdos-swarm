# Transport at a minimum for Erdős #1146

Research note for Teran Upchurch with OpenAI Codex. This establishes necessary conditions only. We use the minimizing pair of [projection.md](projection.md). Densities and transported masses use normalized counting measure on $G=\mathbb Z/2^k$, $M=2^k$. Let $Y=X\cup E=G\setminus Z$, $S=\{0\}\cup\{2^i3^j\le M\}$ reduced modulo $M$. We have $X+S=Y$ and $Z-S=Z\cup E$. Write $x,z,\epsilon$ for the densities of $X,Z,E$, and put
$$
 \mu=\epsilon/(xz),\quad R=1+\mu z,\quad R'=1+\mu x .
$$
Assume $\mu\le1/32$. Define $m_H(h)=|(H+h)\setminus H|/M$.

## Exact flow

There is a transport from $Y$ with one unit at each vertex to $X$ with $R$ units at each vertex, using only pairs $(y,u)$ with $y-u\in S$. Indeed for $U\subseteq X$ the minimality of the pair applied with the exterior of $U+S$ gives $|U+S|\ge R|U|$, since the exterior contains $Z$. These inequalities suffice by bipartite max-flow/min-cut, and the total masses agree. Denote the resulting measure on pairs, divided by $M$, by $\pi$.

For every translation $h$ the following identity holds:
$$
 \pi\{y+h\in Y,\ u+h\notin X\}
 =R m_X(h)-m_Z(h).
 \tag{1}
$$
Indeed $u+h\in X$ implies $y+h\in Y$, so the event is the difference of nested events. Subtract the corresponding masses and use $m_Y=m_Z$. Reversing the pair and negating the shifts gives $m_X(h)\le R'm_Z(h)$. Consequently (1) is at most
$$
 (R-1/R')m_X(h)\le\mu m_X(h)
$$
because $R-1/R'=\mu(z+x/R')\le\mu$.

For a shift $s$ with $2s\in S$, transporting any $y\in E$ to $u=y-s$ pays for the event in (1) at $h=s$. In fact $u+s=y\notin X$ while $y+s=u+2s\in Y$. Thus **every** such flow serves at most $\mu m_X(s)$ boundary mass via $s$. This works simultaneously for all such $s$. The main issue is that $2s$ might exceed the cutoff.

## Restricting the steps that serve the boundary

Assume now the minimum is a record. Set $D=M/2$, $T=S\cap[0,D]$ using representatives from zero to $M-1$. We retain all edges ending in $X$ on the $Y$ side but allow only steps in $T$ for vertices of $E$. There exists a transport respecting these constraints, bounded above by the same marginals, with total shortage on each side at most
$$
 \eta= 6\mu\epsilon^2 .
 \tag{2}
$$

For the proof take any $U\subseteq X$, of density $u$, with new neighborhood $W=((U+S)\cap X)\cup(U+T)$ of density $w$. It suffices to prove $Ru-w\le\eta$, by the same flow theorem. Suppose $w<Ru$, so $0\le w-u\le\epsilon$. For a set $H$ let $d_H=m_H(D)$, half the fraction of deck pairs $\{a,a+D\}$ mixed for $H$. The sets of nonempty and full pairs have densities $|H|/M+d_H$ and $|H|/M-d_H$ on the quotient.

Every point of $(U+D)\setminus U$ either lies in $W\setminus U$ or belongs to $(X+D)\setminus X$, because the deck shift is allowed into $X$. Therefore $d_U\le2\epsilon$. Since $U\subseteq W$, $d_W\le d_U+w-u\le3\epsilon$ by the triangle inequality for symmetric differences.

On the quotient modulo $D$, adding the complete smaller shift family to the nonempty pairs of $U$ gives a subset of the nonempty pairs of $W$. The same holds for full pairs, since each shift has a lift in $T$. Apply the record bound to each of these two pairs of sets and average, obtaining
$$
 w-u\ge \mu\big(u(1-w)-d_Ud_W\big)\ge \mu uz-6\mu\epsilon^2,
$$
since $W\subseteq Y$. This proves (2).

Let $p_s$ be the fraction of the entire boundary mass served via $s$ by the resulting partial flow. The sum is at least $1-\eta/\epsilon$. Missing marginal masses are nonnegative and each totals at most $\eta$, so the event on the left of (1) increases by at most $\eta$ when using the partial flow. Therefore
$$
 p_s\le \mu m_X(s)/\epsilon+6\mu\epsilon\le \mu(1+6\epsilon)
 \qquad(s\in T).
 \tag{3}
$$
Here $m_X(s)\le\epsilon$ for every original shift. For example, any list of $\lfloor1/(4\mu)\rfloor$ shifts accounts for less than a third of the boundary under this transport.

The same construction serves the boundary from $Z$ with steps $-s$ by reflecting the group. For any fixed list of $l$ shifts, the proportion of boundary points that have no incoming shift outside the list in $T$ is at most $6\mu\epsilon+l\mu(1+6\epsilon)$. An identical estimate holds for outgoing shifts. These are bounds for a **fixed** list shared by the points. Allowing the list to depend on the point would require an additional argument.

## A common pair of steps for many boundary points

Let $F$ be any fixed finite list of offsets. Except for a fraction at most
$$
 12\mu\epsilon(1+|F|)
 +\frac{\mu}{\epsilon}\sum_{h\in F}(m_X(h)+m_Z(h))
 \tag{4}
$$
of $e\in E$, there are $s,t\in T$ with $e-s\in X$, $e+t\in Z$, such that simultaneously
$$
 1_X(e+h-s)=1_Y(e+h),\qquad
 1_Z(e+h+t)=1_{G\setminus X}(e+h)\qquad(h\in F).
$$
Indeed take the union of the error events of (1) under the partial flow and add the missing boundary mass. If no allowable $s$ has the property at $e$, every unit of mass at that point is missing or exceptional. Use the reflected flow for $t$ and add the two bounds.

In particular a single $s,t$ serves every point in $E\cap(e+F)$ as well as $e$. All those points move back into $E$ on translation by $t-s$, by exchanging the order of the two steps. The steps are distinct since $2s\in S$. If each $h$ is a sum of at most $l$ signed smooth shifts, $m_X(h),m_Z(h)\le l\epsilon$, so the exception in (4) tends to zero whenever $\mu l|F|\to0$ and $l\ge1$. For instance one may take all integer offsets of absolute value at most $\lfloor\mu^{-1/2}\rfloor$, using their binary expansions.

## A uniform estimate for arbitrary unions

Write $|U|_0=|U|/M$. If $U+S\subseteq W$, let $a=|U|_0-x$, $b=|W|_0-|Y|_0$. Minimality gives
$$
 R'b-Ra\ge -\mu ab,
 \tag{5}
$$
by expanding $|W|_0-|U|_0\ge\mu |U|_0(1-|W|_0)$. This includes empty sets and full neighborhoods by direct inspection.

Take **any** nonempty collection $H$ of translates and put $U=X+H$, $W=Y+H$. Then
$$
 |R'b-Ra|\le\mu ab .
 \tag{6}
$$
For the upper bound, form the two unions in the same order, beginning with a single translate. When adding $h$, let $a_h,b_h$ be the two nonnegative increments in density. The intersection of the previous first union with $X+h$ has deviation $-a_h$, and the corresponding intersection with $Y+h$ has deviation $-b_h$. These intersections satisfy the inclusion required in (5), which gives $R'b_h-Ra_h\le\mu a_hb_h$. Sum over the additions and use $\sum a_h b_h\le ab$. There is no factor depending on the number of translates. In particular $|R'm_Z(h)-Rm_X(h)|\le\mu m_X(h)m_Z(h)$.

## Transport between the first two layers

Let $L=(Y+S)\setminus Y$, $\rho=R/R'$. Formula (6) at $H=S$ gives
$$
 |\,|L|_0-\rho\epsilon\,|\le 2\mu\epsilon^2,
 \qquad |L|_0\le 2\epsilon.
$$
For any $U\subseteq E$ define $N(U)=(U+S)\cap L$. Apply (5) with the pair $X\cup U,Y\cup N(U)$. It gives $|N(U)|_0\ge\rho|U|_0-2\mu\epsilon^2$.

One can restrict **every** step between these layers to $T=[0,M/2]\cap S$ at a bounded additional cost. Put $N_T(U)=(U+T)\cap L$, $P=X\cup U$, $Q=Y\cup N_T(U)$. Then $P+T\subseteq Q$. The deck shift belongs to $T$, so $d_P\le|Q|_0-|P|_0\le3\epsilon$ and $d_Q\le6\epsilon$. The two deck thresholds used above give
$$
 |Q|_0-|P|_0\ge\mu |P|_0(1-|Q|_0)-18\mu\epsilon^2.
$$
Expanding as in (5) yields $|N_T(U)|_0\ge \rho|U|_0-20\mu\epsilon^2$. Thus there is a flow from $E$ to $L$ with only $T$ steps, starting capacity $\rho$ per point, ending capacity one per point, and unused starting mass at most $20\mu\epsilon^2$.

For $H\subseteq S$ put $A_H=(X+H)\cap E$, $B_H=(Y+H)\cap L$. Using (6) for $H\cup\{0\}$ gives
$$
 |B_H|_0\le \rho |A_H|_0+2\mu\epsilon^2.
$$
Any edge from $A_H$ into $L$ ends in $B_H$, by commutativity. Hence the flow from $E\setminus A_H$ into $B_H$ is at most $22\mu\epsilon^2$, uniformly in $H$.

In particular every used step $s$ carries at most $22\mu\epsilon^2$ mass. Indeed an edge $e\mapsto e+s\in L$ forces $e\notin A_{\{s\}}$ because otherwise $e+s\in X+2s\subseteq Y$, using $s\le M/2$. Its destination belongs to $B_{\{s\}}$. The flow has mass at least $\epsilon/2$, so at least $1/(44\mu\epsilon)$ distinct shifts are used.

### Typical points have many incoming steps

For each $e\in E$ let $J(e)=\{h\in S:e-h\in X\}$. Select $H$ by including each shift independently with probability $p=1/(D+1)$ for an integer $D\ge1$. For a used edge with $|J(e)|\le D$, the probability of avoiding $J(e)$ and selecting its step $s$ is at least $p(1-p)^D\ge1/(3(D+1))$, since $s\notin J(e)$. On this event the edge runs from $E\setminus A_H$ into $B_H$. Averaging the previous uniform estimate and adding the unused capacity proves
$$
 \frac{|\{e\in E:|J(e)|\le D\}|}{|E|}
 \le \rho^{-1}\big(66(D+1)+20\big)\mu\epsilon .
 \tag{7}
$$
The same estimate holds for the number of outgoing steps to $Z$, with the reciprocal of $\rho$ interchanged with $\rho$. For example, if records tend to zero, almost all boundary points must have more than $\lfloor\mu^{-3/2}\rfloor$ steps in each direction. This condition still allows these choices to be scattered through the exponent triangle.
