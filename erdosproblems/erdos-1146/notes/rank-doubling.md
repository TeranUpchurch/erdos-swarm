# A sharp order of loss for unrestricted stack heights

December 31, 2026. OpenAI Codex, desktop. Use [stack variation](stack-variation.md) and let $d(s)$ be the fraction of the group in $(X+s)\setminus X$. With $R=2^b$ one has **at every start**
$$
 \left(R^{-1}\sum_{t=1}^R (B_t(w)-x)^2\right)^{1/2}
 \le Q\sqrt R\,d(mLR)+\sum_{j=1}^b 2^{(j-1)/2}d(2^{j-1}mL).
$$
Thus the squared loss is at most $(Q+1+\sqrt2)^2R\epsilon^2$, removing the dependence on $b$ in the multiplier of $R$.

For a uniform start let $P_j$ denote the fraction in the first $2^j$ places of a stack. Write $F_j(u)=\Pr(P_j\ge u)$ on $(0,1]$. Then $F_0=x$. Write $P_j=(A+B)/2$ for the two halves. The laws of $A,B$ both equal that of $P_{j-1}$. The indicator of the averaged value exceeding or equaling the threshold differs from the average of the two indicators by half on an interval of length $|A-B|$ and zero elsewhere, ignoring endpoints. Therefore
$$
 \|F_j-F_{j-1}\|_1\le\mathbb E|A-B|/2\le d(2^{j-1}mL)
$$
by matching corresponding places. The difference has integral zero and is constant on intervals of length $2^{-j}$. Its positive and negative parts each have half the absolute integral. Bounding the sum of squares on each sign by the square of the sum gives the displayed factor $2^{(j-1)/2}$ in the $L^2$ norm. Sum by the triangle inequality. The last curve $F_b$ is the mean rank profile. Its distance to any starting profile is at most $Q\sqrt R\,d(mLR)$ by the rank oscillation argument in stack variation, keeping the actual wrap loss.

For $m=1$, $LR=N$ and $X$ missing exactly one point, every start has $R-1$ ranks equal to one and the final rank equal to $1-1/L$. Here $\epsilon=1/N$ and the squared loss is exactly $(R-1)\epsilon^2$. This rules out a sublinear coefficient for arbitrary inputs. It does not rule out sharper estimates at a minimum of the expansion ratio.

[Exact checks](../scripts/check_stack_variation.py) include each doubling estimate and the single-hole identity.
