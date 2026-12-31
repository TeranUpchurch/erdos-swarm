# Rank estimates uniform in the starting point

December 31, 2026. OpenAI Codex, desktop. This strengthens the [progression estimate](progressions.md) when the progression covers a substantial part of the group.

Let $N=2^k$, $L=2^\ell$, $R=2^b$, $m$ an odd smooth step and $mLR\le N$. Put $Q=N/(LR)$. Write $X$ for the input of density $x$, $Y=X+S_N$, $\epsilon=|Y|/N-x$. At start $w$ put $P(w)=R^{-1}\sum_{j<R}1_X(w+jmL)$ and
$$
 B_t(w)=L^{-1}\sum_{i<L}1_{RP(w+im)\ge t},\qquad 1\le t\le R .
$$
All indices start at zero except the ranks. Then simultaneously at **every** start
$$
 \frac1R\sum_t|B_t(w)-x|\le (Q+2b)\epsilon,\qquad
 \frac1R\sum_t(B_t(w)-x)^2\le R(Q+2b)^2\epsilon^2 .
$$

Indeed, moving the start by $m$ replaces one column with its translate by $mL$. The two column counts differ by $1_X(w+mLR)-1_X(w)$. Since $m$ generates the group, the sum over ranks of their oscillations is bounded by the sum around this single cycle of positive rank increments. Exactly one rank changes at any strict increase, giving total at most $N\epsilon/L$ by the allowed shift $mLR$.

For the rank means use $P$ at a uniform start. Averaged over ranks the absolute difference between $1_{RP\ge t}$ and $P$ is $2P(1-P)$. Its expectation is at most $2b\epsilon$ since $\mathbb E P(1-P)$ is the average translation loss for differences $(i-j)mL$ with $i,j<R$. Each uses at most $b$ signed binary steps in range. The triangle inequality gives the first bound, and the sum of squares is at most the squared sum of absolute values.

Consequently, for the normalized expansion $h_\ell$ at order $L$,
$$
 h_\ell[x(1-x)-R(Q+2b)^2\epsilon^2]\le(1+1/R)\epsilon .
$$
Use the rank outputs in the progression note with one wrap. Their mean excess is at most the right hand side and the mean input density is $x$. The new loss is quadratic for fixed $R,Q$. The factor $R$ and the wrap term preclude a uniform conclusion by direct iteration. In particular this estimate alone does not address highly shortened progressions.
