# Controlling both ends of a restricted word window

Use [window words](window-words.md), including the assumption on the middle order, with $\mu\le1$. Let $h_A$ be ordinary normalized vertex expansion on residues modulo $2^a$ using **all projected labels**, and $h_B$ ordinary expansion at order $2^b$ using the smooth labels there. Put $H=\min(1,h_A/4,\log(1+h_B))$, omitting trivial factors. Then
$$
 (H-12\mu)W\le 3\epsilon\sqrt W+\epsilon^2/2 .
$$
Thus for $H\ge24\mu$ one has $W\le49\epsilon^2/H^2$. In the missing-mass estimate the two ends now cost $O(n\mu\epsilon^2/H^2)$ without a separate exponential factor in either width.

## One slack for both estimates

Use the profile $p$ for $X$, and $q$ for $Y$. Set $F(u)=(1+\mu)u/(1+\mu u)$, $d(u)=F(u)-u$ and $z=q-F(p)\ge0$. Since $\mathbb E q=F(x)$, Taylor's theorem yields $\mathbb E z\le\mu(1+\mu)W\le2\mu W$. Also $d(x)=\epsilon$ and $|d'|\le\mu$. In particular
$$
 \mathbb E(q-p)^2\le \epsilon^2+(\mu^2+2\mu(1+\mu))W,
$$
by $d(p)+z\le1$, $\mathbb E d(p)\le\epsilon$, and the Lipschitz variance bound for $d$.

## Residue means

Let $A,B$ be means of $p,q$ over the threshold index at fixed residue. For each projected shift, the shifted $B$ is at least the original $A$ by translation of entire residue classes. Consequently
$$
 h_A\operatorname{Var}(A)/4\le\mathbb E\int_A^B |t-x|\,dt .
$$
Indeed the upper sets of $A$ expand into those of $B$. The integral of the density times complementary density against the weight equals half the expected weighted integral between independent copies of $A$, and an interval of length $l$ costs at least $l^2/4$. The right side is bounded by $\mathbb E[(B-A)|A-x|+(B-A)^2/2]$. In the first term use $q-p\le\epsilon+\mu|p-x|+z$ and Cauchy–Schwarz. In the second use the preceding square bound. The result is at most $\epsilon\sqrt W+5.5\mu W+\epsilon^2/2$.

## Variation within each residue

At fixed residue use the weight $w$ of [projection](projection.md) for the occupancies of the size-$2^b$ fibers. If $V$ is the conditional variance of $p$, the deck shifts within each fiber give
$$
 \log(1+h_B)V\le\int_0^1(q-p)w,\qquad 0\le w\le1,\qquad\int_0^1 w\le2\sqrt V .
$$
Here profiles are step functions of the continuous threshold. Insert the same upper bound for $q-p$ and average over residues. Since $\mathbb E w^2\le2\sqrt W$, a direct Cauchy bound on the middle term would be too weak. Instead use $|p-x|\le|p-A|+|A-x|$. For the first part one only has $\int |p-A|w\le\sqrt V\,(\int w^2)^{1/2}$. To get a linear bound in $V$, use the following Hardy estimate.

Writing $u=p-A$, the weight is $w(t)=\int_0^t u(s)\,ds/[t(1-t)]$. It is the sum of the initial average of $u$ and the final average of $-u$. Each has $L^2$ norm at most $2\sqrt V$ by integration by parts of the squared primitive divided by $t$ and Cauchy–Schwarz, reflecting for the second. Thus $\mathbb E w^2\le16W$. Applied directly to $|p-x|w$, this gives a bound $4W$. Together the deck estimate costs at most $2\epsilon\sqrt W+6\mu W$.

Adding the estimates gives the stated result by total variance. [The checker](check_window_words.py) tests the profile slack and residue integrals exactly. The method does not control windows when both the global ratio and an outer expansion are comparably small.
