# A single cube with a separate smooth direction for each point

Research draft for Teran Upchurch with OpenAI Codex. In [separated drops](separated-drops.md) one shift realizes each pattern. Here we can prescribe how the witnesses are added, at the price of using sums of shifts. The margin and dimension are both linear in the distance range. The proof uses a lower envelope at each step instead of counting all its terms.

## Matching across a level gap

Use $G,L,R,f$ from [drop patterns](drop-patterns.md). Suppose the symmetric normalized expansion is at least $\delta>0$. There are constants $\alpha,\beta>0$ independent of $R$ and a matching of at least $\beta|G|$ pairs
$$
 (x,y),\qquad y=x+s,\quad s\in S(L),\qquad f(x)-f(y)\ge\alpha R.
$$
To see this, the variance and range give two levels separated by at least $cR$ with lower and upper sets both of density at least $c$ for some absolute $c>0$. Indeed two independent values differ by a fixed fraction of $R$ with probability bounded below, then subdivide the range into sufficiently short equal intervals and choose a pair by averaging. Partition the gap into $J$ equal strips with $J$ fixed sufficiently large compared with $1/(\delta c^2)$. One strip $(a,b]$ has density at most $1/J$. Write $U=\{f\le a\}$ and $V=\{f>b\}$. For a maximal matching across $U,V$ by symmetric edges, delete its endpoints in $U$ and expand the remaining subset. Outside that subset all destinations belong to the deleted points, the strip, or matched points of $V$ by maximality. Thus if the matching density is below $c/2$, twice that density plus $1/J$ is at least $\delta c^2/2$. This proves the required size. Since $b-a>1$ eventually, a positive smooth step cannot go from low to high. Orient every pair from high to low and put $\alpha=(b-a)/R$.

## The envelope estimate

For a list $a_1,\ldots,a_l$ of allowed shifts and an integer $B\ge1$, let
$$
 Q=\left\{\sum_i n_i a_i: |n_i|\le B,\ n_i\in\mathbb Z\right\}.
$$
For uniform $w$,
$$
 \mathbb E_w\max_{q\in Q}|f(w+q)-f(w)|\le 4Bl.
$$
Both a minimum and a maximum of any collection of translates preserve the upper bound of one on every allowed forward increment. For any function $g$ with this bound, either sign of an allowed step has mean positive and mean negative parts at most one by translation invariance. Adjoining the choice between zero and this signed step therefore decreases the mean of a lower envelope by at most one, or increases the mean of an upper envelope by at most one. Use $B$ copies of both signs per label, and add the two estimates. In particular the number of points in the box does not enter the bound. If $B=2^j-1$ and all the doubled shifts through $2^{j-1}a_i$ are available, binary expansion replaces $B$ on the right by $j$.

## Simultaneous witnesses

Take $1\le j=o(R)$, $B=2^j-1$ and $m=\lfloor c_0 R/j\rfloor$ for sufficiently small $c_0$ depending on $\alpha,\beta$. The required doubled shifts are available through the projection from order $2^k$ because $L=2^{k-R}$. Sample $m$ pairs independently and uniformly from the matching. For pair $i$, form $Q_i$ from the other labels with the above bound $B$. Conditional on those other pairs, each endpoint of pair $i$ has density at most $1/\beta$ relative to uniform. Hence the expected sum of the two maximum absolute deviations at its endpoints is at most $8jm/\beta$. With probability at least $3/4$ both are at most $\alpha R/4$, by Markov and the choice of $c_0$.

With probability at least half at least half the indices are good. Discard all bad indices, which can only shrink the boxes. Renumber the surviving $d\ge m/2$ pairs. For each of them
$$
 \min_{q\in Q_i} f(x_i+q) -
 \max_{q\in Q_i} f(x_i+s_i+q)\ge\alpha R/2.
$$
In particular, if $z=\sum n_i s_i$ with $|n_i|\le B$, then at $x_i$ the value $f(x_i+z)$ is high when $n_i\le0$ and low when $n_i\ge1$, with the displayed gap up to an additional loss of at most $2j$. Indeed negative multiples can lower the high bound by at most $j$ by going forward to coefficient zero. From coefficient one the remaining positive multiple can increase the low bound by at most $j$. All thresholds may be taken at the midpoints of the original pairs. For $j=1$ this realizes every subset by simply adding its own assigned labels.

All sums with coefficients in $[0,B]$ are distinct. Otherwise subtract two such expressions and change the overall sign so one coefficient is positive. At that index the zero sum would have to be low. In particular $dj\le\log_2 L$, which by itself is too weak. A contradiction would need to exploit that the scalar function is a common directed distance average on the full smooth graph. The mere existence of independent directions does not suffice.
