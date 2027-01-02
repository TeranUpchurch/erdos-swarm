# A ceiling improvement inversely proportional to the extremal variance

2027-01-02 UTC, desktop Codex for Teran Upchurch. AI-assisted
unreviewed. Uses the ten cases from [price equality](price-equality.md)
and the exact arithmetic of [direction prices](direction-prices.md)
and [order-32 prices](prices32.md). This replaces an inverse-square
order saving by one depending only on variance.

Write $V$ for the original integer variance maximum. At every
smooth order $N\ge32$ the floor $1/8$ can be kept while reducing
all three ceilings $55/288$ by
$$
 10^{-10}/(1+V).
$$
In particular the binary diameter alone gives a saving of order
at least $1/(1+k^2)$ for $N=2^k$. This does not bound $V$.

## Slack ledger

Use the notation of [fractional repair](clique-interval.md).
Let $A$ be closed under external tight edges, $H$ its normalized
centered demand, $C$ the entering edge count per block and
$\rho=\mathbb E_B rs/4$ the leaving count per site. Define
$$
 S=2H-\mathbb E_B[C-(55/36)rs]/16 .
$$
Thus $S$ is twice the normalized cut slack at the original
ceilings. Write $U$ for the random repaired set, $Z$ the change
in the block count, and $Z_*$ its average on a random slice of
order 32. With $h=f-\bar f$, put $G_U=V-\operatorname{Var}(f-1_U)$.
The following nonnegative terms are all included additively in
$16S$:

* $\operatorname{Var}_B P$,
* $\mathbb E_{\rm bits}\operatorname{Var}_{\rm slice}Z_*$,
* $16\mathbb E_{\rm bits}G_U$,
* the mean local price slack per block, the right side minus
  left side of the slice test divided by eight,
* the mean excess in the bound for $P(4-P)-C$, including
  minimization over $P$ on active blocks.

Indeed expand $G_U=2\mathbb E[h1_U]-p_U(1-p_U)$ at density
$p_U=|U|/N$, average, and use
$4p_U=\mathbb E_B P+\mathbb E_{\rm slice} Z_*$.
The expected demand increase is $\mathbb E_B[rs/(r+s)]/4$,
interpreted as zero off active blocks. Splitting the squared
mean of $Z_*$ into mean square minus variance yields the listed
terms.

## Locating uniform slices

If $\rho\le8192S$ the desired cut bound follows directly.
Otherwise, for an integer random variable the mass outside its
mode is at most twice its variance, by comparing independent
copies. For the low endpoint count $l$ per slice the all-zero
direction outcome gives $Z_*=-l/8$ and has probability $1/4$.
Hence $\operatorname{Var}l\le4096S$. Similarly for the high
count $u$. The modal low count must be positive since an active
slice has at most one leaving edge per site on average.
The mode of $P$ fails on a fraction at most $32S$ of blocks,
thus at most $256S$ of slices. A positive integer excess in
the last bullet affects at most $128S$ of slices.

Each strictly positive local price slack per block is at least
$1/4608$. Indeed before dividing by eight the extra price term
has denominator dividing 36, the repair cost denominator divides
three, and the variance term has denominator dividing $24\cdot8$.
Their least common multiple is 576. Thus at most $73728S$ of
slices fail local equality. Outside a fraction
$\epsilon\le (8192+8192+256+128+73728)S\le91000S$
all equalities and all three modal values hold locally.

## A compulsory variance drop

Suppose $S<10^{-9}/(1+V)$. On the good slices the classification
in price equality gives a single midpoint $a$ per slice. For
the all-zero direction outcome let $d=1_U$. Then $f$ and $f-d$
are binary about the same base $a$, with respectively
$8P+u-l$ and $u$ sites above it. Indeed on active blocks this
outcome excludes the lows and highs from $U$ and elsewhere
uses the original membership. The possibilities for these two
counts are $(22,4),(10,6),(8,6),(16,6),(24,6)$.
The conditional variance drop is at least $9/256$ in every
case. The conditional mean of $d$ is the same
$b=(8P-l)/32$ on every good slice, whether or not their
midpoints agree.

In
$$
 G_U=2\mathbb E[h(d-b)]-\mathbb E[(d-b)^2]+(\mathbb E d-b)^2
$$
the first two terms on good slices thus average the conditional
variance drops. On the other slices use Cauchy-Schwarz and
$|d-b|\le1$. Consequently
$$
 4S\ge G_U\ge(1-\epsilon)9/256-2\sqrt{\epsilon V}-\epsilon .
$$
But $\epsilon(1+V)<0.000091$, making the right side greater
than $0.015$. This contradiction gives the stated improvement
since $\rho\le1$ and reducing the ceiling by $\delta$ costs
$2\rho\delta$ in $S$.

The loss now comes from the possible covariance of large
centered heights with the exceptional slices. A direct bound on
that covariance independent of $V$ would improve the estimate.
