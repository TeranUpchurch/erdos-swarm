# Tail control for exceptional slices

2027-01-02 UTC, desktop Codex for Teran Upchurch. AI-assisted
unreviewed. This strengthens [price stability](price-stability.md)
without using an external expansion estimate. Write $W=1+\sqrt V$.
The ceiling saving can be taken as
$$
 \frac{10^{-13}}{W(1+\log W)}
$$
with natural logarithms. Take the better of this and the earlier
saving. The new one is of larger order as $V$ tends to infinity.

## Uniform tail bound for any admissible height

On a finite group with translation-invariant directed constraints,
let $V$ be the maximal variance. For every admissible integer
height $f$ and $p=\Pr(f\ge a)\le1/2$ we have
$$
 \Pr(f\ge a+8W)\le p/4 .
$$
Indeed assume $p>0$, set $j=\lfloor1/(2p)\rfloor$, and let $g$
be the maximum of $j$ independent uniform translates of $f$.
Every realization is admissible with at least half its mass
strictly below $a$ by the union bound. The independent-pair
formula for variance yields
$\Pr(g\ge a+8W)\le2V/(8W)^2\le1/32$ for each realization.
Averaging over translates gives $1-(1-p')^j$ on the left for
$p'=\Pr(f\ge a+8W)$. This is at least $jp'/2$ by the first two
inclusion-exclusion terms since $jp'\le1/2$. Now $j\ge1/(4p)$
gives the claim. Minima give the same assertion for lower tails.

Start at distance $2W$ from the mean on each side, using
Chebyshev. For $h=f-\bar f$ and any set of density $\epsilon>0$,
$$
 \mathbb E |h|1_E\le16W\epsilon(1+\log(1/\epsilon)).
$$
Indeed integrate the tail up to $2W+8Wj$ using the trivial
bound $\epsilon$, where $j=\lceil\log_4(1/\epsilon)\rceil$.
Beyond this point the contribution is at most
$8W\cdot4^{-j}/(2(1-1/4))$. These constants give the stated
inequality. No independence of $E$ and $h$ is assumed.

## Applying the estimate

In the notation of price stability take the same case split at
$\rho\le8192S$. In the other case suppose
$S<10^{-12}/(W(1+\log W))$. The classification yields bad
density $\epsilon\le91000S$. Bound the first term on bad slices
by the preceding tail estimate in the all-zero outcome:
$$
 4S\ge(1-\epsilon)9/256-32W\epsilon(1+\log(1/\epsilon))-\epsilon .
$$
Here the entropy factor is interpreted as zero at zero.
Since $x(1+\log(1/x))$ increases on $[0,1]$, substitute
$10^{-7}/(W(1+\log W))$ in the error term. Using
$\log(1+\log W)\le\log W$ bounds that term by
$32\cdot10^{-7}(1+7\log 10)<0.00006$, impossible.
This proves the saving by the capacitated cut criterion.
Removing the dependence on $W$ requires more than this tail
argument.
