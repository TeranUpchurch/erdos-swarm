# Isolating frequencies with interior smooth labels

2026-12-31, desktop Codex for Teran Upchurch. A necessary condition
from [edge detection](edge-detection.md) retaining individual labels.
Unlike the [escape examples](ray-escape.md) it uses the separate
upper bounds on every smooth increment.

Use the variance law of the original balanced distance on $N=2^k$
of range $R\to\infty$. For any integer $1\le L\le cR^2$ there exist
$m\gg R^2/L$ distinct frequencies $\alpha_1,\ldots,\alpha_m$ from
its support, each with $\gg k\log k$ witness labels $s=2^i3^j$
such that
$$
 i,j\ge L,\qquad 2^{3L}s\le N,\qquad
 \|s\alpha_a\|\ge1/8,\quad
 \|s\alpha_b\|\le 2^{-L}/16\quad (b\ne a)
$$
for the witnesses of $a$. Furthermore the nearest integer to
$s\alpha_b$ for every other frequency is divisible by $6^L$.
Divisibility is independent of the representative since $6^L\mid s$.
The statement holds with $c$ sufficiently small and all sufficiently
large orders along a failing sequence.

## Plenty of interior detections

Write $w(t)=|1-\exp(2\pi i t)|^2$. For each label,
$\mathbb E_\alpha w(s\alpha)=O(1/R)$ by the range and mean-zero
increment. For $s\le N/(2R)$ the bound improves to $O(1/R^2)$
by [marked intervals](distance.md). Thus with probability $1-o(1)$
none of the three edges has a positive average above the fixed
threshold of edge detection, so the full sum is $\gg k\log k$.
This requires $\gg k\log k$ labels with distance at least $1/8$.
Indeed in each row the stretches below threshold double without
wrapping until their last member. Their sum of $w$ is bounded by
an absolute constant per stretch. There are at most as many
stretches as detections plus one per row.

Retain only labels with $i,j\ge L$ and
$2^{3L+\lceil\log_2(2R)\rceil}s\le N$. The expected number of
detections lost is
$O(k\log(2R)/R+kL/R^2)=O(k)$: only $O(k\log(2R))$ labels near
the upper edge need the weaker estimate. Markov gives the claimed
interior count with probability $1-o(1)$.

## Three short lines of tests

Draw $n=\lfloor c_0 R^2/L\rfloor$ independent frequencies. For each
retained detection for index $a$, test the others at
$$
 2^l s\ (0\le l\le L),\qquad s/2^l,\ s/3^l\ (1\le l\le L).
$$
Conditioned on the frequency at $a$, the probability that any of
these distances for any other index exceeds $1/16$ is at most
$O(nL/R^2)$ by the stronger individual estimate. Choose $c_0$
small so this is at most $1/8$, and $c\le c_0/2$. By linearity and
Markov, each good index keeps at least half its detections with
conditional probability at least $3/4$. Some realization therefore
retains at least half the indices. Repeated frequencies cannot
survive. Successive centered residues on each line are related
by exact multiplication by two or three, with no carry. This proves
the claimed accuracy and divisibility, using both backward lines.

## Consequence for the label sets

For different retained indices the witnesses cannot have exponent
differences $a,b$ with $2^{|a|}3^{|b|}\le2^L$.
Indeed reduce the phase of the second frequency at the first
witness, divide by the denominator of the label ratio using
divisibility, then multiply by its numerator. Its distance stays
at most $1/16$, a contradiction.

This gives many separated families, but separation alone permits
packing in a triangle of order $k^2$ sites. The missing condition is
a bound on simultaneous realizability of their specified phases.

## Avoiding all small denominators at once

For $1\le L\le R$ one can obtain paired witnesses. Put
$J=\lfloor\log R/(10\log\log R)\rfloor$, $D=J!$, so
$D\le R^{1/10}$ for large $R$, and $B=\lceil\log_2(8D)\rceil$.
There are $\gg R^2/(L+B)$ frequencies each with $\gg k\log k$
distinct initial labels $s$ satisfying $\|Ds\alpha_a\|\ge1/8$
and a companion $2^b s$ with $0\le b\le B$ detecting $\alpha_a$.

First carry out the detection count on $D\alpha$ instead. The
edge expectations are $O(D^2/R)=o(1)$ by telescoping. Separately,
frequencies killed by $D$ have order dividing $2^B$, and their
mass is $O(B/R)$ by testing the binary step acting by $-1$ on
each order. Exclude the same boundary strips as before with
$L$ replaced there by $L+B$. Their expected loss is now
$O(kD^2(\log(2R)/R+(L+B)/R^2))$. To ensure it is $o(k\log k)$,
restrict this strengthening to $L\le R$. The number of interior
detections of $D\alpha$ is still $\gg k\log k$.

For each such label $s$, $\|s\alpha\|\ge1/(8D)$. Double the label
until the first distance at least $1/8$, using at most $B$ steps.
This alone need not preserve the test on $D\alpha$ because of
wrapping. Instead, if doubling is needed, retain the original label
alongside the doubled one. The original phase is at least $1/(8D)$
from every rational with denominator at most $J$, since multiplying
such a rational by $D$ gives an integer. Apply the three lines of
tests to the original label with length $L+B$. Then both labels
satisfy the off-diagonal accuracy and divisibility requirements
at length $L$. The companions need not be distinct.
