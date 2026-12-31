# Overlaps selected after observing the fibers

2026-12-31, desktop Codex for Teran Upchurch. Necessary conditions only.
Use [power unions](power-unions.md) with subgroup odds lower bound $a>0$.
Write $g_b(t)=(1+b)t/(1+bt)$ and $\sigma=y-\mathbb E g_a(p)$.
Here $y=g_\mu(x)$ by minimality. Choose any shift $h$ in the entire
group. On each coset write $r$ for the fraction in $X\cap(X+h)$ and
$d=p-r$, and put $D_h=\mathbb E d$. Then
$$
 \mathbb E g_a(r)\le 2y-g_\mu(x+D_h).
$$
Indeed the two output translates have intersection containing the
subgroup expansion of the input intersection on each coset. Their
union contains the full expansion of the input union, of input
density $x+D_h$. Add and use inclusion-exclusion. Neither averaging
over shifts nor random selection of $h$ was used.

For $D_h>0$ this gives
$$
 \frac{1}{D_h}\mathbb E\left[d\left(1-
 \frac{1}{(1+ap)(1+ar)}\right)\right]
 \le 1-\frac{1+\mu}{(1+a)(1+\mu x)(1+\mu(x+D_h))}
 +\frac{\sigma}{(1+a)D_h}.
$$
Subtract the first bound from $\mathbb E g_a(p)$ and use the exact
secant slopes. For a threshold $t>0$, the share of the loss $d$ on
$p\ge t$ is at most the right side times $(1+at)/(at)$.

In particular if $0<\mu\le a\le1$ and $\delta=1-\mu/a$, then
$$
 \mathbb E[d\,1_{p\ge t}]\le
 \frac{1+at}{t}\left((\delta+3x)D_h+\sigma/a\right).
$$
This uses $D_h\le x$ and $1-1/(1+w)\le w$ on both denominators.
For the [clipped profile](power-unions.md#sharpness-for-the-averaged-two-translate-test)
with zero slack and fixed $a=m$, each shift thus has to lose only
$O_t(\sqrt c)$ of its moved mass on any fixed dense range. This
also bounds changes of the profile under quotient shifts: if $p_-$
is the occupancy of the source coset for the shift, then
$d\ge(p-p_-)_+$. For shifts in $S$ we have $D_h\le\epsilon$.
Averaging alone need not violate the constraint since the mass in
the dense range is already of order $c^{3/2}$.

The same estimates hold for any nonnegative weighting of the
**unnormalized** inequalities. For example take the weight of $h$
to be the number of pairs in a chosen dense fiber with difference
$h$. The slack cost is proportional to total weight. What is missing
is a way to select shifts with excess movement in dense fibers or
control the slack at the scale of that movement.

## An ordered family in the subgroup

Let $H\subseteq D$ contain zero, here writing $D$ for the subgroup.
Start with zero and insert the other shifts in any order. In each
coset let $d_i$ be the increase in occupancy of the input union at
insertion $i$, and $d=\sum_i d_i$, $A=\mathbb E d$. Then
$$
 \mathbb E\sum_i\frac{(1+a)d_i}{(1+ap)(1+a(p-d_i))}
 +(|H|-1)\sigma \ \ge\ g_\mu(x+A)-y.
$$
The intersection of the new input translate with the preceding
union has occupancy $p-d_i$. Its subgroup expansion is in the
corresponding output intersection. Thus each output increment is
at most $q-g_a(p-d_i)$, proving the estimate by summing and
applying global minimality to the final union.

For $H=S\cap D$, $g_a(p)-p\le d\le q-p$. When $\sigma=0$ these
are equal. In that case any order gives the necessary test
$$
 \mathbb E\frac{(1+a)(g_a(p)-p)}
 {(1+ap)(1+a(2p-g_a(p)))}\ge g_\mu(y)-y
$$
for $a\le1$, by replacing every $d_i$ in a denominator by $d$.
This relaxation forgets whether multiple insertions actually split
the gains. The unsimplified inequality charges slack for every step.

## Combining the charges by multiplicity

In a single coset translate every newly gained piece back by the
shift that inserted it, on both sides. These pieces now lie in the
original input and output respectively. Let $f$ and $w$ count the
numbers of returned pieces containing each point on the two sides.
Write $A_j,B_j$ for the fractions of the whole coset with $f\ge j$
and $w\ge j$ respectively, for $1\le j<|H|$.

For $u$ in the original input and $v=u+s$, $s\in S\cap D$, we
have $w(v)\le f(u)$. Indeed if $u+h_i$ was covered earlier,
$v+h_i$ was covered earlier as well. Thus every layer satisfies
$$
 B_j\le q-g_a(p-A_j).
$$
Writing $\eta=q-g_a(p)$ and $K=(1+a)/((1+ap)(1+a(p-d)))$
when $d\le p$, we obtain
$$
 \sum_j B_j\le Kd+\sum_j\min(\eta,B_j).
$$
Here $A_j\le\sum_j A_j=d$ and one may use $K=(1+a)/(1+ap)$
if $d>p$. The left side is the total gain on the output.
For a finite coset the extra cost is exactly the integral of $w$
on its largest $\eta$ fraction, interpolating the last atom:
sum the tail indicators over that same top fraction. Thus disjoint
returned output pieces pay once. More generally Cauchy-Schwarz
bounds the charge by $\sqrt{\eta\,\mathbb E_{\rm coset} w^2}$.
The second moment is the output gain plus twice the sum of pairwise
returned overlaps. Controlling concentration in these overlaps
would avoid the length factor. No uniform control is assumed.
