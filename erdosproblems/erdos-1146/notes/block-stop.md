# Stopping on the boundary across smooth digit blocks

2026-12-31, desktop Codex for Teran Upchurch. A direct finite bound
for #1146, not uniform in the exponent. Uses the lifts in
[saturation](saturation.md) and a stopped pair of conditional
densities. No assumption on minimizing sets.

On the group of order $2^k$ take $Y=X+S$ and $Z$ its complement,
and global densities $x,z,\epsilon$ of $X,Z,Y\setminus X$ respectively.
Partition the digits from low to high into $m$ consecutive blocks.
For a block of width $b$ after $i$ digits require that the projection
of the smooth steps divisible by $2^i$, divided by $2^i$, contains
at least one sign of every difference modulo $2^b$. Then
$$
 xz\le 4\sqrt m\,\epsilon.
$$

## One-sided control from actual powers

In a parent residue let $p,z_0,e$ denote the three conditional
densities and $p_j,z_j,e_j$ the refinements. Write $q_j=1-z_j$.
On a directed edge $j\to l$ given by a projected step, $p_j\le q_l$
by bijective translation. Also $p_j\le q_j$.
Give each distinct pair total weight one, directed along the
available sign, splitting ties equally. This gives equal incoming
and outgoing weights at every vertex by translation invariance.
For $n=2^b$ indices,
$$
 \tfrac12\sum_{j<l}|p_j-p_l|
 =\sum_{j\to l}w_{jl}(p_j-p_l)_+
 \le \tfrac{n-1}2\sum_l e_l.
$$
The identity uses cancellation of the signed differences.
Thus $\mathbb E|p_j-p|\le2e$, and $\mathbb E(p_j-p)_+\le e$.
For any fixed $j$, at least half the indices $l$ including $j$
satisfy $q_l\ge p_j$. Their excess above $p$ is bounded in mean
over all indices by $\mathbb E(q_l-p)_+\le2e$. Consequently
$p_j-p\le4e$. Reversing edges gives $z_j-z_0\le4e$.
Averaging the nonnegative product
$(4e-p_j+p)(4e-z_j+z_0)$ gives
$$
 pz_0-\mathbb E[p_jz_j]\le16e^2.
$$
No lower bound on either change is needed.

## Stopping

Along a uniform random residue path stop the first time the
conditional boundary density reaches $H>0$, or at the final digit.
The mean stopped boundary density is $\epsilon$ by conditioning,
so the expected final stopped product is at most $\epsilon/(4H)$:
on paths with no crossing it vanishes, and elsewhere it is at
most $1/4$. The cumulative expected product loss before stopping
is at most $16mH\epsilon$, since each active parent has $e^2\le He$
and all parents together have mean boundary $\epsilon$.
Taking $H=1/(8\sqrt m)$ proves $xz\le4\sqrt m\,\epsilon$.

## Block widths

For $r=k-i$ remaining digits it suffices to have
$2^{b-2}\log_2 3+b\le r$ for $b\ge3$. Indeed modulo $2^d$
for $3\le d\le b$, powers of three have order $2^{d-2}$ by
$v_2(3^{2^j}-1)=j+2$ for $j\ge1$, obtained by factoring successive
squares. Their negatives supply the other half of the odd residues
since $-1$ is absent modulo eight. Widths one and two need only
powers of two when both signs count. Multiply the odd representatives
by the required power of two to obtain all valuations. The displayed
condition ensures the cutoff. Taking width $\lfloor\log_2 r\rfloor$
for $r\ge8$ and finishing with widths at most two gives
$m=O(k/\log k)$ by splitting at $r=\sqrt k$. Thus the odds lower
bound is of order at least $\sqrt{\log k/k}$. This does not imply
a positive limiting constant. The unresolved issue is a comparison
on longer blocks without paying for all the short ones.
