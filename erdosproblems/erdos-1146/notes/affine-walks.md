# One set for all depths and repeated affine operations

2027-01-02 UTC. Desktop Codex for Teran Upchurch. Unreviewed extension of [projected affine relations](projected-affine.md).

## Restoring any larger density at every depth

Given any nonempty finite seed A in a finite abelian group, let X minimize the one-step growth ratio among its nonempty subsets. Write the minimum as K. For any finite nonempty T,
$$
 |X+T+S|\le K |X+T|.
$$
Indeed when adding another translate of X, the overlap with the earlier union corresponds to a subset U of X. Its enlargement is already covered, so the new enlarged contribution is at most $K|X|-|U+S|\le K(|X|-|U|)$. This is the same Petridis argument used in [distance transfer](distance.md).

Consequently for **every** requested size between the size of A and the group size one may take a union V of translates of X attaining it with overshoot less than or equal to the size of A. Use the first crossing in any enumeration of all translates. Simultaneously for all integers r from zero,
$$
 |V+(r+1)S|\le K|V+rS|.
$$
In particular [Gaussian thinning](gaussian-thinning.md) gives this stronger all-depth conclusion after changing the witness. The upper density bound can be kept by requesting the original size and using X itself if already that large, or allowing a factor two in the upper bound.

## Affine walks

Use $h_j$ and the setup of projected affine relations. Let $h=h_k\to0$, $t\to\infty$, $12t\le k$, $b=6t$, $d=3t$, $L=2^{k-b}$ and
$$
 \delta=h\log(2t)=o(\min(h_b,h_d)).
$$
There exists a single B modulo L of density between 1/40 and 1/3 with the following property. Take any finite walk from B by relations
$$
 q_i x_{i+1}=p_i x_i+s_i\bmod L,
$$
with p and q products of powers of two and three, both exponents in $[0,t/4]$, and $s_i\in S(L)$ including zero. All inverse branches are allowed. Require each running sum of the exponent vectors of q minus p to have both coordinates of absolute value at most $t/4$. Only the **terminal** vector must have coordinates of absolute value at most a, where $0\le a\le t/4$. Allow up to r nonzero translations. The union of destinations outside B has density
$$
 O\left(a/t+\min\{r\delta\log(2+1/h_d),\ (r+1/h_d)\delta\}\right).
$$
This holds for every a and r at once. In particular unlimited zero-translation walks returning to exponent zero never escape.

## Proof

Use the seed construction and quotient threshold in projected affine relations with depth one, retaining the full projected shifts $S'=S(2^k)\bmod L$. Start with a seed small enough to have projected density below $1/(32t^2)$ by increasing the absolute constant in exponential thinning. The preceding union argument on the quotient gives V with density $u\in[1/(8t^2),3/(16t^2)]$. Put $V_j=V+jS'$, of density $u_j$. Then $u_{j+1}\le (1+C\delta)u_j$. For $j\le 2/\delta$, $u_j=O(u)$ and $u_j-u=O(j\delta u)$.

For a set D let $P_i D(z)$ denote its density in the class of z modulo $2^i$, $0\le i\le d$. The projection and layer argument of projected affine relations applies to each $V_j,V_{j+1}$:
$$
 \mathbb E_z |P_d V_j-u_j|\le 2(u_{j+1}-u_j)/h_d=O(u\delta/h_d).
$$
Thus the same bound holds for each i by averaging. Use the multiplier box with both exponents in $[t,2t)$. The collision and trimming proof there still gives a fixed positive probability for $B_z=\{x:z+mx\in V\text{ for some box multiplier }m\}$ to have the required density. Indeed each multiplier and each difference of distinct multipliers has valuation at most d, and the density and trimming estimates are unchanged.

A witness m travels to $m'=mq_i/p_i$ at each step. The running bound keeps both exponents in $[3t/4,9t/4]$, so division is exact and $m/p_i\le6^{9t/4}\le2^{6t}$. Each translated summand is therefore in $S'$. The endpoint hits $V_r$ at a multiplier in the box extended by a in both directions.

Here are details ensuring the **same z** works. Use all multipliers with exponents in $[3t/4,9t/4]$, a family of size $O(t^2)$. The total density cost of their tests against $V_r\setminus V$ is at most
$$
 D_r(z)=\sum_m P_{v_2(m)}(V_r\setminus V)(z).
$$
It is increasing, with expectation $O(r\delta)$. Moreover $\mathbb E|D_r-\mathbb E D_r|=O(\delta/h_d)$ by the preceding conditional bounds and $t^2u=O(1)$. Write $R=1/h_d$. For dyadic r up to $2R$, Markov and a union bound give $D_r\le C r\delta\log(2+R)$ simultaneously except with arbitrarily small fixed probability by choosing C large. For dyadic r at least R and up to $2/\delta$, use the deviation estimate instead, summing failure probabilities $O(R/(Cr))$. This gives $D_r\le C' r\delta$ there. Monotonicity and the first dyadic point at least R give the displayed minimum for all integer r up to $1/\delta$. Beyond this the claimed bound is trivial. At zero the cost is zero.

For the extra terminal multipliers tested against V itself, $\sup_{i\le d}P_i V(z)\le C u$ outside an arbitrarily small fixed probability by the nonnegative martingale maximal inequality (or select disjoint first exceeding classes). There are $O(at)$ extra labels for integer a, giving $O(a/t)$. All exceptions can be made smaller together than the density success probability, proving existence.

[Checker](check_affine_walks.py) passed 5,876 exponent updates and 14,024 zero-translation branch checks, including nontrivial returns at zero final exponents. This tests the path bookkeeping only. A lower bound forcing escape under these operations is missing.
