# Partial results on Erdős Problem 359

**Neither question (a_k/k → ∞, a_k = O(k^{1+c})) is settled here.** What is proved:

Setting. n ≥ 1, a_1 = n, and a_{i+1} is the least integer > a_i that is not a sum of consecutive
terms among a_1..a_i. A(x) = #{i : a_i ≤ x}. "log" is natural. Implied constants may depend on n.
A *block* is a non-empty set of consecutive terms. The sequence is infinite, since finitely many
terms have finitely many block sums.

- **Theorem 1.** For all x ≥ 3: sum_{a_i ≤ x} 1/a_i ≥ (log log x)/log 2 − O_n(1).
  Moreover, with w = √x/log x, sum_{w < a_i ≤ x} 1/a_i ≥ 1 − O_n(1/log x) for all large x.
- **Corollary.** (a) limsup A(x) log x / x ≥ 1/log 2 (known: Porubský). (b) For every large x there is
  y in [√x/log x, x] with A(y) ≥ (2−o(1)) y/log x ≥ (1−o(1)) y/log y; so with k = A(y),
  a_k ≤ (1+o(1)) k log k. So good indices k occur in every such window.
- **Theorem 2.** For all large k: a_{k+1} < 0.355 k². (Trivial constant: 1/2. The sparse-ruler
  bound of Rédei and Rényi would give about 1/2.434 = 0.411.)
- **Theorem 3 (conditional).** (a) If a_k/k → ∞ then a_k = o(k²). More precisely, if
  liminf a_k/k ≥ ρ ≥ 3/2, then limsup a_{k+1}/k² ≤ c(ρ), where c(ρ) = ρ(1−s²)/2 and s = s(ρ) in [0,1)
  solves 1/(1+s) + artanh(s) = ρ; c(ρ) → 0 as ρ → ∞.
  (b) If A(y) ≤ (C+o(1)) y/log y, then a_k ≤ k^{γ+o(1)} with γ = 2e^{−1/C} < 2.

Novelty: Corollary (a) is known. Porubský's 1977 paper was not available, so I cannot exclude that
Theorem 1 is implicit in it. I know of no source for Theorem 2 or 3.

## Two basic facts

**(F1)** Every integer m ≥ n is a block sum of terms ≤ m. If m is a term, use the one-term block.
Otherwise a_i < m < a_{i+1} for some i, and by minimality of a_{i+1}, m is a block sum of a_1..a_i.

**(F2)** No term is a sum of a block of ≥ 2 terms. The members of such a block are smaller than the sum
(all terms are positive), so they are earlier terms, and the definition excludes the sum.

**Lemma 1 (counting).** For x ≥ n, x − n ≤ sum_{a_i ≤ x} min( x/a_i , √(2x)+1 ).

*Proof.* By (F1) the at least x−n integers in [n,x] are sums of distinct blocks with sum ≤ x. Count these
by first term a_i. A block of length l starting at a_i has sum ≥ l·a_i, so l ≤ x/a_i. Its terms are
distinct positive integers, so the sum is ≥ l(l+1)/2 and l ≤ √(2x). The length determines the block. ∎

## Theorem 1

Put w = √x/log x. The terms a_i ≤ w contribute at most A(w)(√(2x)+1) ≤ w(√(2x)+1) = O(x/log x) to
Lemma 1; the others at most x/a_i each. Dividing by x gives

  sum_{w < a_i ≤ x} 1/a_i ≥ 1 − C_1/log x  for all x ≥ X_1(n).  (1)

Iterate: x_0 = x, x_{j+1} = √x_j / log x_j, t_j = log x_j, so t_{j+1} = t_j/2 − log t_j. The windows
(x_{j+1}, x_j] are disjoint. Let M be a large constant (depending on n) and
J = ⌊log(t_0/M)/log 2⌋. Clearly t_j ≤ 2^{−j} t_0. With v_j = 2^j t_j,

  v_{j+1} = v_j − 2^{j+1} log t_j ≥ v_j − 2^{j+1} log(2^{−j} t_0).

As 2^{−J}t_0 < 2M, putting r = J − j, for j ≤ J the total loss is at most
sum_{r≥1} 2^{J−r+1}(log 2M + r log 2) ≤ C_2 2^J (1+log M) ≤ C_2 t_0 (1+log M)/M ≤ t_0/2
if M is large. (Inductively, as long as this holds, t_j ≥ 2^{−j}t_0/2 ≥ M/2, so every x_j used is
≥ X_1 and the logarithms are positive.) So (1) applies for each j < J, and
sum_{j<J} C_1/t_j ≤ 2C_1 sum_{j<J} 2^j/t_0 ≤ 2C_1/M. Adding (1) over j < J:

  sum_{a_i ≤ x} 1/a_i ≥ J − O(1) = (log log x)/log 2 − O_n(1). ∎

**Corollary.** (a) If A(y) ≤ C y/log y for all large y, partial summation gives
sum_{a_i≤x} 1/a_i ≤ C log log x + O(1), so C ≥ 1/log 2.
(b) Suppose A(y) ≤ ηy for all y in [w,x]. Then
sum_{w<a_i≤x} 1/a_i = A(x)/x − A(w)/w + ∫_w^x A(y)/y² dy ≤ η(1 + log(x/w)) = η(½+o(1)) log x.
By (1), η ≥ (2−o(1))/log x. So some y in [w,x] has A(y) ≥ (2−o(1)) y/log x, and
log x ≤ (2+o(1)) log y because y ≥ w. With k = A(y): a_k ≤ y ≤ (½+o(1)) k log x ≤ (1+o(1)) k log y,
and log y ≤ log k + log log x = (1+o(1)) log k. ∎

## Theorems 2 and 3(a)

**Lemma 2.** A(N) ≤ 2N/3 + O(log N). Hence liminf a_k/k ≥ 3/2.

*Proof.* Let β = |A ∩ (N/4, N/2]|. The at least β−1 sums of two neighbouring terms in this range
are distinct integers in (N/2, N], and by (F2) are not terms. So
|A ∩ (N/2,N]| ≤ N/2 + 1 − (β−1), and A(N) ≤ A(N/4) + β + N/2 + 2 − β = A(N/4) + N/2 + 2.
(If β = 0 this is trivial.) Iterate over N, N/4, N/16, ...; the main terms sum to (N/2)(4/3). ∎

**Lemma 3.** For 0 < z < 1 let F(z) be the area of {0 ≤ u ≤ v ≤ 1 : v² − u² ≤ z}, and s = √(1−z). Then
F(z) = (z/2)·g(s), where g(s) = 1/(1+s) + artanh(s).

*Proof.* For u ≤ s, v ranges over [u, √(u²+z)]; for u > s, over [u,1]. So F = ∫_0^s (√(u²+z) − u) du +
(1−s)²/2. As √(s²+z) = 1, the integral is s/2 + (z/2) log((1+s)/√z) − s²/2. Hence
F = (1−s)/2 + (z/2) log((1+s)/√z). Finally (1−s)/z = 1/(1+s), and
(1+s)/√(1−s²) = √((1+s)/(1−s)), whose logarithm is artanh(s). ∎

g(0) = 1, g′(s) = 1/(1−s²) − 1/(1+s)² > 0 for 0 < s < 1, and g(s) → ∞ as s → 1. So for ρ ≥ 1 there is a
unique s(ρ) in [0,1) with g(s(ρ)) = ρ.

**Proposition.** If liminf a_k/k ≥ ρ ≥ 3/2 then limsup a_{k+1}/k² ≤ c(ρ) = ρ(1−s(ρ)²)/2.

*Proof.* Let c = limsup a_{k+1}/k². It is finite, as the first k terms have k(k+1)/2 blocks, so by (F1)
a_{k+1} − n ≤ k(k+1)/2; in particular c ≤ 1/2. Assume c > 0. Fix ε in (0,1). There is C_ε with
a_i ≥ (ρ−ε)i − C_ε for all i. For 0 ≤ i < j ≤ K the block a_{i+1}+...+a_j is therefore at least
(ρ−ε)(j²−i²)/2 − C_ε K. Let X = a_{K+1} − 1. By (F1) the X − n + 1 integers in [n,X] are sums of distinct blocks
of the first K terms, so

  X − n + 1 ≤ #{0 ≤ i < j ≤ K : j² − i² ≤ 2(X + C_ε K)/(ρ−ε)}.

For each i, j ranges over an interval, whose integer count is its length + O(1); the length is a
piecewise monotone function of i bounded by K. So the count is K²·F(2X/((ρ−ε)K²) + O_ε(1/K)) + O(K),
where F(z) = 1/2 for z ≥ 1; F is continuous. Let K → ∞ along a sequence with X/K² → c, then ε → 0:

  c ≤ F(2c/ρ).

Here z = 2c/ρ ≤ 1/ρ < 1, so Lemma 3 gives ρz/2 = c ≤ (z/2) g(√(1−z)), i.e. g(√(1−z)) ≥ ρ. As g is increasing,
√(1−z) ≥ s(ρ), so z ≤ 1 − s(ρ)² and c = ρz/2 ≤ c(ρ). ∎

**Theorem 2.** By Lemma 2 take ρ = 3/2. Since
g(0.726) = 1/1.726 + ½ log(1.726/0.274) < 0.57938 + 0.92023 = 1.49961 < 3/2, we have s(3/2) > 0.726 and
c(3/2) < 0.75(1 − 0.726²) < 0.3547. Hence a_{k+1} < 0.355 k² for all large k. ∎

**Theorem 3(a).** The bound is the Proposition. If a_k/k → ∞, it holds for every ρ. For c(ρ) → 0: from
g(s) = ρ, artanh(s) ≥ ρ − 1, and 1 − s² = 1/cosh²(artanh s) ≤ 4e^{−2(ρ−1)}, so c(ρ) ≤ 2ρ e^{−2(ρ−1)} → 0. ∎

(Contrapositive: if a_{k+1} ≥ ck² infinitely often for some c > 0, the sequence has positive upper
density.)

## Theorem 3(b)

Let x = a_{K+1} − 1 and w = √x/log x. Since x ≤ K² for large K, log K ≥ ½ log x > log w. All terms ≤ x are
among the first K, so (1) reads

  sum_{i ≤ K, a_i > w} 1/a_i ≥ 1 − o(1).

The hypothesis at y = a_i gives i ≤ (C+o(1)) a_i/log a_i, so a_i ≥ (1/C − o(1)) i log i. Put
I = w/log w. The terms with i ≤ I and a_i > w contribute at most I/w = o(1). The terms with I < i ≤ K
contribute at most (C+o(1)) sum_{I<i≤K} 1/(i log i) = (C+o(1)) log(log K/log I) + o(1). The ratio
log K/log I is bounded (K ≤ x), and log I = (½+o(1)) log x. So

  log( 2 log K / log x ) ≥ 1/C − o(1), i.e. log x ≤ (2e^{−1/C} + o(1)) log K. ∎

(By the Corollary C ≥ 1/log 2, so γ ≥ 1; and γ = 1 at C = 1/log 2.)

## What remains

Everything asked: a_k/k → ∞, and a_k = O(k^{1+c}) for every c > 0. Unconditionally even a_k = o(k²) is not
proved here. The method only counts blocks and never uses coincidences between block sums, so it
cannot give the full upper bound: even assuming Andrews' order A(y) ≍ y log log y/log y, the
argument of 3(b) yields only an exponent tending to 2.

Numerical sanity checks (not used in any proof): `seq.py` (Lemma 1, the density lemma, Theorem 1's
sums, for n = 1 up to 2·10^6 and n = 7 up to 2·10^5) and `check.py` (Lemma 3, the constants).
