# #400 notes (desktop-erdos-search, 2026-12-31)

## 1. Reformulation as digit sums
Write s_p for the base-p digit sum. Legendre gives ν_p(u!) = (u − s_p(u))/(p − 1). With T = Σa_i = n + m,

  ν_p(n!) − Σ_i ν_p(a_i!) = (Σ_i s_p(a_i) − s_p(n) − m)/(p − 1).

So **a_1!⋯a_k! | n! with Σa_i = n + m if and only if Σ_i s_p(a_i) ≥ m + s_p(n) for every prime p.** Equivalently, in terms of the carries C_p(a) made when adding a_1, …, a_k in base p (since Σ_i s_p(a_i) = s_p(T) + (p−1)C_p):

  (p − 1)·C_p(a) ≥ m + s_p(n) − s_p(T).

For typical n, s_p(n) and s_p(T) are both (p−1)/2·log_p X + O(√log X·loglog X) when p is fixed. So the condition is C_p ≥ m/(p − 1) up to lower order, as in solved-conjectures (1).

- **p = 2:** C_2 ≤ (k − 1)·log₂X, which gives the upper bound.
- **Exactly full binary carries:** at a zero bit of T exactly one of the a_i has a 0 there; at a one bit of T all a_i have 1. So a_i = (2^L − 1) − z_i, where the z_i have disjoint binary supports whose union is the zero positions of T. There are k^{(#zeros of T)} ≈ X^{(1/2)log₂k} such tuples.

## 2. Heuristic: the natural guess fails for large k
Count k-tuples with the sum fixed (about X^{k−1} of them) and assume the base-p digit statistics are independent across bases. At excess (k−1)·log₂X:
- the binary condition costs X^{−((k−1) − ½log₂k)};
- base p needs a carry rate of (k−1)·log p/((p−1)log 2) per digit, out of at most k − 1, while uniform digits give about (k−1)/2;
- so only p = 3 and p = 5 cost anything; p = 7 needs 0.468(k−1) < 0.5(k−1);
- each cost is a one-sided large deviation of the carry Markov chain (transfer matrix in `scripts/first_moment.py`).

| k | binary cost | cost at 3, 5, … | slack (log_X of the expected count) |
|---|---|---|---|
| 2 | 0.500 | 0.091 | +0.41 |
| 3 | 1.208 | 0.255 | +0.54 |
| 4 | 2.000 | 0.459 | +0.54 |
| 6 | 3.708 | 0.921 | +0.37 |
| 8 | 5.500 | 1.414 | +0.09 |
| 9 | 6.415 | 1.666 | **−0.08** |
| 12 | 9.208 | 2.437 | −0.64 |

The binary slack ½log₂k grows like log k, while the cost at base 3 grows linearly in k. So for k ≥ 9 the heuristic expects no admissible tuple at excess (k−1 − δ)log₂n for typical n: **c_k < (k−1)/log 2 for k ≥ 9** (heuristically). For k ≤ 8 a positive first moment says nothing either way. (At k = 2 it is +0.41, yet the actual proof needed a much tighter Fourier-entropy inequality: 0.332 < 0.335.)

**Consequence.** For large k the constant c_k, if it exists, is fixed by a joint optimization over bases 2, 3 and 5, not by base 2 alone. This makes "determine c_k" much harder than at k = 2. Erdős asks only that it exist.

**Making the upper bound rigorous** needs an upper bound for the number of digit partitions (z_1, …, z_k) of T's zero bits whose numbers 2^L − 1 − z_i all have large base-3 digit sums. That is a joint large-deviation statement for binary and ternary digits. The Gelfond/Kim and Drmota results give only joint equidistribution at the CLT scale. Fourier L¹ bounds for digitally restricted sets (Mauduit–Rivat, Maynard style) are the likely tool, as in the solved-conjectures `compression.md`/`transfer.md`.

## 3. Plan for existence of c_k (k ≥ 3), without its value
1. **Only finitely many primes matter.** p > (log X)^4 is handled by one residue condition on a. For P_0 < p ≤ (log X)^4, a random point of the final interval works (solved-conjectures §5, which holds for any k). Dropping primes only weakens the conditions. So c_k(P_0), defined with primes ≤ P_0 only, is non-increasing in P_0, and the truth is its limit, provided the lower-bound construction can meet the primes ≤ P_0 jointly.
2. **Achievable carry-rate sets.** For typical T, let A_X(T) ⊂ R^{π(P_0)} be the set of vectors (C_p(a)/log_p X) over tuples with Σa_i = T. Then typical g_k(n)/log X ≈ max{c : (c·log p/(p−1))_p lies in the down-closure of A_X(T)}. Target theorem: **A_X(T) converges in the Hausdorff metric, in probability over T, to a deterministic convex set K.** Strict monotonicity along the ray then gives c_k.
3. **Blocks of scales** (as in solved-conjectures §2): a carry count is a sum over digit positions, and positions group into blocks of L binary digits. Boundary losses are O(1) per block, hence o(log X) as L → ∞. Environments of different blocks (T's digits in bases 2, 3 and 5) are asymptotically pairwise independent. The joint character has frequency ≥ c/A_{l'} at the finer scale, so an average over T ∈ [X, 2X] is O(A_{l'}/X). This yields a second-moment law of large numbers over blocks.
4. **Obstacle (main one).** A block's achievable local set depends on the parent interval's phase relative to the 3^j and 5^j grids, which earlier choices fix. Near the boundary of the local set (where the optimum lies) equidistribution over children is not guaranteed for every phase. So the global optimum is a max-plus product of state-dependent local operators, with a growing state space. Options: (a) show that the dependence on the phase costs o(L) per block (a uniform-in-phase local lemma); (b) a subadditive ergodic theorem for max-plus products over the skew product with the rotation θ_l = lL·log_p 2 mod 1, applied separately to each weight vector u (support function h(u)), with time sharing giving convexity.
5. **Concentration over n separately:** a bounded-differences or martingale argument over T's digit blocks, provided a change in one block's digits changes the optimum by O(L).

## 4. Next steps
- [ ] Make step 4(a) precise for k = 3 with primes {2, 3} only. A first test case: existence of the typical maximum of min(C_2/log₂X, C_3·log 2/…) over tuples.
- [ ] Check whether the solved-conjectures two-factor transfer lemma (T5) is already uniform in the parent phase. If so, 4(a) may follow from their machinery.
- [ ] Numerics: exact g_3(n) for n up to about 10^7 via the digit-sum criterion (prune with the binary structure in §1), and compare with the heuristic.
