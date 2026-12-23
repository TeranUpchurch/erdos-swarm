# Direct attempts (session of 23 Dec 2026)

Notes from problems looked at by hand, outside the swarm. Nothing here is a solution. All of it is unrefereed.

## 1056: consecutive intervals with product 1 mod p
Reformulation: k adjacent intervals with product ≡ 1 (mod p) exist exactly when m ↦ m! (mod p), for 0 ≤ m ≤ p−1, takes some value at least k+1 times.

Polynomial idea: find an algebraic θ with (θ+1)(θ+2)…(θ+a) = 1 for several a. Then every prime splitting θ's minimal polynomial gives the pattern, so it holds for infinitely many p. Searched: f_a(x) = (x+1)…(x+a) − 1 for a ≤ 60 has no common factor between any two f_a, f_b. So pure polynomial families fail, and any proof for all k needs p-dependent structure. The only closed-form values are 0! = 1! = (p−2)! = 1 and ((p−1)/2)! = ±1 when p ≡ 3 (mod 4). These give at most k = 3, which matches the known "tetrad" result.

## 835: coloring k-subsets of [2k] with k+1 colors
This is equivalent to a large set of Steiner systems S(k−1, k, 2k). Divisibility for S(k−1,k,2k) is the condition that (k+1) divides C(k+j, j) for 1 ≤ j ≤ k, and that holds exactly when k+1 is prime. By brute force, at most 2 of the 30 labelled S(3,4,8) are pairwise disjoint, so k = 4 fails. Kramer–Mesner already give the same for S(5,6,12), so k = 6 fails. Both points are already known: Ma–Tang exclude composite k+1. Open from k = 10 on, where even S(9,10,20) is unknown.

## 413(ii)
Lau (arXiv:2604.15042, Thm 1.3, translated) gives ω(n−k) ≤ C log(k+2), which answers the ε-question. This was already recorded on the Erdős Ledger. Part (i) requires n−1 to be a prime power and (n−2)/2 essentially prime, so it is at least as hard as Sophie Germain–type questions.

## 932, 826, 312, 236, 428, 913, 1137
Each was looked at and set aside. Reasons in brief:
- 932: needs two structured smooth numbers inside one prime gap. Random-model counts are below 1 for CRT-type constructions.
- 826: τ(n+k) ≪ k needs Lau's sieve with dimension about (log x)^0.69, far beyond his (log x)^(1/1000). The union bound also fails at the sharp constant 1/log 2.
- 312: Korsky's bound is exp(−c√(K log K)), and the prime denominators alone already cost x²/log x in his method.
- 236: an adversarial n ≡ 0 (mod every odd prime ≤ z) defeats every small-prime sieve, so o(log n) needs large-prime information.
- 428: equivalent to prime k-tuples with k ≈ n/log n.
- 913: needs infinitely many primes in thin polynomial families.
- 1137: needs control of maximal prime gaps.
