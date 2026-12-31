# Notes on Erdős 1181 (attempt 1, 2026-12-23)

## Reduction (standard, correct)
L=floor(log n), Q=(1-c)L^2. Failure at n <=> every prime p<Q divides some n+i, i<=L.
Primes p in (L,Q) divide at most one n+i, so with S_i = product of the distinct primes in (L,Q) dividing n+i:
  sum_i log S_i >= theta(Q)-theta(L) ~ (1-c)L^2,  while sum_i log(n+i) ~ L^2.
The primes <= L only account for about log(L!) ~ L log L, which is negligible.
So a failure means: L consecutive integers near e^L, and on average a fraction (1-c) of each one's
log is made of DISTINCT primes in (L, L^2), with disjoint supports across the i.
To disprove failures you must show that L consecutive integers cannot all be (nearly) (log x)^2-smooth.

## Why this attempt stopped (obstacle)
- The heuristic says the claim is true by a wide margin: there are ~e^{Q/2} assignments, each of which
  survives with probability ~e^{L-Q}, so the expected count is about e^{-Q/2}. Yu: Q(n)~log n in normal order.
  A disproof is not plausible.
- A proof needs an "every n" statement about short runs of very smooth numbers (y=(log x)^2, run length log x).
  Current tools (Baker/Størmer for consecutive smooth numbers; Sylvester–Erdős/Ramachandra–Shorey on the
  largest prime factor of products of consecutive integers, which give P >> k log k only) are far from
  k^2-scale smoothness. Counting arguments (Yu, Kiral) only bound the size of the exceptional set.
- Things tried in my head that do NOT help: counting the number of mid primes instead of weighting by log
  (it loses the factor 2 from log Q = 2 log L), Legendre-valuation waste from p<=L (only L log L),
  abc on pairs n+i, n+j (the radicals are large because the parts are squarefree).
Verdict: no progress; it needs a new idea about rigidity of disjoint-support smooth runs.
