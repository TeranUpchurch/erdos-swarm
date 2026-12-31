# Notes on Erdős #1053 (k-perfect: must k = o(log log n)?)

## Attempt 1 (2026-12-23), short session
- Claim: if σ(n)=kn then k=o(log log n). Robin/Gronwall give k ≤ e^γ log log n + O(1/log log n), so the question is only about the constant.
- Size gives no contradiction. k ≥ ε log log n needs ∏_{p|n} p/(p-1) ≫ ε log log n, which holds when n is divisible by most primes up to y=(log n)^{c(ε)}. The product of those primes is exp((log n)^c), far smaller than n. So any proof has to use the divisibility σ(n)=kn, not size or Mertens alone. (This matches prior_art's "failed approaches".)
- Obstacle: we cannot control the multiplicative structure of σ(p^a) = (p^{a+1}-1)/(p-1). With large exponents a_p, the Zsigmondy primes of p^{a+1}-1 can all be small and already divide n, so the "chain pushes n up" argument does not close. No new lemma found.
- Outcome: none. Did not try computation, since finite data cannot decide the asymptotic.
- Suggestion for next attempt: the bounded-exponent case (all a_p ≤ A) seems to follow already from the Zenodo H_B bounds, since H_A = 0 there. So it is probably not new. A real partial result would need to handle many small primes with unbounded exponents.
