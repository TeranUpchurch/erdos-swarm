# Notes on Erdős 1184 (attempt 1, 2026-12-23)

Claim: for fixed α>1 and n = k^{α+o(1)}, the number of k-smooth integers in (n, n+k] is (ρ(α)+o(1))k. This must hold for EVERY such n, i.e. smooth numbers in every interval [x, x+x^{1/α}] with smoothness x^{1/α}.

## Status of what's known (see prior_art.md)
- 1<α<30/17 unconditional, α<2 under RH (Younis 2024).
- Almost all n: this follows directly from Matomäki–Radziwiłł (Annals 2016, Thm 1). The indicator of X^{1/α}-smooth numbers is a real multiplicative function bounded by 1, and h=k→∞. So the "almost all n" version is KNOWN and not a partial result.
- For α>2, even the existence of ONE k-smooth number in every (n,n+k] is an open problem (a Granville-type conjecture on smooth numbers in intervals shorter than √x). A full proof would settle it, so it is far beyond reach.

## Attacks tried and where each failed
1. **Disproof by CRT or structured n.** Total "smooth mass" Σ_i log(k-smooth part of n+i) ≤ Σ_{p^a} log p·⌈k/p^a⌉ = k log k + O(αk) for EVERY n, because #{i≤k: p^a | n+i} ≤ ⌈k/p^a⌉. Structured n can only redistribute this mass. Getting more than ρ(α)k smooth values would need mass to concentrate across many primes at once, which needs CRT moduli of size e^{ck} ≫ k^α. Dead. This mass bound is exactly Erdős's bound f ≥ (1-1/α)k.
2. **Polynomial families** ((x+a)(x+b) with x≈k^{α/2}, or x²-j²). Only O(√k) values land in a window of length k. Negligible. Dead.
3. **Hildebrand-type recursion** (log m = Σ_{p^a||m} log p^a) for an upper bound on the smooth count. One step gives Erdős's 1/α bound. Iterating needs counts in subintervals of length h/p near x/p. The "+1" rounding errors summed over pairs p,q ≤ k are ~k²/log² k ≫ k. Restricting to d ≤ h needs a weighted identity that doesn't exist in usable form. Dead at the second iteration.
4. **Sieve upper bound** (sift out primes in (k, n]). The primes to sift are > k = interval length, so the level of distribution is below the sifting range. The fundamental lemma gives nothing. Dead.
5. **Numerics** (exp.py: all windows with n ∈ [k^{α-.05}, k^{α+.05}]). k=300, α=2.5: mean 0.113, min 0.063, max 0.16, ρ=0.130. k=1000, α=2.2: mean 0.192, min 0.156, max 0.235. k=150, α=3: min 0, max 0.1. The fluctuations look binomial/random. No structured outliers, so no hint of a counterexample. A min of 0 at small k fits a binomial with mean ~7.

## Verdict
No new result. The full claim for α ≥ 30/17 (unconditional) needs new zero-density input (Guth–Maynard into Younis's Perron argument might push 30/17 somewhat). α ≥ 2 needs fundamentally new ideas on smooth numbers in very short intervals for EVERY x.
Best next idea if anyone retries: carefully redo Younis's proof with Guth–Maynard's zero density N(σ,T) ≪ T^{30(1-σ)/13+ε}. This could extend the unconditional range of α. That is a long, technical, partial result only.
