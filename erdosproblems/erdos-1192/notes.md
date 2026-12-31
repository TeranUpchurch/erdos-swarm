# Notes on Erdős 1192 (attempt 1, 2026-12-23)

Short attempt with a small budget. No progress. These are quick checks so the next attempt can skip them.

- Digit-class basis: A = union of A_i, where A_i is the set of binary numbers with 1-bits only in positions ≡ i (mod r). It is a basis of order r with |A∩[1,x]| ≍ x^{1/r}, but it is DEAD. Within A_0 (digits 0/1 in base q=2^r), the r-fold sums have no carries, so f(n) ≥ ∏_j C(r,d_j). This gives Σ f^2 ≥ C(2r,r)^k against x = 2^{rk}, and C(2r,r) > 2^r for r ≥ 2, so the bound fails exponentially. The same-class sums are what kill it.
- Product (CRT) constructions in the cyclic form: B = B1×B2 gives E(B) = E(B1)E(B2). Every r ≥ 3 basis of a nontrivial group has E/m bounded below by a constant greater than 1 (a perfect r-fold basis is impossible in general), so k factors cost C^k. That is a log loss over scales. DEAD, and consistent with the iterated-lift obstruction listed in prior_art.
- Single-scale splitting (A = M·C ∪ D with D ⊂ [0,M)) only works at one scale. Making it multiscale reintroduces the same multiplicative constant at each level.
- Conclusion: any construction has to avoid per-scale multiplicative losses. That means a single global algebraic object, as in Ruzsa's r=2 construction, rather than a composition. I could not find one.
