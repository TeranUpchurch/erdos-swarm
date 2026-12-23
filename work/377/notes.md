# Notes on Erdős 377 (attempt 1, 2026-12-23)

Write f(n) = sum of 1/p over primes p <= n with p not dividing C(2n,n). By Kummer, p does not divide C(2n,n)
iff every base-p digit of n is <= (p-1)/2.

## Computation
- `search.py N` computes f(n) for all n <= N with numpy (N = 1e5 takes 24 s).
  It confirms max_{n<=1e5} f = f(3250) = 1.1792429. The next values are f(79057) = 1.1259 and f(3160) = 1.1155.
- Heuristic exponent. Suppose the digit restrictions in the bases in P are independent. Then the number of n <= X
  with small digits in every base in P is about X^{e(P)}, where e(P) = 1 - sum_{p in P} log(2p/(p+1))/log p.
  For P = {3,5,7}, e = +0.026 (expect infinitely many such n, with sum of 1/p = 0.676).
  For P = {3,5,7,11}, e = -0.227 (expect finitely many).

## Heuristic picture (points to "bounded")
Primes in (log n, n] contribute about gamma_0 ~ 0.508, pointwise (Javilop; unverified).
For small primes, a set P of primes that are small-digit together must satisfy sum_P log(2p/(p+1))/log p <~ 1.
Because (1/p)/(1/log p) = (log p)/p is decreasing, sum_P 1/p is then bounded by an absolute constant.
So heuristically limsup f is about gamma_0 + 0.7 ~ 1.2, which matches the numerics (1.179).
I therefore expect the answer to be YES (bounded). A disproof would go against every heuristic.

## Attacks tried, and why each fails
1. **Construction / disproof.** To make f unbounded you need n with small digits in many bases at once, and the sum
   of 1/p over those bases must be unbounded. The heuristic exponent goes negative after about four small primes,
   so this is very unlikely. In any case, nobody can even construct infinitely many n with
   gcd(C(2n,n),105) = 1 (Graham's open $1000 question), so constructive tools do not exist. Dead.
2. **Barrier (reduction).** Suppose f <= C for all n. Take y with sum_{p<=y} 1/p > C.
   Then NO n > y has small digits in every base p <= y. That is, for some finite set of primes, gcd(C(2n,n), prod P) = 1
   happens only finitely often. As far as I know, no such finiteness statement is proved for any finite P:
   EGRS proved the infinite-often direction for two primes, and nothing on finiteness is known.
   So a proof of 377 implies a currently unknown result of Erdős-ternary-digit / Furstenberg x p, x q type.
   This explains why the "small-prime core" H1 is stuck.
3. **Discrete Furstenberg / dimension theory** (Shmerkin; Wu; Glasscock-Moreira-Richter on the discrete
   transversality of x p- and x q-invariant subsets of N). These give counting bounds
   #{n <= X in the multi-base intersection} <= X^{max(0, sum dims - (k-1)) + eps}. That reproduces the known O(X^eps)
   exceptional-set bound, but it can never give emptiness. Dead for pointwise bounds.
4. **Bootstrapping a count into emptiness via self-similarity.** If the intersection set S were closed under a common
   contracting map T, then an X^eps bound plus closure would force structure. But floor(n/p) keeps the base-p digit
   condition and destroys the base-q condition, and the same holds for n mod p^j. No common operation exists. Dead.
5. **Baker / linear forms in logarithms** (Senge-Straus, Stewart: few nonzero digits in two bases).
   These need a bounded number of nonzero digits, but here a positive proportion of each digit's values is allowed. Dead.
6. **Potential function / branching over scales** (prior_art line 3). Different bases give incommensurable scale
   hierarchies. Any potential that worked would prove the finiteness statement in item 2, so this runs into the same barrier.

## Status
None. Proving the statement requires a pointwise multi-base digit-restriction finiteness theorem
(a cousin of Erdős's conjecture on the ternary digits of 2^n), which is beyond current methods.
Disproving it contradicts every heuristic and needs constructions nobody has, even for {3,5,7}.

Best next idea, if anyone continues: look for a conditional result. For example, show that 377 is EQUIVALENT to
"for some finite set of primes P, gcd(C(2n,n), prod P) = 1 for only finitely many n" together with the pointwise
gamma_0 statement for primes > log n. That would make the barrier precise. The converse direction would need
uniformity in n for the small primes up to log n, so it is not automatic.
