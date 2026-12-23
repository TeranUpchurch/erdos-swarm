# Prior art for Erdős Problem 929

## verdict
open

## evidence
- The formal-conjectures file for 929 lists part i (estimate S(k)) and part ii (S(k) ≥ k^{1-o(1)}) as research open. Only the Rosser lower bound k^{1/2-ε} and the trivial upper bound S(k) ≤ k+1 are marked solved.
- The plasma-ai claim page (FGKMT) is an upper-bound claim only: S(k) ≪ k log₂k/(log k log₃k), via the covering result in 'Long gaps between primes'. The page itself says the k^{1-o(1)} lower-bound question stays open.
- The ledger lead (OpenAI, 2026-09-25) uses the Jacobsthal bound h(r) ≪ r²/(log log r)² to get S(k) ≫ √k log k loglog k. That is a better lower bound but still about k^{1/2}, far from k^{1-o(1)}.
- Reformulation: S(k) is the least x such that primes ≤ x can cover k consecutive integers with one residue class per prime. This is the Jacobsthal-type function Y(x). The question S(k) ≥ k^{1-o(1)} is equivalent to Y(x) ≤ x^{1+o(1)}. The best known upper bounds are Iwaniec-type, about x² (up to logs). The best known lower bounds are about x log x · logloglog x/(loglog x)² (Pintz and FGKMT). A web search found no improvement past the quadratic range.
- The lefttosolve variants marked solved are only 'rosser' and 'trivial_upper'. The open and closed PRs for parts.i and parts.ii are Lean batch attempts. I saw no merged proof of part ii; the Dec 2026 'parts.ii' PRs are R-/H-refinements with unclear status.
- The vibemathing repo for 929 is candidate-only and claims no result.

## not checked
- The contents of the lefttosolve PR diffs (#294287, #264051, #286908, #106708, #311473, #300545). I did not read them, so I can't rule out that one is a real attempt at parts.ii, and 'merged' may mean only a partial or reduction lemma.
- The deeper folders of the vibemathing repo.
- arXiv listing searches for the last few weeks. I ran only one general web search.
- Erdős's 1976 Manitoba paper, and any stated conjecture there for the true order of S(k).
- I did not verify the exact form of the Pintz and FGKMT lower bounds on Y(x) against the papers.

## known results
- Trivial upper bound: S(k) ≤ k+1.
- Upper bound S(k) ≪ k log₂k/(log k log₃k) from FGKMT (JAMS 2018), via Y(x) ≫ x log x · (log₃x)/(log₂x) type bounds.
- Lower bound S(k) ≥ k^{1/2-o(1)} (Rosser sieve). The ledger reports S(k) ≫ √k log k loglog k from the Jacobsthal bound h(r) ≪ r²/(loglog r)².
- Iwaniec: h(r) ≪ (r log r)². Costello–Watts give an explicit constant for 50 ≤ r ≤ 10⁴.
- The Jacobsthal conjecture h(r) ≪ r^{1+o(1)} (even r log² r) is the equivalent open statement.

## failed approaches
- Sieve methods (Rosser, Iwaniec's linear/Selberg-type bound) stop at the square-root exponent. The sieve loses because the sifted set is controlled only by the large-sieve/Selberg main term and cannot use the 'one class per prime' structure. This is the same barrier as the Jacobsthal-function quadratic bound, which has stood since Iwaniec (1978).
- I found no record of a published disproof, so no counterexample route is known.

## tractability
1

## attack
Part ii is equivalent to the Jacobsthal-function conjecture h(r) ≪ r^{1+o(1)}, which has resisted since Iwaniec's 1978 bound, so I score it 1. Three lines, each with its obstacle:
1. Large sieve with a one-class-per-prime constraint. Count n ≤ N with no uncovered position, using the Montgomery or Gallagher larger sieve over the small primes p ≤ x. The obstacle is that the larger sieve loses a factor of about x to the exponent when the covered set is nearly the whole interval, and that loss is the barrier at 1/2.
2. Disprove it. Search for coverings of an interval of length ≥ x^{1+δ} by primes ≤ x. FGKMT-style constructions give x log x times a slowly growing factor, and a power gain would need a genuinely new construction. The obstacle is that random and greedy constructions saturate near x log x, and a SAT or ILP search can only reach x of a few hundred, which is too small to see x^{1+δ} versus x log x.
3. Unconventional: treat covering as a fractional or LP relaxation. Weight each prime's class choice by a probability measure and ask for the dual (a function on [1,k] that has small mass on every class mod p). Any such dual with total mass above about x^{1+o(1)} would give the lower bound. The obstacle is that the integrality gap between the LP and an actual choice is exactly what the sieve cannot control.
I would not commit hours of compute here unless line 2 has a cheap computational test, for example computing exact Y(x) for x up to about 100 and checking whether Y(x)/x grows faster than log x.
