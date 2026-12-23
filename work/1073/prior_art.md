# Prior art for Erdős Problem 1073

## verdict
open

## evidence
- Every lead in status.json that bounds A(x) gives only x/log x-type upper bounds, which are far from x^{o(1)}.
- Bhav Jain (Zenodo 25141004, 2026-12-13) reports A(x) >> log x/(log log x)^2 and A(x) << x/sqrt(log x loglog x). The same work gives an exhaustive count of 29,985 composite divisors up to 10^12 and a heuristic. It does not claim x^{o(1)}.
- Ahraz Arifuddin (AI-assisted, ledger 2026-12-18, math0 PR 183) claims A(x) <= (log(8/5)+o(1)) x/log x. The repo jrusakie/erdos-1073 and formal-conjectures PR 10801 also claim only an x/log x bound. This is a trivial-type bound, not x^{o(1)}.
- The 'erdos_1073.variants.nonempty' PRs (formal-conjectures 2799, 3007, 3315) concern a variant about existence of such u. They do not address the growth rate.
- The lefttosolve2/open-math-agents batch PRs and the vibemathing repo are auto-generated attempts. I did not read their contents and have no sign that any claims x^{o(1)}.
- I did not read any lead's full text. This verdict rests on the lead summaries in status.json only.

## not checked
- Contents of the Zenodo preprint, the jrusakie repo, the vibemathing repo and the open-math-agents PRs (read only titles and summaries).
- No web or arXiv search was run for other authors, for example Erdős-Stewart-style or Wilson-prime-type work on divisors of n!+1.
- The formal-conjectures source file's comments on the problem, which may cite the original reference.
- Whether an x^{o(1)} claim is hidden in the large batch PRs.

## known results
- Upper bound A(x) << x/log x (Arifuddin with Lean, and the jrusakie repo); constant (log(8/5)+o(1)) claimed.
- Upper bound A(x) << x/sqrt(log x loglog x) (Jain).
- Lower bound A(x) >> log x/(log log x)^2 (Jain).
- Exact A(10^12) = 29,985, reproduced independently. jrusakie reports exact values up to 10^14.
- The gap between log x-type growth from below and x/log x from above leaves x^{o(1)} undecided.

## failed approaches
- Elementary sieve and PNT counting only reaches x/log x or a small power-of-log saving. It does not reach x^{o(1)}.
- A composite u dividing n!+1 has all prime factors greater than n, so n < sqrt(u) when u is composite with smallest prime factor above n. Controlling how many such u exist needs the distribution of solutions to n! ≡ -1 mod p. Nothing known controls that, so the bounds stay at x/log x.
- Heuristics suggest A(x) is very small, but no proof exists.

## tractability
1

## attack
Use the structure of u = p·m. If u divides n!+1 and u is composite, every prime factor of u exceeds n. So u is a product of primes q > n with n! ≡ -1 mod q, and u ≥ (n+1)^2. Counting such u up to x needs a bound on the number of primes q ≤ x with n! ≡ -1 mod q for some n < q, together with their products. A route is to show that for most n < sqrt(x), n!+1 has few prime factors in the relevant range, using sieve or large-sieve input on factorial residues. The obstacle is that there are no known equidistribution or large-sieve results for n! mod p. A bound of x^{o(1)} would force strong control of factorial values modulo primes, comparable to open Wilson-quotient-type questions.
