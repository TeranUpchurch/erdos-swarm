# Prior art for Erdős Problem 68

## verdict
open

## evidence
- google-deepmind/formal-conjectures ErdosProblems/68.lean marks erdos_68 as 'research open', proved by sorry, with no formal_proof link (https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/68.lean).
- arXiv 2406.17593v4 (Ahmes series paper) calls irrationality of sum 1/(n!-1) an open problem, citing Erdős–Straus. Only the first 100,000 of about 128,500 characters were read.
- Zenodo 24766169 (Yi Yu, AI-assisted, unreviewed) says 'The irrationality problem remains open'. It only bounds how often the large-prime part of partial-sum denominators is small.
- Zenodo 24733014 (Yi Yu) says its density-one denominator estimate does not bear on irrationality.
- github.com/janpopowicz/erdos68 says the author could not settle irrationality. It claims only a finite exclusion of denominators and an obstruction to one truncation approach.
- github.com/jrusakie/erdos-68 calls itself a partial result: denominator growth for partial sums, not irrationality of the sum.
- Will Cook's RESULTS.md (#68 section) says irrationality is unproved because cofinally many non-unit factorial carries have not been produced.
- github.com/vibemathing/...-68 is labelled candidate-only and open-problem. Its front page claims no solution; its subfolders were not opened.
- erdosproblemaday.com/problem/68 lists it as open and shows only a partial submission (Rusakiewicz).
- Web and arXiv searches, including for December 2026 claims, found no proof or disproof. The AI result in arXiv 2601.21442 concerns a different Erdős–Graham series.

## not checked
- erdosproblems.com page and forum thread (excluded by instruction), so any comment or reservation posted there is unseen.
- Cook's PDF paper: the fetch returned compressed binary that was not decoded. The last 57,000 characters of RESULTS.md were also not read.
- Contents of the lefttosolve2/open-math-agents PRs. PR 36307 showed only metadata. The merged R1 and R1.H2 nodes look like subgoals from their names, but that is an inference. The other batch PRs and closed formal-conjectures PRs and issues were not opened.
- conjectures.io/problems/erdos68-erdos-68 returned HTTP 522.
- Ledger lead zenodo.org/records/21131018 (Ivanov, 'Constant D') was not opened; its title does not suggest an irrationality proof.
- Full texts of Erdős–Straus, Erdős–Graham (1980), Erdős (1988) and Hančl–Tijdeman (2005, 2010) were not read.
- One search summary mentioned a 'Chojecki and GPT-5.4 Pro' affirmative answer that it could not attach to a problem number. Nothing found ties it to #68, but I did not confirm which problem it refers to.
- status.json lists no failed_sources, so there was nothing to retry.

## known results
- Identity (stated in formal-conjectures): sum_{n>=2} 1/(n!-1) = sum_{n>=2} sum_{k>=1} 1/(n!)^k.
- Cook (unreviewed, partly in Lean): if S = a/q then q does not divide 299999! and q >= 2^39990.
- Cook: liminf log lcm_{2<=n<=N}(n!-1) / (N^(3/2) log N) >= 2*sqrt(2)/3. This concerns the lcm before cancellation.
- Cook: irrationality is equivalent to cofinally many non-unit factorial carries (Lean, per the repository).
- popowicz (unverified): q exceeds 10^3,000,000.
- Rusakiewicz (AI-assisted, awaiting review): for each c > 0, only O_c(sqrt X) indices n <= X have reduced denominator Q_n <= n^(cn).
- Yi Yu (AI-assisted, unreviewed): the large-prime part of the m-th partial-sum denominator satisfies log Q_m <= m^(3/2-eps) log m for at most O_eps(X^(1-eps)) values of m <= X.

## failed approaches
- Clearing each summand's denominator separately: lcm(n!-1) grows too fast for the denominator times the tail to be small.
- Lower bounds on partial-sum denominators: large partial-sum denominators are compatible with S being rational.
- Truncation-based denominator estimates: popowicz argues (unverified) that the reduced denominator times the truncation error typically grows.
- Finite certificates and computations: they only exclude denominators up to a bound, not the infinitely many cases needed.
- Finite cancellation forms MS+k (Cook): the surviving moments are classified, e.g. least positive multiplier 1380 at depth 4, but this gives no control of the tail.
- Extrapolating the small-prime pattern 'at most one critical root': Cook reports a counterexample at p = 12487.

## tractability
1

## attack
Use the factorial criterion: if S = a/q, then N!*S is an integer for every N >= q. So it is enough to show, for infinitely many N, that the fractional part of sum_{n<=N} N!/(n!-1) plus the tail sum_{n>N} N!/(n!-1) (about 1/(N+1)) is not an integer. One line is to find primes p > N dividing n!-1 for some n <= N whose contributions provably do not cancel, and then tie that to the exact carry at step N, for example along special N such as those near a prime (Wilson-type congruences). This is a suggestion that I have not tested. The obstacle is that nothing controls the reduced, post-cancellation residue of the finite sum to within about 1/N. Knowing its denominator is large does not do this, which is where the existing partial work stops. No new idea for that step was found.
