# Prior art for Erdős Problem 1200

## verdict
open

## evidence
- The Ledger lead at itsdavis.com (Cinna Davis with OpenAI Codex, 2026-12-12) was fetched. It says it does not claim to solve the general conjecture. Its theorem: for any fixed reciprocal cost K, arbitrary residue classes at primes up to N^(1/2+c·e^-K) leave a positive proportion of N consecutive integers uncovered. It says the case with primes up to N remains open. It has no Lean proof or independent review.
- The other Ledger leads (issue 63, the two-shifts note, the common-shift note for θ<1/4) are special cases: a common shift, two shifts, or random classes. None settles the exact statement, which allows primes up to x, arbitrary residues and one fixed constant C. I did not open these pages. I judged them from their status.json descriptions.
- The exact-value leads are finite computations of the minimum cost mu(N): N≤40 from erdosproblemaday, 41–64 from f3rnandomoreno, 65–78 from backlands420. They say nothing about the asymptotics.
- The GitHub PRs are formalisations of the statement (formal-conjectures #8367 merged, plus closed attempts). A PR titled 'omitted modulus upper bound' (#3829) was closed. Titles only, not opened. The status.json leads include no full answer.
- A web search found no paper settling the problem. The results were about covering systems with distinct moduli (Hough, Balister et al.), a different question.

## not checked
- Original Erdős–Ruzsa source and any known direction of the conjecture. I could not confirm whether it was conjectured that C exists or that it does not.
- The contents of GitHub issue 63, PR #3829, the open-math-agents PRs, and the two repos with exact mu(N) values.
- arXiv listing search for the last few weeks, using author names (Ruzsa, Filaseta, Ford, Konyagin, Pomerance, Green) and terms such as 'Jacobsthal function prime reciprocal'.
- Whether Bloom's erdosproblems.com page cites a resolution or comments. I did not open it, per the rules.

## known results
- Davis/Codex (unreviewed): if the sum of 1/p is at most K and all primes are at most N^(1/2+c·e^-K), a positive fraction of integers is uncovered. This is a sieve-type result that stops at exponent about 1/2. Primes up to N are needed.
- Exact minimum costs mu(N) are computed for N up to 78. The largest finite cost for N≤40 is 24403493/17160990, at N=28.
- Brun/Selberg-type sieve arguments handle primes up to N^(small) with bounded cost. The difficulty is the large primes between N^(1/2) and N.

## failed approaches
- The sieve and large-sieve route stalls at primes of size N^(1/2). Above that, a prime p covers only about N/p integers, and the sieve loses control of the overlaps.
- The common-shift and two-shift special cases only reach θ<1/4, or just two shifts. Random classes above N^θ work, but that is a probabilistic special case that does not cover adversarial choices of classes.

## tractability
1

## attack
1) Extend the sieve beyond N^(1/2). Use a large-sieve or Fourier-analytic bound on the overlaps of the large-prime classes together with a count of how much the small primes can cover. Obstacle: a prime p>√N covers about N/p integers, so the primes' total coverage is about N·K, and only a very efficient arrangement covers everything. Any proof must rule out arrangements of large primes whose classes are algebraically correlated. 2) Look for a counterexample by computation. Extend the exact mu(N) data and look for growth (it appears to rise, but the data run only to about 78). Fit mu(N) against log log N or similar. A proven divergence of mu would settle the problem negatively, and a provably bounded mu would settle it positively. Obstacle: the data are far too short to separate bounded from slowly diverging growth. 3) Unconventional: treat it as a Jacobsthal-function problem. Choose the classes a_p ≡ -(i) mod p for a CRT-built system, or use an LP-duality or probabilistic-method certificate for the lower bound on the cost. Obstacle: it needs a dual weighting on [1,N] that works for all possible class choices, which resembles the original difficulty. A solver with hours of compute is unlikely to settle it. A small chance of progress comes from sharpening the exact-cost data."]
