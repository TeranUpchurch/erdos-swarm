# Prior art for Erdős Problem 1072

## verdict
open

## evidence
- Yu's Zenodo preprint 25065547 (Dec 2026) proves only: ≫ log Y/(log log Y)^2 primes p≤Y with f(p)<p/12, and limsup P(n!+1)/n ≥ 1+16 log 2. The page states both questions of #1072 remain open (fetched; proofs unverified).
- Ledger lead from convariance (2026-12-12) is a conditional/research lead giving (1-o(1)) log Y/log log Y primes with f(p)<p/12. It is a sparse-set result and says nothing about almost all primes.
- Yu's computation up to p≤10^7 shows about 35.4% of primes have f(p)=p-1. This is numerical evidence only, not a proof.
- The other Yu Zenodo preprints (24714742, 24704222, 24701204) have titles about separated reflected indices, a mass bound and prime counts. All are counts of primes with early occurrences of -1, which is the opposite direction from either question.
- The GitHub lefttosolve Lean PRs (Erdos1072 parts i, ii and variants littleo) are batch or auto-generated files. I did not open them. Merged 'littleo' titles could be formalizations of partial statements, but nothing indicates a full resolution.
- The DeepMind formal-conjectures page records the problem as open, and notes the Erdős–Hardy–Subbarao belief that #{p≤x: f(p)=p-1}=o(x/log x). The 35% data in Yu's preprint contradicts that belief.

## not checked
- Contents of the lefttosolve Lean PRs (301240, 241208, 296126, 164283, 235599, 286143, 192759, 204829, 115257). In particular I did not check whether 'variants.littleo' proves f(p)/p→0 or just a formal statement or sorry.
- The vibemathing GitHub repo.
- The hexagonmath.org PDF.
- The other three Yu Zenodo preprints (full text).
- Lai's published paper on the largest prime factor of n!+1 (the 1+9 log 2 bound) and the original Erdős–Hardy–Subbarao paper.
- arXiv listings from the last few weeks, beyond one standard search.
- The erdosproblems.com page (excluded by the rules).

## known results
- Wilson's theorem gives f(p)≤p-1 for all primes p.
- Reflection identity: n!(p-1-n)! ≡ (-1)^{n+1} mod p. Hence n!≡-1 iff (p-1-n)! ≡ (-1)^n. This links f(p) to the index set where factorials hit ±1.
- Lai: limsup P(n!+1)/n ≥ 1+9 log 2. Yu (preprint, unverified) improves it to 1+16 log 2.
- Yu (preprint): ≫ log Y/(log log Y)^2 primes p≤Y have f(p)<p/12.
- Erdős–Hardy–Subbarao belief: #{p≤x: f(p)=p-1}=o(x/log x). Computation up to 10^7 (35.4% with f(p)=p-1) contradicts it, so the first question is likely true and the stated belief likely false.
- Random-model heuristic (my own, not from a source): if the values n! mod p behave like random residues, f(p)/p is roughly Exp(1)-distributed with a positive-density event {f(p)=p-1}. That would make the second question (f(p)/p→0 for almost all p) false.

## failed approaches
- No known method shows that n! hits -1 early, or that it avoids -1 for all n<p-1. Equidistribution of n! mod p is not available. Known results only give sparse sets of primes, via constructing primes dividing n!+1 for small n.
- Yu's constructions use separated or reflected indices and mass bounds. They reach only about log Y primes up to Y, and the p/12 threshold is far from the o(p) needed. Moving from log Y to a density-1 set would need a new idea.
- The distribution of n! mod p is tied to hard problems on short exponential or character sums of factorials. Square-root cancellation is unproven.

## tractability
1

## attack
1) Search for primes with f(p)=p-1 using the reflection identity. f(p)=p-1 iff k! ≢ (-1)^k... precisely, no n<p-1 has n!≡-1. This is a covering/avoidance condition. Test whether small structural families of primes, such as p≡ specific residues, class number or quadratic-residue conditions, force f(p)=p-1. For example, at p≡3 mod 4, ((p-1)/2)! ≡ ±1 is determined by the class number h(-p). If an infinite family of p with explicit constraints rules out all n!≡-1, that answers part 1. The obstacle is that the constraint covers only one n, not all n<p-1. 2) Disprove the second question rigorously: for a positive proportion of primes, f(p) ≥ cp. This needs a second-moment or sieve argument on #{n<cp: n!≡-1}. Unconventional idea: use the Dirichlet-style or Chebotarev identity on the Galois group of x!+1, or view the sequence n! mod p as a walk and use large-sieve inequalities over p (average over p for fixed n, rather than over n for fixed p). Averaging over primes p~Y of #{n≤cp: p | n!+1} needs only that n!+1 has few prime factors in [Y,2Y]. The obstacle is that n!+1 is huge and its factorization is unknown, so one can only use the weak bound ω(n!+1) ≤ log(n!)/log Y ~ n, which is exactly the trivial bound. 3) Compute heavily as a pilot and look for a cleaner density. Extend Yu's data past 10^7 to 10^9 with a fast factorial-mod-p algorithm (Bostan–Gaudry–Schost O(√p log p), or just blocked products). Fit the density of {f(p)=p-1} and the distribution of f(p)/p against the predicted model. Evidence that the limit is e^{-1/2} or e^{-1} would at least settle the form of a conjecture and would show the 'almost all' claim is false. This would be heuristic, not a proof."
