# Prior art for Erdős Problem 17

## verdict
open

## evidence
- formal-conjectures 17.lean (fetched from main) tags erdos_17, 'Are there infinitely many cluster primes?', as `research open`. Only the upper-bound variants (BES, Elsholtz) and the test that 97 is the least non-cluster prime are separate from it.
- lefttosolve.com/p/Erdos17.erdos_17 (fetched) says Open with no verified solution. It shows three reductions, R1 to R3, whose hypotheses are all marked open.
- PR lefttosolve2/open-math-agents#190353 ('proof: Erdos17.erdos_17.R1.H1') was checked through its diff. It is conditional (`H1 → H2 → target`), so it does not prove that hypothesis.
- PR #338894 is a proof of a deeply nested sub-step (R1.H1.R1.H2.R1.H4.R1.H1). The fetched page does not state the lemma's content and claims no resolution of the root problem.
- The status.json leads marked 'solved' or 'merged' for upper_BES and upper_Elsholtz are upper bounds on the counting function. They do not decide whether there are infinitely many cluster primes.
- The Ledger lead of 2026-08-06 is a Lean submission that failed verification.
- Wikipedia 'Cluster prime' (fetched) says infinitude is unknown. My web searches and an arXiv API query for "cluster primes" found no claimed proof or disproof; the API query returned only one unrelated astronomy paper.
- The GitHub repo vibemathing/problem-um-ep-17-... describes itself as candidate-only research. Its landing page shows no claimed result, though I did not inspect its folders.

## not checked
- erdosproblems.com, including its comment thread, was not opened (excluded by robots.txt).
- Full texts of Blecksmith–Erdős–Selfridge (1999) and Elsholtz (2003) were not read. The bounds come from the Ledger report and formal-conjectures docstrings.
- The contents of the vibemathing repo's research and result-library folders.
- Most lefttosolve2 batch PRs and the R1–R3 reduction files were not opened one by one. I relied on the lefttosolve problem page, which shows no verified solution.
- The arXiv listing search page returned 404; only the export API query on the exact phrase succeeded. Papers using other wording could be missed.
- Guy's Unsolved Problems entry and MathSciNet/zbMATH citation chains of the two cluster-prime papers.

## known results
- Blecksmith, Erdős and Selfridge (1999): the number of cluster primes up to x is O_A(x/(log x)^A) for every A>0, so the sum of their reciprocals converges. The Ledger also reports 1,061,375,739 cluster primes up to 10^13.
- Elsholtz (2003, doi 10.4064/aa109-3-6): the count is O(x exp(−c(log log x)^2)) for every c<1/8. The Ledger says the main theorem states c=1/60 and the 1/8−ε refinement is only sketched, with details in the habilitation thesis.
- All odd primes up to 89 are cluster primes; 97 is the first that is not.
- A cluster prime has a preceding prime gap of at most 6.
- No infinitude result, conditional or unconditional, turned up in my searches.

## failed approaches
- A Lean submission reported by the Ledger (2026-08-06) failed verification.
- The automated reductions on lefttosolve (R1–R3) end in open hypotheses. R1.H1 is essentially 'every even number 2i is a difference of two primes', which is itself a famous open problem. Several agents handed the problem back, mostly as 'too hard'.
- The existing theoretical work gives only upper bounds (sparsity), which go in the wrong direction for proving infinitude.

## tractability
1

## attack
There is no realistic line to the full statement. A YES answer implies that every even number n is a difference of two primes: take any cluster prime p ≥ n+3. That is Maillet's conjecture, which to my knowledge is open (from background knowledge, not re-verified here), so any proof must first break that barrier. Sieve results of Maynard–Tao and Pintz type give some differences, or a positive proportion of them, but not every one, and parity obstructs prescribing them all. The condition is also much stronger than Maillet's. It needs roughly log m primes in [p−m, p] at every scale m, and exact coverage of every odd p−n as q + (p−r), with q and r prime.

A NO answer would mean showing that every large prime fails. My own unproved heuristic suggests this is false: the local density requirement costs about exp(−c(log log p)^2), consistent with the shape of Elsholtz's bound, which still leaves infinitely many candidates.

The only modest targets are side results: a conditional infinitude theorem under a uniform Hardy–Littlewood k-tuple conjecture with k growing, or a sharper constant in the upper bound. Neither would settle the problem.
