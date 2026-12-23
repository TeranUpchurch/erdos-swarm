# Prior art for Erdős Problem 377

## verdict
open

## evidence
- Formal-conjectures 377.lean (fetched): main erdos_377 (∃C ∀n, f(n)≤C) is tagged 'research open'. Only the variants limit.i, limit.ii, ae (Cesàro mean/second moment → γ₀, γ₀², a.e. f(n)→γ₀) and ub (f(n) ≤ c·loglog n, c<1) are tagged solved. All of these are weaker than boundedness.
- Ryota Mori, Zenodo 24242760 (Nov 2026; unreviewed, not formalized): f(n) ≤ 5 log log log n + O(1). The page says it does not address boundedness, and the question 'remains open'.
- Haoyu Chen, Zenodo 23274211 (Oct 2026): density version of EGRS Theorem 4 (proportion of m ≤ n^α dividing C(2n,n)). It says explicitly that #377 is not addressed.
- Javilop/erdos-377-prime-windows (README and paper.tex fetched): partial results. (1) The set {n≤X : f(n)>1.184024400} has size O_ε(X^ε). (2) The sum over log n<p≤n of 1/p tends to γ₀, so liminf f = γ₀. (3) The level sets of f above γ₀+1/(m+1/2) are essentially digit-restricted sets. The README and paper say the counts 'place no absolute bound on individual values of f'. The Lean part covers only the finite covering and carry argument.
- open-math-agents PR #310590 (diff fetched): it proves a conditional Lean reduction, H1 → H2 → target, with constant K1+K2+8. H1 (primes p ≤ 2^((log2 log2 n)^12)) is called 'the genuinely open core'. The reduction is not an answer. I could not read the statements of the other PRs: R1 (#76620) is merged but its page shows no statement, and ub.R1.H2 (#312401) was not opened.
- The lean4human repo L4H-20261214-…NondividingPrimeReciprocalsAreUniformlyBounded: the README restates the question as open and claims no proof. Its name suggests a target of boundedness, but I did not see its Lean files, so its proof status is unknown.
- erdosproblemaday.com/problem/377 (fetched; secondary source): listed open, no prize. It shows an unreviewed AI-assisted report (28 Jul 2026, PARTIAL) with max f(n) over n≤10^8 equal to f(3250)≈1.1792429, and says the open issue reduces to a uniform small-prime/digit-depth condition. Standard searches found no arXiv paper claiming a full answer.

## not checked
- erdosproblems.com, excluded by its robots.txt, including its forum and thread.
- Lean files in the lean4human repo and the 'Palomar' registry entry PALOMAR-2026-12-13-000005. The Palomar entry is said to cover only limit.i, limit.ii and ae. I did not verify its theorem list.
- Statements of the open PRs #112534, #163103 and #312401 in open-math-agents. I did not read the merged PRs' contents beyond #310590.
- The full text of Mori's PDF, Sander's 1992–94 papers, Ford–Konyagin, and the original 1975 EGRS paper (Math. Comp. 29). I relied on page summaries.
- MathSciNet and zbMATH. I ran only a few arXiv searches and none for the last few days. A claim posted in the last week could have been missed.
- The vibemathing repo's research folders, which may hold failed attempts.

## known results
- EGRS 1975 (Math. Comp. 29): Cesàro mean of f(n) tends to γ₀ = Σ_{k≥2} log k/2^k, and the mean square tends to γ₀². The density of n with f(n) near γ₀ is 1. They could not decide boundedness and believed f(n)=o(loglog n).
- Upper bound f(n) ≤ c loglog n with c<1 (the 'ub' variant, Lean-merged), then Mori's f(n) ≤ 5 logloglog n + O(1) (unreviewed).
- Javilop (unreviewed): the exceptional set {f>1.184024400} has size O_ε(X^ε). Primes in (log n, n] contribute γ₀+o(1). The limit points of f include γ₀+1/p for every odd prime p. Only primes p ≤ log n remain uncontrolled pointwise.
- Numerics: max of f(n) for n≤10^8 is f(3250)≈1.1792429, reported on a secondary site, so I treat it as unverified.
- Sander's log-weighted exponential-sum estimates for digit-restricted n, which several of these results rely on. The Zenodo and GitHub results are mostly AI-generated and unreviewed.

## failed approaches
- Exponential-sum and sieve methods (van der Corput, Sander) give power-saving cancellation only for primes in long ranges, roughly p > log n. They give nothing pointwise for every n, and they prove only exceptional-set bounds.
- Small primes p ≤ log n (or ≤ 2^((loglog n)^12)): n has few base-p digits there, and the digit condition 'all digits ≤ (p−1)/2' becomes a simultaneous condition across many bases. Only counting results exist. The 'genuinely open core' H1 of the conditional reduction sits here.
- Mori reaches 5 logloglog n by Kummer, an upper-bound sieve and van der Corput, but the method loses a log-log factor in the number of small primes that can be non-divisors at once.
- Truncating to finitely many primes does not work, because no fixed prime set can be a witness and the unbounded growth would come from ever-larger sets of primes simultaneously failing.

## tractability
2

## attack
["Line 1: Attack the small-prime core directly. A prime p ≤ n fails to divide C(2n,n) iff every base-p digit of n is ≤ (p−1)/2 (Kummer). Boundedness is then a statement about how many reciprocal-weighted primes can have all digits small at once. A large sum needs n to lie in the intersection of digit-restricted sets across many bases. Use the Javilop/Mori dyadic 'half-period' idea in the other direction: show that for primes p in [2^j, 2^(j+1)] the restricted sets are nearly independent (a CRT or Bohr-set argument on n mod p^k), so f(n)−γ₀ has bounded exponential moments, then use a union bound. Obstacle: a pointwise bound for every n needs a deterministic covering lemma, not an average. The current tools give only O(X^ε) exceptions, so closing the gap needs an argument that n with many 'small-digit' primes are structured (e.g. n close to 0 mod many p^k), probably an inductive scale-by-scale argument.", "Line 2: Search for a counterexample or growth. Take f(n) ≥ Σ_{p in P} 1/p for any set P of primes whose digit constraints are simultaneously satisfiable. For P = primes in a window [y, y²], a construction needs n ≡ r_p (mod p^k) with r_p in the small-digit window. This is a lattice problem: n < p^k-th product means solutions exist only if the restricted-digit density multiplies to at least 1/∏p^k. A first-moment calculation will show whether sum over P of 1/p can reach about log 2 per dyadic-ish block at a finite cost. Run a big search with integer programming or lattice reduction (LLL) over n up to about 10^30 using CRT on small primes to see whether f(n) can exceed 1.18. The known maximum 1.1792 at n=3250 suggests the sup may be finite. Obstacle: the rare-event density (the O(X^ε) count) means a counterexample, if one exists, is astronomically large, so a search needs a structured lattice rather than brute force.", "Line 3 (unconventional): Treat it as a game/entropy problem. Define a martingale-like random walk over scales, where the base-p digits of n are chosen top-down, and bound the supremum of f over all paths with a potential function (a Lyapunov argument). The dyadic 'at most 1+2k of 2^k subintervals survive' observation from Javilop looks like a branching process with survival rate (1+2k)/2^k. A deterministic potential argument may prove sup f < ∞ by showing the worst case is a finite-state recursion. The obstacle is that the constraints for different primes live on incommensurable scales, so any potential needs a stable normal form. One could also feed the reduction H1→H2 (PR #310590) to a Lean/SAT-based finite-cutoff search to see whether H1 can be broken with concrete small K."]
