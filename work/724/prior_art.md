# Prior art for Erdős Problem 724

## verdict
open

## evidence
- I found no source that proves, disproves or claims f(n) ≫ n^{1/2} unconditionally or conditionally.
- Korsky, hexagon:2612.00072v1 (abstract page, 1 Dec 2026): assumes GRH and claims only f(n) ≫ n^{1/5}/(log n)^4 for large n. It is not peer reviewed and is labelled primarily AI-generated. Even if correct it falls short of exponent 1/2. https://hexagonmath.org/abs/2612.00072v1
- The status.json ledger note says the same paper claims about n^{1/4} outside an exceptional set of odd orders. That would not give a bound for every n, and it is also below 1/2.
- Rosin, arXiv:2611.16299 (12 Nov 2026): improved bounds at 33 orders between 22 and 494, with no asymptotic claim. https://arxiv.org/abs/2611.16299
- The Left to Solve page lists the main problem as open with no verified solution. Its R1 reduction has one sub-goal (R1.H2) still open. https://lefttosolve.com/p/Erdos724.erdos_724
- The PR 83929 diff is conditional: main is H1 → H2 → erdos_724, proved by function application. H2, the existence of at least about √n/C orthogonal squares for every large n, is assumed and is essentially the whole problem. https://github.com/lefttosolve2/open-math-agents/pull/83929
- The solved 'variants' leads (Wilson, Beth, Chowla-Erdős-Straus, Bose-Parker-Shrikhande, Euler) are weaker historical statements, not the n^{1/2} bound.
- The lean4human repository (16 Dec 2026), despite its title, only registers the square-root statement as an undecided Lean target. https://github.com/lean4human/L4H-20261216-064035-E267-SquareRootLowerBoundForMutuallyOrthogonalLatinSquares
- The vibemathing repository is a candidate-only research harness with no result and no closure claim. https://github.com/vibemathing/problem-um-ep-724-erd-s-problem-724-b05a9c93

## not checked
- erdosproblems.com, including its comments and any reservations (excluded by robots.txt).
- The body of Korsky's PDF: it could not be rendered here, so only the abstract page and the ledger summaries were used.
- The Lean diffs of the other Left to Solve PRs, including the batch PRs, R1.H1 and R1.H2.R1, and formal-conjectures PR 9511. Their titles and the problem page suggest sub-goals or weaker variants.
- The original papers of Chowla-Erdős-Straus, Wilson (1974) and Beth (1983); their bounds are taken from secondary sources.
- MathSciNet, zbMATH and forward citations of Beth (1983). The web searches were few, so an obscure improvement to the exponent could be missed.

## known results
- f(n) ≤ n−1, with equality when n is a prime power (classical).
- MacNeish: f(mn) ≥ min(f(m), f(n)), so f(n) is at least the smallest prime-power factor of n, minus 1 (classical).
- Bose, Shrikhande and Parker (1960): f(n) ≥ 2 for all n ≥ 7.
- Chowla, Erdős and Straus (1960): f(n) → ∞ with a power-saving lower bound (exponent 1/91, quoted from memory).
- Wilson (1974): f(n) ≫ n^{1/17}.
- Beth (1983): f(n) ≥ n^{1/14.8} for large n. This is the best unconditional exponent I found.
- Unreviewed, GRH-conditional claim (Korsky 2026): f(n) ≫ n^{1/5}/(log n)^4.

## failed approaches
- Wilson-type recursive constructions combined with number sieves (Wilson, then Beth) have stalled at exponent about 1/14.8 unconditionally. Korsky's claim suggests that even GRH only reaches 1/5 by this kind of route.
- MacNeish products alone give nothing useful when n has a small prime-power factor, for example n ≡ 2 (mod 4).
- Finite computer and difference-matrix constructions (Rosin; Abel et al.) improve individual orders but give no asymptotic information.
- The Left to Solve R1 reduction only restates the problem as a sub-goal that remains open.

## tractability
1

## attack
The only line I can suggest is a new recursive or algebraic construction that does not need several auxiliary orders to be simultaneously prime-power-like. The obstacle below is my own heuristic, not a published theorem. Wilson's inequality f(mt+u) ≥ min{f(m), f(m+1), f(t)−1, f(u)}, with 0 < u ≤ t, needs m, t ≫ √n to give c√n, which forces m, t ≪ √n. If f(m) and f(m+1) are certified only by prime-power factorisations, both m and m+1 must then be essentially prime powers (up to constant-size losses depending on c). That is far too sparse to cover every large n. So tuning the sieve cannot plausibly reach 1/2. A new construction would have to give about √n squares directly for awkward orders such as n ≡ 2 (mod 4), and I know of no candidate. A realistic smaller target is to verify Korsky's conditional n^{1/5} argument or improve the unconditional exponent; neither settles the problem.
