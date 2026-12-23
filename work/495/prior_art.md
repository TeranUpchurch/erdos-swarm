# Prior art for Erdős Problem 495

## verdict
open

## evidence
- The statement is the classical Littlewood conjecture, for all real α and β. Wikipedia calls it unresolved and reports no claimed proof: https://en.wikipedia.org/wiki/Littlewood_conjecture
- Ledger lead arXiv:2608.20028 is partial: it confirms the conjecture only for a restricted class of pairs (abstract page read).
- The Matala-aho, Törmä and Vapa lead is a universal numerical upper bound (secondary account: inf q‖qα‖‖qβ‖ < 1/26). Even if correct, a positive bound does not give liminf = 0. I did not read the paper.
- arXiv:2612.03970 (Alsalem, Dec 2026, 'Inverse and Strong Littlewood Conjectures') concerns L^1 norms of exponential sums, not this problem.
- arXiv:2612.15829 (Moshchevitin, Dec 2026) disproves an inhomogeneous version with nonzero shifts. It does not settle the homogeneous case.
- lefttosolve2/open-math-agents PR 20905 describes itself as a reduction, not a solution. PR 286367 is a batch of Lean reduction and sub-proof files, and its page makes no claim of a full proof of #495.
- The vibemathing repo describes itself as candidate-only research on an open problem and claims no result on its main page.
- Web and arXiv searches for 2025-2026 claimed proofs of the classical conjecture found none.

## not checked
- The contents of the Lean files in the lefttosolve2 PRs (20905, 140494, 186436, 186792, 286367). I read only the pages for 20905 and 286367.
- The formal-conjectures PRs and issue (1499, 2930, 756) and TheJustinSunPrize PR 3141 were not opened. By their titles they are statement formalization, a known-result variant and a Lean registration.
- The DOI paper by Matala-aho, Törmä and Vapa; the 1/26 figure comes only from the status.json secondary account.
- The result-library and research folders of the vibemathing repo.
- MathSciNet, zbMATH and a systematic arXiv math.NT listing for recent weeks.
- erdosproblems.com, deliberately not opened.
- status.json lists no failed_sources, so nothing needed retrying.

## known results
- Trivial cases: the conjecture holds if α or β is not badly approximable, or if 1, α, β are linearly dependent over Q.
- Cassels and Swinnerton-Dyer (1955): holds when 1, α, β span a cubic number field (the totally real case is the nontrivial one).
- Gallagher (1962): for almost every pair, a stronger statement with an extra (log n)^2 factor holds.
- Pollington and Velani (2000): for each badly approximable α there is a full-dimension set of badly approximable β satisfying a logarithmically strengthened form.
- Einsiedler, Katok and Lindenstrauss (2006): the set of exceptional pairs has Hausdorff dimension zero.
- Shapira: an inhomogeneous strengthening for pairs from totally real cubic fields, and for almost every pair.
- Badziahin (2013, from memory): the set of pairs where liminf n log n loglog n ‖nα‖‖nβ‖ > 0 has full dimension in suitable fibres, which limits how much the conjecture can be strengthened.
- Universal numerical upper bounds on inf q‖qα‖‖qβ‖: Badziahin (Experimental Mathematics 2016; search summary gives 1/19) and a 2026 improvement by Matala-aho, Törmä and Vapa.
- Recent variants: the uniform Littlewood conjecture is reported false (Schleischitz 2026; arXiv:2608.25059). Function-field p(t)-adic analogues have counterexamples. These do not decide the real case.

## failed approaches
- Homogeneous dynamics (orbit closures of the diagonal action on SL3(R)/SL3(Z)): measure classification needs positive entropy, so it gives only a dimension-zero exceptional set and cannot exclude individual pairs.
- Metric and Diophantine methods (Gallagher, Pollington-Velani, Khintchine-type fibre results) give almost-all or full-dimension statements, not all pairs.
- Algebraic unit methods (Cassels and Swinnerton-Dyer) rely on the cubic field structure and do not extend to general pairs.
- Computation can only bound the infimum from above for all pairs. It cannot prove liminf = 0.
- Continued-fraction criteria for simultaneous approximation (e.g. arXiv:2608.20028) cover only specially structured pairs.

## tractability
1

## attack
Not worth attempting as a full problem: it is the Littlewood conjecture, a famous barrier with no new idea found in this review. The main line is to rule out a bounded diagonal orbit of the lattice attached to (α, β). The obstacle is the zero-entropy case, which the Einsiedler-Katok-Lindenstrauss measure classification does not reach. A realistic target would be a small side result, such as an explicit new family of pairs or a sharper computer-verified universal constant. Neither would answer the question.
