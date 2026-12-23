# Prior art for Erdős Problem 340

## verdict
open

## evidence
- I found no proof or disproof of |A ∩ [1,N]| ≫ N^{1/2−ε}, claimed or otherwise, and no determination of the order of growth. This rests on the leads I read and several web searches.
- google-deepmind/formal-conjectures 340.lean tags the main statement `erdos_340` and `variants.isTheta` as `research open`. The solved items are side facts: the trivial N^{1/3} bound and 22 ∈ A−A. https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/340.lean
- lefttosolve2/open-math-agents PR 114202 (`R1`) is a conditional reduction, H1 → H2 → main. PR 173723 proves only H1, the analytic bridge. H2, the integer bound n^j ≤ C·c(n)^{2j+2}, is the whole difficulty, and I saw no proof of it. https://github.com/lefttosolve2/open-math-agents/pull/114202
- The Nelson manuscript (a_n ≤ (331/2000)n³) only improves the constant and says the growth exponent remains open. https://zenodo.org/records/25312753
- rprboson/Erdos340 claims limsup a_n/n³ ≤ 1/6 − 1/12,000,000, a constant improvement only. https://github.com/rprboson/Erdos340
- Yi Yu's AI-assisted preprint claims F(t)/(6t)^{1/3} ≥ 1.0145 on certain scales and states that Problem 340 remains open. The exponent stays 1/3. https://zenodo.org/records/24802041
- The royallight1999-jpg gist is finite computation and heuristics about the density of A−A. It does not settle the growth question. https://gist.github.com/royallight1999-jpg/3fcee547c88a0b7af24e5dc52bcc0ccd
- TheJustinSunPrize/awards issue 5803 asks which statement of #340 counts as a solution. Its author says they 'may submit' a solution. It is not a claim or a reservation on the full problem. https://github.com/TheJustinSunPrize/awards/issues/5803
- The vibemathing repo is labelled candidate-only and makes no solution claim.

## not checked
- erdosproblems.com, including its comment thread, was not opened (excluded by rule). Any reservation or claim posted only there would be missed.
- conjectures.io/problems/erdos340-erdos-340 returned HTTP 522.
- The Palomar entry and the Govindest/erdos-340-cubic-bound repo were not opened. Going by the ledger titles, they concern the cubic constant only.
- Yi Yu's other two Zenodo records (24802039, 24720993) were not opened. Their titles indicate constant or window improvements.
- I did not read most of the open-math-agents batch PRs or PRs about side variants (isTheta, sub_hasPosDensity, R1.H2.*), or formal-conjectures PR 8644 and issues 5606 and 8595.
- No Lean code or proof in any source was compiled or verified.
- The arXiv API query for 'Mian-Chowla' or 'greedy Sidon' returned only one 2014 paper in the tool's summary, so it may be incomplete. I did not search MathSciNet, zbMATH or social media.

## known results
- Trivial greedy bound: each new term avoids O(n³) forbidden values, so a_n ≪ n³ and |A∩[1,N]| ≫ N^{1/3}. This is still the best known exponent.
- Sidon counting alone gives a_n ≥ (1/2 + o(1))n², so |A∩[1,N]| ≪ N^{1/2}. I found no better exponent in either direction for the greedy sequence.
- Constant-factor claims, all unreviewed: a_n ≤ (331/2000)n³ (Nelson); limsup 6a_n/n³ < 1 − 0.000164 (Ramanan, from the ledger report only); weaker improvement by rprboson; window and logarithmic-density improvements by Yi Yu.
- OEIS A005282 quotes a conjecture by Thomas Ordowski that a(n) ~ n³/log² n. If true, the counting function would be about N^{1/3} up to logarithms and the N^{1/2−ε} statement would be false. https://oeis.org/A005282
- Computations: 100,000 terms are listed on OEIS (Reichert). The gist reports a local growth exponent of a_n near 2.89 at n = 10^5, well above the 2 + o(1) the conjecture needs. This is finite data and proves nothing.
- Other, non-greedy constructions beat exponent 1/3: Ruzsa gives an infinite Sidon set with counting function N^{√2−1+o(1)}. This says nothing about the greedy sequence.

## failed approaches
- Forbidden-value counting (the greedy argument) gives only n³. The refinements found (coverage arguments, exact certificates, window estimates) change the constant, not the exponent. The rprboson manuscript reports a barrier near κ ≈ 0.133 for coverage-only arguments and says o(n³) would require controlling collisions among forbidden values.
- Formal reduction pipelines restate the problem as the integer inequality n^j ≤ C·c(n)^{2j+2}, which is equivalent in difficulty and unproved.
- For A−A density, the gist reports a construction showing that counting bounds alone cannot force density zero. Any argument needs the greedy structure.

## tractability
1

## attack
The most concrete line is to show that the forbidden set {a+b−c : a,b,c ∈ A_n} has many repeats, so that it covers far fewer than about n³ integers and a_{n+1} = o(n³). This would need lower bounds on the additive energy of the triple representations, or equidistribution information about the greedy prefix. The obstacle is that no structural property of the greedy sequence beyond minimality is known. Even this would give only o(n³), far from the a_n ≤ n^{2+o(1)} the conjecture requires. Numerical data suggest the conjecture may be false, but disproving it needs a_n ≫ n^{2+δ}, and nothing beyond the trivial n² is known. A realistic target is a further constant improvement or a logarithmic saving, neither of which answers the problem.
