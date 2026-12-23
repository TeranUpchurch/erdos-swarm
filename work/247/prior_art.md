# Prior art for Erdős Problem 247

## verdict
open

## evidence
- Nothing found proves or disproves the exact statement (limsup a_n/n = ∞ implies transcendence). Every full-text lead I could read is partial, a restatement, or explicitly says the problem is open.
- formal-conjectures 247.lean tags the main theorem erdos_247 as 'research open'. Only variants.strong_condition (limsup a_n/n^t = ∞ for all t ≥ 1) is tagged solved: https://raw.githubusercontent.com/google-deepmind/formal-conjectures/main/FormalConjectures/ErdosProblems/247.lean
- Erdős Ledger (record dated 2026-12-21) lists the full question as OPEN and only special cases: https://erdosledger.com/problems/247
- The full statement implies transcendence of Σ2^{-n^3}, since a_n = n^3 has a_n/n → ∞. Murakami and Tachiya (arXiv:2205.15601, 2022) write that they are not aware of the transcendence of Σα^{n^k} for k ≥ 3: https://arxiv.org/abs/2205.15601. I found no later paper settling it.
- 1337isnot1337/solved-conjectures issue #1284 (December 2026) claims partial results only, says the conjecture remains open, and says the reservation was released: https://github.com/1337isnot1337/solved-conjectures/issues/1284
- DavidDiazMerino/erdos-247-square-packets covers constructed families only and says the general question remains open there: https://github.com/DavidDiazMerino/erdos-247-square-packets
- lefttosolve2/open-math-agents PR #20610 (R1) is labelled a reduction, not a proof. Its R1.H1 and R1.H2 are subgoals of an automated decomposition, and PR #312699 only compresses a proof whose statement the page does not show. I saw no evidence that the full theorem has been assembled: https://github.com/lefttosolve2/open-math-agents/pull/20610
- Other repositories (lean4human, vibemathing, grandchallenge/MATH-PROGRAMME #3203) claim no solution.

## not checked
- The exact statements of lefttosolve2 R1, R1.H1 and R1.H2 and the open PRs #181941 and #277125. The PR page for R1 did not show the statement. This automated effort is targeting the problem, so recheck it before publishing anything.
- Palomar entry PALOMAR-2026-12-15-000013: the page did not load. Its scope (strong_condition only) comes from the ledger and the formal-conjectures tag.
- conjectures.io/problems/erdos247-erdos-247 returned HTTP 522, so any submissions or reservations there are unknown.
- arXiv:1708.03093 and arXiv:2609.15590 (Kaneko et al.): the PDFs could not be rendered to text.
- arXiv:2612.30385: only the abstract was seen; it showed nothing about this series.
- The original texts of Erdős 1957, Erdős–Graham 1980 and Bailey–Borwein–Crandall–Pomerance 2004. Their content is taken from secondary summaries.
- erdosproblems.com, including its forum thread (excluded by instruction).
- The lefttosolve.com page, the DavidDiazMerino/erdos-247-lean repository, and the research folders in the vibemathing repository.

## known results
- Erdős 1957 (Indag. Math. 19): if a_n/n^l is unbounded, the sum is not algebraic of degree ≤ l. So limsup a_n/n^t = ∞ for every t gives transcendence. Under the problem's hypothesis alone it gives irrationality only.
- Bailey–Borwein–Crandall–Pomerance 2004: an algebraic irrational of degree D has at least c·N^{1/D} ones among its first N binary digits. So limsup a_n/n^D = ∞ rules out degree D: https://numdam.org/articles/10.5802/jtnb.457/
- Ridout-type criterion: limsup a_{n+1}/a_n > 1 implies transcendence (as described in Waldschmidt, Words and Transcendence, arXiv:0908.4034).
- a_n = n^2: the sum is transcendental via Nesterenko's theorem (Bertrand 1997; Duverney, Nishioka, Nishioka and Shiokawa).
- a_n = n^k with k ≥ 3: transcendence of the single sum is not known as far as Murakami and Tachiya report. Linear independence results exist for some such families (arXiv:2205.15601).
- The variant with the all-powers growth condition has a claimed Lean formalization (Palomar, 2026-12-15).
- Self-reported, unreviewed: constructed sparse families with transcendence or algebraic independence (DavidDiazMerino repository) and refined digit-count constants for small degrees (1337isnot1337 #1284).

## failed approaches
- Digit counting through powers of an algebraic number (BBCP) gives only N^{1/D} ones for degree D. The exponent depends on the degree, so linear-or-faster unboundedness is not enough once D ≥ 2.
- Refining the constants for degrees 2 and 4 (issue #1284) leaves the exponent at 1/D.
- Ridout and Subspace-theorem gap arguments need exponentially large gaps (limsup a_{n+1}/a_n > 1). The hypothesis allows a_{n+1}/a_n → 1, as with n^3.
- Modular and scaling arguments: issue #1284 reports barriers showing that sparsity alone does not force positive digit density and that modular laws alone do not close the gap.
- Reducing to the all-powers case fails: a_n = n^2 satisfies the hypothesis but not the strong condition.
- Nesterenko's modular-function method covers theta-type squares and has no known analogue for cubes or for arbitrary sequences.

## tractability
1

## attack
Do not attempt the full problem. It contains the transcendence of Σ2^{-n^3}, for which I found no known method. The natural line is to show that an algebraic irrational has ones with positive lower density, or at least more than C·N of them infinitely often for every C. That would settle the problem, but it has to beat the N^{1/D} barrier: for D ≥ 3 nothing found forces even a linear number of ones. A realistic smaller target is a structured subclass, such as degree-2 exclusion under limsup a_n/n = ∞ with extra arithmetic or gap structure on a_n. Any such result would be partial, and its novelty would need checking against BBCP, Kaneko's work and the repositories above.
