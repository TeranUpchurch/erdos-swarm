# Prior art for Erdős Problem 1192

## verdict
open

## evidence
- The statement asks for every r ≥ 2 with bound O(x). I found no source claiming this for any r ≥ 3. Only r = 2 is settled (Ruzsa 1990, 'A just basis', Monatsh. Math. 109, 145–151).
- Erdős Ledger (https://erdosledger.com/problems/1192) shows the problem as open and lists no full-solution claim.
- google-deepmind/formal-conjectures 1192.lean tags the main theorem erdos_1192 'research open'. Only the Rényi variant (density, without the basis condition) and the Ruzsa r = 2 variant are tagged solved.
- Closest result: A. MacKenzie, Zenodo 10.5281/zenodo.24896112, v2.0 dated 2026-12-21. For every r ≥ 2 it claims a basis with second moment O_r(x log log 10x). This is weaker than O(x), is an unreviewed preprint, and states that the question for r ≥ 3 is not resolved (https://github.com/xyzzyy/erdos-1192).
- The osvo, llopez-s, jaredwilder and solved-conjectures (signed covering) leads each describe themselves as partial or restricted, with the general problem unresolved.
- The Erdős Problem a Day report (https://www.erdosproblemaday.com/report/1192) is marked PARTIAL.
- The lefttosolve2/open-math-agents PR titled R2 (#139461) is described as a reduction, not a proof. PR #261305 has no description. The R1/R2 names suggest sub-lemmas, but I did not read their diffs.
- Caution on timing: MacKenzie went from x log x (Dec 6) to x log log x (Dec 21), so this is under active work. I saw no formal reservation.

## not checked
- erdosproblems.com, including its comments (excluded by instruction).
- The proofs in MacKenzie's paper and in any of the GitHub repositories. I read only page or README summaries, produced by a small summarising model.
- Ruzsa's original paper and MathSciNet or zbMATH forward citations.
- The Lean code behind the claimed cyclic-group equivalence. I saw it only in the Palomar entry's description.
- The diffs of the lefttosolve2 PRs, including the open and batch ones (#178651, #167669, #276367, #207780, #277112, #322781, #287157). Left to Solve pages were not opened.
- solved-conjectures CONTENTS.md beyond its first 100,000 characters. I read the signed-covering result page directly.
- The plasma-ai claim page (the lead concerns r = 2 only).

## known results
- r = 2: solved by Ruzsa (1990). There is also a Lean 4 proof by C. Cannold using a lift from parabolas over Z/p (Palomar PALOMAR-2026-11-27-000076).
- r ≥ 3, earlier benchmark: Erdős–Tetali, extended by Táfula to ordered representations, gives f_r(n) ≍ log n, so the second moment is about x(log x)^2.
- r ≥ 2: MacKenzie v1 claims O(x log x), and v2 claims O(x log log x), with |A∩[1,x]| = O(x^{1/r}) and distinct summands (unreviewed).
- Necessary condition: any solution must have |A∩[1,x]| of exact order x^{1/r} (elementary counting; see jaredwilder's repo).
- Reported equivalence (Palomar entry, Lean, not checked by me): for each r, the problem at order r is equivalent to every cyclic group Z/m having a basis of order r with r-fold energy at most C·m.
- Without the basis condition, the density version (Rényi variant) is marked solved in formal-conjectures.
- Computation: minimum ordered energy of a cyclic 3-basis is reported for all 2 ≤ m ≤ 41, with value 3181 at m = 41. This gives no uniform bound.

## failed approaches
- Random Erdős–Tetali type bases: representation counts of order log n force a logarithmic loss.
- Iterated Vandermonde lifts (MacKenzie): the paper claims a lower bound of order log log N for this construction family, so it cannot reach O(x).
- Strict digit graphs and cyclic prime-power tilings: obstructions are claimed by MacKenzie.
- Boundedly many translates or weighted copies of algebraic curves over finite fields (Bose–Chowla, Singer, moment and twisted cubic curves): the solved-conjectures, osvo and llopez-s repos claim that covering needs about (log q)^{1/r} copies, which costs energy (log q)^2 times the target. These results apply only to those families.
- Block gluing: Cauchy–Schwarz on the mixed correlations needs a D4 bound that the r = 3 hypotheses do not give (Erdős Problem a Day).
- Pilatte's order-3 asymptotic Sidon basis is too dense, with energy about x^{1.1}.
- Geometric spacing of blocks alone is reported to fail (osvo).

## tractability
2

## attack
Start with r = 3 in the cyclic form, after checking the reported equivalence by hand. The target is, for every m, a set B ⊂ Z/m with B+B+B = Z/m and ordered 3-fold energy O(m). One direct, non-iterative idea is a hybrid construction: an algebraic main set that covers a positive proportion with bounded multiplicity, plus a structured, non-random correcting set chosen to hit exactly the leftover targets. Its cross-terms with the main set would have to be controlled in the mixed correlations. The obstacle is that near-complete coverage with no logarithmic loss is needed. Random corrections cost logs, iterated lifting costs a claimed log log, and bounded unions of low-degree algebraic curves reportedly leave a positive proportion uncovered. So the construction must lie outside all three classes, and I know of no specific mechanism that does this. A lower-bound disproof, showing that energy/m must tend to infinity for r = 3, is the other direction, but r = 2 being solvable means it would need a genuinely order-3 obstruction.
