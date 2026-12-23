# Prior art for Erdős Problem 812

## verdict
open

## evidence
- I found no source that proves or disproves either question for R(n)=R(n,n). This rests on several web searches and reading the leads below, not an exhaustive literature review.
- arXiv:2608.06531 (Tatarevic, abstract page only): R(k+1,s+1) >= R(k,s)+2k+2s for 5<=k<=s, so R(n+1)-R(n) >= 4n. This is linear, so it answers neither question.
- Ledger report on PALOMAR-2026-12-15-000047 (read only as quoted in status.json): the registered result is the older 4n-8 bound, and the report says it answers neither the ratio nor the quadratic question.
- lefttosolve.com pages for parts.i and parts.ii (fetched): both open with no verified solution. Each has a reduction R1 with H1 marked proved and H2 still open.
- GitHub PR lefttosolve2/open-math-agents#290994: the parts.ii file is only a conditional reduction, H1 (even indices) and H2 (odd indices) implying the statement. Neither hypothesis is proved in that file.
- PR #276315 (parts.i) describes itself as a partial two-block alteration reduction and states that the uniform ratio conjecture remains open.
- PR #303165 lists a file for a further sub-step (parts.ii.R1.H2.R1) of the same reduction tree. The PR page does not show the Lean statement or claim a full proof.
- The vibemathing repo page shows no claimed result and is labelled candidate-only and open-problem.
- An OpenAI-attributed note, 'On the ratio of R(k,l) and R(k,l+1)' (read in full), proves the ratio tends to 1 for FIXED k as l grows. It concerns off-diagonal numbers, so it does not settle or contradict the diagonal question. Its proof needs s=ceil(k/2) with k fixed.

## not checked
- erdosproblems.com, including its comment thread (excluded by the rules)
- The Lean sources behind PR #303165 and the other batch PRs (#281157, #292504, #218942, #223403, #322972), and the merged or closed sub-step PRs. I inferred their scope from the titles and the lefttosolve status pages.
- The full text of Tatarevic's paper and the Palomar registry entry itself
- The primary texts of Burr-Erdos-Faudree-Schelp (1989) and Xu-Shao-Radziszowski, and the current Radziszowski dynamic survey
- The formal-conjectures file and PR #10653, and the Justin Sun prize PRs. Their titles and status notes indicate they cover only the linear-bound variant.
- A systematic arXiv listing sweep for the last few weeks. Only search-engine queries were run.
- failed_sources in status.json was empty, so there was nothing to retry

## known results
- Burr-Erdos-Faudree-Schelp: R(k,s+1) >= R(k,s)+2k-3, which gives R(n+1)-R(n) >= 4n-8 on the diagonal (as reported in the Ledger entry)
- Xu-Shao-Radziszowski: an additive improvement of 1 on the BEFS increment (seen only in a search summary)
- Tatarevic 2026 (arXiv:2608.06531, preprint with a stated Lean 4 formalisation): R(n+1)-R(n) >= 4n for n>=5
- Off-diagonal contrast: for fixed k, R(k,l+1)/R(k,l) -> 1 (OpenAI-attributed note; unreviewed as far as I know)
- Logical relation: the ratio bound would imply the n^2 difference bound, because R(n) grows exponentially. The second question is therefore the weaker one.

## failed approaches
- Explicit gluing and extension constructions (BEFS, Xu-Shao-Radziszowski, Tatarevic) have so far given only increments linear in n
- Two-block alteration (PR #276315): it works only when some pair of graphs has a small weighted homogeneous-pair sum W. The case where every pair has high weight is unresolved.
- Parity and case-splitting reductions in the lefttosolve tree leave the substantive hypothesis H2 open, with repeated 'too hard' handbacks
- Exponential bounds on R(n) control only average growth over many steps, not each consecutive step (my own remark, not from a source)
- The dependent random choice argument for off-diagonal ratios relies on fixed k and does not transfer to the diagonal. It also gives an upper bound on the ratio, the opposite direction.

## tractability
1

## attack
Aim first at the weaker difference question, and at any superlinear bound R(n+1)-R(n) >= omega(n)*n before n^2. Take a near-extremal Ramsey(n,n) graph and add many vertices at once by a random or blow-up style extension that creates no homogeneous (n+1)-set, using local alteration as in the two-block construction. The obstacle is that nothing is known about the structure of extremal graphs, in particular how many homogeneous (n-1)- and n-sets they contain or how those overlap. Each new vertex must avoid completing any of them, and current gluing methods therefore gain only O(n) vertices. The ratio question would need a constant-factor extension at every large n, and I see no idea that does this.
