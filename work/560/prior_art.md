# Prior art for Erdős Problem 560

## verdict
open

## evidence
- I found no source that gives R̂(K_{n,n}) exactly or even its order of magnitude. The best bounds I found are (1/60)n²2ⁿ < R̂ < (3/2)n³2ⁿ, a gap of a factor of order n.
- formal-conjectures 560.lean still tags the main theorem erdos_560 as 'research open'. Only the lower_bound and upper_bound variants are tagged solved, and the Palomar entry PALOMAR-2026-12-04-000084 covers only those two classical bounds: https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/560.lean
- FLAG: open GitHub PR lefttosolve2/open-math-agents#260815 (2026-12-11) contains a Lean file that answers the formal `answer(sorry)` statement. Its answer is `compute n`, a finite search over certificates that it proves equal to the size Ramsey number. This is not a closed form or an asymptotic, and the file reportedly says it does not settle the asymptotic conjecture. I judge it a formalization loophole, not a mathematical answer: https://raw.githubusercontent.com/asieke/open-math-agents/oma/batch-20261211-235258-06d3/proofs/Erdos560.erdos_560.lean
- Yi Yu, Zenodo 24722927 (2026-12-01; AI-written and AI-reviewed, no human review): claims the exact value (2n−1)((n−1)·C(2n,n)+1) for n≥5, only for hosts in two restricted classes, and states that the unrestricted problem remains open: https://zenodo.org/records/24722927
- Yi Yu, Zenodo 24701791: the same value for hosts with vertex cover at most 2n only, again saying the general problem is open: https://zenodo.org/records/24701791
- My own observation: that restricted value grows like n^{3/2}·4ⁿ, far above the general upper bound (3/2)n³2ⁿ. The restricted classes therefore exclude the near-optimal hosts, and these preprints say essentially nothing about R̂(K_{n,n}).
- The vibemathing repo for #560 describes candidate-stage research only and claims no result: https://github.com/vibemathing/problem-um-ep-560-erd-s-problem-560-81cdb9b8
- Web searches and an arXiv API query for 'size Ramsey' with 'complete bipartite' or 'biclique' turned up no later paper settling the diagonal case. The newest directly relevant arXiv paper returned was Conlon–Fox–Wigderson (2111.05420).

## not checked
- erdosproblems.com, including its comment thread (excluded by robots.txt).
- Zenodo 24706222 (matching outside 2n vertices) was not opened. By its title and the ledger label it is another restricted-host result.
- The PR #260815 diff page did not load. I read the file from the PR author's branch through a summarizing fetch tool, and did not compile it or audit its axioms.
- The other lefttosolve2 PRs listed in status.json were not opened individually. Their titles refer to the bound variants, the Conlon–Fox–Wigderson variant or batches. PR #339263 (2026-12-23) touches sub-steps of that variant and was not inspected.
- The Grand Challenge Labs page on the off-diagonal lower bound was not opened. Per status.json it does not treat the diagonal case.
- The original Erdős–Rousseau, EFRS and Nešetřil–Rödl papers and the published version of Conlon–Fox–Wigderson were not read. Bounds are taken from the arXiv version and the formal-conjectures file.
- MathSciNet, zbMATH and forward-citation databases were not searched.

## known results
- Upper bound: R̂(K_{n,n}) < (3/2)n³2ⁿ (Erdős–Faudree–Rousseau–Schelp 1978; Nešetřil–Rödl 1978). Conlon–Fox–Wigderson Prop. 2.1 gives R̂(K_{s,t}) ≤ 4e·s²t·2^s for s≤t.
- Lower bound: R̂(K_{n,n}) > (1/60)n²2ⁿ for n≥6 (Erdős–Rousseau 1993).
- Conlon–Fox–Wigderson (arXiv 2111.05420): R̂(K_{s,t}) = Ω(s^{2−s/t}·t·2^s) for all s≤t, which gives only n²2ⁿ at s=t. It is tight, Θ(s²t2^s), when t = Ω(s log s).
- Conjecture (same paper): R̂(K_{s,t}) = Θ(s²t2^s) for all s≤t, so R̂(K_{n,n}) = Θ(n³2ⁿ). This is still unproven as far as I found.
- Pikhurko (arXiv math/0101197) gives asymptotics for fixed s as t→∞. It does not apply to the diagonal case.
- Claimed and unreviewed: exact value (2n−1)((n−1)·C(2n,n)+1) within restricted host classes (Yi Yu, Zenodo, 2026).

## failed approaches
- Uniform random colouring (first moment, Erdős–Rousseau type) stalls at order n²2ⁿ.
- The hypergeometric random colouring between vertices and their higher-degree neighbours, with dyadic degree classes (Conlon–Fox–Wigderson), improves the off-diagonal bound by a power of s. The gain s^{1−s/t} disappears at s=t.
- Pikhurko's method needs t very large relative to s and gives no quantitative threshold, so it cannot reach s=t.
- Restricting the host by vertex cover or bounded-degree remainder (Yi Yu preprints) excludes the hosts that achieve the O(n³2ⁿ) bound.

## tractability
1

## attack
Do not aim for an exact formula. The realistic target is the order of magnitude, a lower bound of Ω(n³2ⁿ) or any improvement by ω(1) over n²2ⁿ. One line to try is to prove it first for bipartite hosts whose high-degree side has about n² vertices, the shape of the upper-bound construction. There one would look for a colouring of each low-degree vertex's edges that is negatively correlated across common neighbourhoods (hypergeometric or design-like), then extend to general hosts by dyadic degree decomposition. The obstacle is that the Conlon–Fox–Wigderson gain relies on the asymmetry t ≫ s. At s=t the current analysis gives no saving of the missing factor n, and I know of no new idea that supplies it. This is an assessment of a possible route, not a tested argument.
