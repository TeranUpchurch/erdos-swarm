# Prior art for Erdős Problem 359

## verdict
open

## evidence
- I found no paper, preprint or public claim that proves a_k/k -> infinity or a_k = o(k^(1+c)) for the n = 1 sequence, or that settles the density for general n.
- google-deepmind/formal-conjectures, FormalConjectures/ErdosProblems/359.lean (fetched today): parts.i (a_k/k -> infinity), parts.ii (a_k/k^(1+c) -> 0) and the asymptotic variant are tagged `research open`, with `sorry` and no formal_proof link. Only the test lemma on the first terms is proved. https://raw.githubusercontent.com/google-deepmind/formal-conjectures/main/FormalConjectures/ErdosProblems/359.lean
- teorth/erdosproblems wiki page on AI contributions: no entry for #359. https://github.com/teorth/erdosproblems/wiki/AI-contributions-to-Erd%C5%91s-problems
- lefttosolve2/open-math-agents PRs: #333453 is a step inside a decomposition of parts.ii that applies a lemma from the reduction file, not a proof of the theorem. The page for #278726 (parts.i) shows only a reduction-directory file name. Neither page shows the Lean statement. The low_values item covers only the first terms. PR titles and paths suggest the rest are also sub-steps, but I did not read them.
- lean4human repos for zero density and for a_k/k^(1+c) -> 0 (dated 2026-12-14 in their names): the pages show only the problem statements, no proof. https://github.com/lean4human/L4H-20261214-034020-27B6-MacMahonGreedySequenceStartingAtOneHasZeroDensity
- vibemathing/problem-um-ep-359 repo: workflow scaffolding, no results. neelsomani/gpt-erdos candidate_solution.md for 359: restates Porubsky's partial bounds and says the main questions are still open.
- arXiv 2603.09939 (Hofstadter consecutive-sum sequence) concerns the different sequence A005243, built from sums rather than avoiding them, and does not address this one.
- OEIS A002048 records Andrews' asymptotic only as a conjecture and lists no resolution.
- formal-conjectures 839.lean: even limsup a_n/n = infinity for a general consecutive-sum-free sequence is tagged open. https://raw.githubusercontent.com/google-deepmind/formal-conjectures/main/FormalConjectures/ErdosProblems/839.lean

## not checked
- The primary text of Porubsky, Nieuw Arch. Wisk. (3) 25 (1977), 403-408, and of Andrews, Amer. Math. Monthly 82 (1975), 922-923. Porubsky's bounds here rest on the ledger lead and secondary summaries.
- erdosproblems.com, including the #359 forum thread, was deliberately not opened. A search summary quoted from that thread, but I did not fetch it, so any recent comment or reservation there is unchecked.
- zbMATH returned HTTP 502. A DataCite retry with a narrow query returned 0 records, which is not a full replay of the failed automated check.
- MathSciNet and Guy, Unsolved Problems E30, were not consulted.
- The Lean source files and the large batch PRs in open-math-agents were not read individually. The lefttosolve.com page was not opened.
- The later improvement on Freud's density construction (search result citing a SIAM note) was seen only as a search summary. It concerns #839, not the greedy sequence.

## known results
- MacMahon 1923 introduced the sequence (OEIS A002048; partial sums A002049; 10000 terms in the OEIS b-file).
- Andrews 1975 conjectured a_k ~ k log k / log log k. Unproved.
- Porubsky 1977 (as reported secondhand): for every eps > 0, infinitely many k have a_k < (log k)^eps * k log k / log log k. Hence liminf a_k/k^(1+c) = 0 for every c > 0, but not the full limit.
- Porubsky 1977 (as reported secondhand): limsup A(x)/pi(x) >= 1/log 2, where A(x) counts terms up to x. This is a lower bound on the count and does not give density zero.
- Elementary (my observation, not from a source): the first k terms have only k(k+1)/2 consecutive blocks, so a_(k+1) <= k(k+1)/2 + 1. So parts.ii is trivial for c > 1. I found no all-k bound that improves this, not even a_k = o(k^2).
- Related, #839: non-greedy consecutive-sum-free sequences can have positive upper density (Freud's construction, 19/36). So a proof of density zero must use the greedy property, i.e. that every non-term is a consecutive sum.

## failed approaches
- Plain counting of consecutive blocks gives only a_k = O(k^2), or along a subsequence the Porubsky-type liminf bounds. It does not control every k.
- Arguments using only 'no term is a consecutive sum' cannot give a_k/k -> infinity, because of the positive upper density constructions. Even the limsup version is open in that generality (#839).
- The public AI and Lean efforts found so far have produced small-value checks and conditional sub-steps, with no visible progress on the asymptotic questions. I know of no documented serious human attack since the 1970s.

## tractability
2

## attack
Realistic first targets are partial: a_k = o(k^2), then a_k = O(k^(2-delta)).

1. **Block counting plus greedy structure.** Let P be the partial sums. Then a_(k+1) is the least positive integer missing from P-P (differences of earlier partial sums), and P has strictly increasing gaps. If a_(k+1) >= c*k^2, counting blocks by starting index forces a positive proportion of the earlier a_i to be O(k). This means a dense linear-size stretch followed by a very long covered interval. Try to rule this out by showing that such a stretch makes many blocks collide (same sum), for example with multiplication-table estimates or additive energy bounds for convex sets. Obstacle: difference sets of convex sets can be large and nearly collision-free, and the a_i need not be regular, so the collisions have to come from greediness.

2. **Self-consistency for density.** Suppose the term set A has upper density delta > 0. The block-sum set must then be exactly the complement of A. Show that block sums of a dense increasing sequence, over all lengths, give about log n representations of a typical n, so that they cover almost everything, which contradicts delta > 0. Tools: exponential sums or a dispersion estimate over long blocks, or a density-increment argument on structured stretches. Obstacle: there is no equidistribution of P, and Freud-type residue or interval structure can dodge block sums. The argument must show that greediness destroys that structure. A first test is whether even lower density zero, or limsup a_k/k = infinity, can be proved for the greedy sequence.

3. **Unconventional: adversarial seeds plus computation.** Run the greedy rule from arbitrary finite prefixes and from many starting values n, searching with SAT or beam search for prefixes whose continuation stays linear or develops periodic or residue-class structure. In parallel, compute the n = 1 sequence to 10^7 or more with bitsets and record representation counts, jump sizes and residue bias. A self-sustaining linear seed would refute the general-n density-zero expectation and show that any n = 1 proof must use the initial segment. The data would also test Andrews' constant and suggest which invariant line 1 or 2 should prove. Obstacle: finite computation cannot by itself decide a limit, and a persistent structure would still need an inductive proof that it continues forever.
