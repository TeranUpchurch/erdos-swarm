# Prior art for Erdős Problem 614

## verdict
open

## evidence
- No lead I checked determines f(n,k) for all n and k. This is a 'determine' problem, so only a description of f over the whole (n,k) range would answer it.
- Erdős Ledger (https://erdosledger.com/problems/614), fetched today: every claim and report is partial or gives no statement on the page, and the page says the full question remains open. The newest entry is dated 2026-12-18.
- Zenodo 18226865, 'Posable erdosproblems #614 Solution' (author 'T'): I read all 3 pages. It claims only the order f(n,k) = C(n,2) − Θ(n^{1+2/ℓ}), not exact values. The proof assumes dense high-girth graphs of the matching order, which is not known in general (even-girth problem). The odd-k exponent also conflicts with Shmalo's claimed n^{1+3/k}. It is not an answer.
- lefttosolve2/open-math-agents PR 285936 claims 'an exact formula for all n and k'. As summarised by the fetch tool, the formula outside a closed range is an inclusion-exclusion sum over subfamilies of patterns. A reviewer there called it brute-force enumeration in disguise, with k=2 still the open C4 Turán problem. The PR was closed and reopened and is not merged. I judge it a restatement of the definition, not a determination. The source diff was not read.
- Koch (Zenodo 25134963): an exact algorithm only for k+2 ≥ 65,536 and n ≤ (k+2)²/256, plus a formula for very large n relative to k. The record says 'The general exact problem remains open'.
- Shmalo (Zenodo 25072443): orders of growth for fixed k, only up to the even-girth problem, plus some asymptotics. Yi Yu (Zenodo 24732919): large k with k+2 ≤ n ≤ 2k+1, and says the full problem is open. tunaovul: k+2 ≤ n ≤ 2k+1 and computed values. All unrefereed.
- Ma and Tang's reduction, f(n,k) = C(n,2) − ex(n, F_k), where F_k is the graphs on k+2 vertices with minimum degree at least 2, reformulates the problem but does not evaluate it for k ≥ 3. For k=2 it equals C(n,2) − ex(n,C4), which is not known exactly for general n.
- A complete exact answer would therefore give ex(n,C4) for all n.

## known results
- Dictionary to the classical literature: f(n,k) = q(k, 2, n−k−2) in the notation of Pikhurko and Thomason, 'Disjoint subgraphs of large maximum degree', Discrete Math. 248 (2002) 125–141 (read directly; https://opikhurko.warwick.ac.uk/E/PikhurkoThomason02dm.pdf). The translation is mine. Below, l = n−k−2 and B = (l+1)k + C(l+1,2) = (n−k−1)(n+k−2)/2.
- Erdős, Reid, Schelp and Staton, Discrete Math. 158 (1996) 283–286, as quoted by Pikhurko and Thomason: f = B if k ≥ max(2l, C(l+2,2)).
- Pikhurko–Thomason Theorem 14: f = B if k ≥ (5/2)l + (4+l)/6, that is l ≤ (3k−2)/8.
- Pikhurko–Thomason Theorem 13: f ≠ B if k < l, that is n ≥ 2k+3.
- Pikhurko–Thomason Theorems 9 and 10: f = (1+o(1))(l+1)k(1 + l/(2k+4)) when l = o(k²/log k). So the first-order asymptotics are already known in a wide near-diagonal range.
- k=1: f = C(n,2) − floor(n²/4) (Mantel). k=2, n ≥ 4: f = C(n,2) − ex(n,C4), so Füredi's exact C4 values carry over.
- Claimed, unreviewed: f = B for all k+2 ≤ n ≤ 2k, and f(2k+1,k) = (3k²−k)/2 − 1 for k ≥ 2 (tunaovul; Yu for large k; the Ivaj1/erdos-614-lean repo title claims n ≤ 2k+1 in Lean, which I did not open).
- Claimed, unreviewed (Shmalo): C(n,2) − f(n,k) has order n^{1+3/k} for odd k, so f is not monotone in k; f(n,3) = n²/2 − (1/2+o(1))n^{3/2}; f(n,5) = n²/2 − (2^{-3/2}+o(1))n^{3/2}; C(n,2) − f(n,4) ≤ (1/2+o(1))n^{4/3}.
- Claimed (tunaovul): computed values slightly beyond n = 2k+1 and thresholds for the saving B − f = j, for j up to 10, several only for large k.

## failed approaches
- The ERSS join construction K_{l+1} + independent set does not extend past about n = 2k+1. Pikhurko–Thomason disproved the ERSS conjecture that B is exact whenever k ≥ j+l.
- High-girth graphs plus even-cycle upper bounds (the 'T' note) give at best an order of magnitude, and depend on the open even-girth problem.
- A forbidden-family or inclusion-exclusion 'formula' (Turán reduction, PR 285936) is exact but cannot be evaluated; it restates the extremal problem.
- Exhaustive solvers stall: tunaovul reports running out of memory or time near n ≈ 2(k+2) for k+2 ≥ 11, with certified values only to about n = 2k+5 up to 2k+12.
- tunaovul's induction splitting a counterexample into two pieces proves the band and n=2k+1 for k ≤ 13, but at the boundary the best compatible pair is always one edge short, so it needs a separate tight case analysis.

## not checked
- The arXiv lead from status.json: two arXiv API queries returned zero results with narrow search strings and an author-page fetch showed nothing relevant. This is not a thorough arXiv search.
- The full PDFs of Koch (both preprints), Shmalo, Yu, Omar and the Ma–Tang note. I relied on record descriptions, READMEs and ledger summaries produced by the fetch tool.
- The Lean files in Ivaj1/erdos-614-lean, the source of PR 285936, and the vibemathing repo.
- Preprints by Caleshu and Henriksson that tunaovul's write-up mentions: one search did not locate them.
- The original ERSS 1996 paper (quoted second-hand through Pikhurko–Thomason).
- erdosproblems.com, deliberately not opened.
- The correctness of any unrefereed claim.

## tractability
1

## attack
A full solution is out of reach: it contains ex(n,C4) exactly (k=2) and, for some larger k, the orders of even-cycle-type Turán numbers. The score is for the full problem. Only partial results are realistic, and the area is crowded with very recent AI-assisted preprints, so check novelty first.

1. Near-diagonal thresholds. Write n = k+1+q. In the complement, find where the saving B − f first reaches j. This reduces to how small a subgraph of minimum degree 2 can be forced in a sparse graph with a given excess (a girth-versus-excess problem on cubic kernels). Target a general theorem for Q_j(k), or the asymptotics of the saving when q = ck with c > 1. Obstacles: the set must have exactly k+2 vertices, so smaller cores need padding; the extremal kernels become cage-like and unknown as j grows; tunaovul already claims j ≤ 10 in places.

2. Fixed small k (3 or 4) with large n. Use SAT or orderly generation to get exact values of ex(n, F_k), then look for algebraic constructions (polarity graphs with added or deleted edges) that match on infinite sequences of n, for example the missing matching bound for k=4 at general n, or an exact k=3 family. Obstacle: exact Turán numbers for degenerate families need stability plus delicate lower-order counting, and computed n is small.

3. Unconventional: treat the cycle space of the complement as a binary (cographic) code. Subgraphs of minimum degree 2 are unions of cycle supports, so the thresholds become extremal questions about generalized Hamming weights or systoles of codes. Griesmer or linear-programming bounds, or the torus-representation splitting results of Kennard, Wiemeler and Wilking (which tunaovul's README cites for the constants), might give uniform lower bounds for all j. Obstacle: code bounds count edges rather than vertices and are unlikely to be tight beyond small j.
