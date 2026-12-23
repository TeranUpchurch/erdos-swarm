# Prior art for Erdős Problem 805

## verdict
answered_or_claimed

## evidence
- Judgement call: the explicit question, g(n) = (log n)^3, has a claimed negative answer. The general 'for which g' question is bounded but not exactly characterized. I mark the problem answered_or_claimed so it is not treated as untouched; it is not a complete solution of the first part.
- Balogh, Bucić, Luo and Methuku, 'Upper and lower bounds for locally Ramsey graphs' (Lean repo, working draft dated 13 Dec 2026). Let m(n) be the least subset size for which a suitable n-vertex graph exists, with clique and independent set of order ceil(log2 n). They claim c (ln ln n)^2 / ln ln ln n <= ln m(n) <= C (ln ln n)^2 for all large n. So m(n) exceeds every fixed power of log n, and no graph exists for g = (log n)^3 once n is large. https://github.com/methuku-git-hub/locally-ramsey-lean
- plasma-ai claim page: v1 (26 Nov 2026) claimed m(n) > (log n)^{7/2}/(log log n)^{24}, already enough to disprove the cubic case. v2 (18 Dec) strengthens this to the bounds above. The page records Palomar checks of the main bounds (the two corollaries were outside them), says the manuscripts were not read and the Lean was not replayed, and marks the claim 'disproved', scope 'partial'. https://raw.githubusercontent.com/plasma-ai/erdos/main/wiki/problems/extremal_graph_theory/E0805/claims/2026_11_26_balogh_bucic_luo_methuku.md
- Open, unmerged lefttosolve PR #326574 claims a Lean disproof of part (ii) for every fixed power floor((ln n)^p), adapted from the Balogh et al. project. It says it does not classify the functions in part (i). https://github.com/lefttosolve2/open-math-agents/pull/326574
- solved-conjectures PR #2714 has weaker bounds (lower: log m >= (log r)^{3/2}/(32 sqrt(log log r)); upper: (65/24+eps)(log2 r)^2, with r = ceil(log2 n)). Its 'sharp order' claim is about global clique and independence numbers, not the threshold m(n). https://github.com/1337isnot1337/solved-conjectures/pull/2714
- The formal-conjectures file, as fetched, still tags parts.i and parts.ii 'research open'. That does not reflect the December claims. https://raw.githubusercontent.com/google-deepmind/formal-conjectures/main/FormalConjectures/ErdosProblems/805.lean

## not checked
- erdosproblems.com (excluded by its robots.txt)
- The Balogh-Bucić-Luo-Methuku manuscript itself. Its project page at methuku-git-hub.github.io returned 404, and I found no arXiv listing in searches or on Bucić's arXiv author page.
- Lean sources were not read or rebuilt, so the formal statement was not compared with the problem statement. Palomar records were not opened directly.
- arXiv author pages of Balogh, Luo and Methuku
- Yi Yu's Zenodo preprints (described in status.json as special cases or restricted obstructions), the vibemathing repo, the erdosledger page and the Left to Solve pages
- lefttosolve batch PR #261249 lists a parts.i proof file, but the page shows no statement or answer, so I don't know what it claims. A formal 'answer' to an open-ended characterization could be vacuous.

## known results
- Alon and Sudakov (2007): no such graph for g = c (log n)^3 / log log n, for some c > 0
- Alon, Bucić and Sudakov (2021): graphs exist for g = 2^{2^{(log log n)^{1/2+o(1)}}} (arXiv:2004.04718)
- Balogh, Bucić, Luo and Methuku v1 (claimed, Nov 2026): (log n)^{7/2}/(log log n)^{24} < m(n) <= 2^{(9/2+o(1))(log log n)^2}
- Balogh, Bucić, Luo and Methuku v2 (claimed, Dec 2026): c (ln ln n)^2/ln ln ln n <= ln m(n) <= C (ln ln n)^2. The remaining gap is a factor of order ln ln ln n in the exponent.

## failed approaches
- I found no documented failed attempts at closing the remaining gap.
- Yi Yu's AI-assisted preprints exclude only restricted witness families (block systems with small cross-block impurity, lexicographic powers). Going by their descriptions, they do not give a general lower bound.
- The solved-conjectures lower bound reaches only exponent 3/2 in log log n, short of the 2 in the upper bound.

## tractability
2

## attack
Do not attempt the (log n)^3 question; it is already claimed with machine-checked proofs. The only residue is closing the ln ln ln n gap, most plausibly by sharpening the lower bound to ln m(n) >= c (ln ln n)^2 so that it matches the upper construction. That means finding where the Balogh-Bucić-Luo-Methuku lower-bound argument loses the ln ln ln n factor and removing that loss. I have not read the proof, so I can't say where the loss arises or whether it is intrinsic. The authors are active experts with a recent draft and are likely to get there first.
