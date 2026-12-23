# Prior art for Erdős Problem 901

## verdict
open

## evidence
- The best general bounds found are still c·sqrt(n/ln n)·2^n ≤ m(n) ≤ (1+o(1))·(e ln 2/4)·n²·2^n (Radhakrishnan–Srinivasan below, Erdős 1964 above). Grill–Linzmayer (https://arxiv.org/pdf/2403.05674) say the upper bound is still the best known. The gap is a factor of about n^{3/2}, up to logs.
- Erdős Ledger (https://erdosledger.com/problems/901) lists the problem as Open with no full-solution claim. Its recent items are small-n lower bounds or structural partial results.
- Ledesma Márquez, Zenodo, 2026-12-18 (https://zenodo.org/records/25370871): bounds for n = 5..12 only. The record says it does not settle the asymptotic problem.
- Davis/Codex items (solved-conjectures), as summarised in status.json: they give structural properties of small obstructions, such as large intersections, codegrees and spread. They are marked partial and do not determine the order of m(n).
- lefttosolve2/open-math-agents PR 263101 (https://github.com/lefttosolve2/open-math-agents/pull/263101) has a Lean file for erdos_901. From a tool summary of the raw file, its main lemma is m(n) ≤ A(n,r) ≤ (1+1/r)·m(n) + n, used to fill the formal statement's answer slot. I infer this is a finite-search formula that sidesteps the formalisation, not an asymptotic estimate, so I did not count it as an answer. I did not see the definition of A(n,r).
- github.com/joaquimmj/erdos901: a SAT/CEGAR search for n = 6 that found nothing below the known 147 edges. Its author says the problem is open.
- Searches for a 2026 proof of the order n·2^n, or for an improvement on Radhakrishnan–Srinivasan, found nothing. A December 2026 Zenodo preprint (https://zenodo.org/records/25143688), seen only in search results, concerns explicit-construction efficiency.

## not checked
- erdosproblems.com, which is excluded by its robots.txt.
- The full text of the lefttosolve2 Lean file, including how A(n,r) is defined, and whether it compiles.
- The Davis SPREAD.md and solved-conjectures PRs and issue (#1607, #1810, #1892). I relied on the status.json and Ledger summaries.
- The plasma-ai claim pages, the vibemathing repo, AbrahamCete/erdos-901-lean and the TheJustinSunPrize PRs. Their titles and summaries point to classical or small-n results.
- Arifuddin's math0 PR 170, and the newer version of the Zenodo record that Zenodo says exists. None of the small-n bounds were verified.
- The Sumit Kumar Jha preprint (September 2026) on small n. One search result summary mentioned it, a follow-up search did not find it, so it is unconfirmed.
- A systematic arXiv listing sweep for the last few weeks. I used web search only.

## known results
- Erdős (1963, 1964): 2^{n-1} ≤ m(n) ≤ (1+o(1))·(e ln 2/4)·n²·2^n. The upper bound comes from random edges on about n²/2 vertices.
- Beck (1977, 1978): m(n)/2^n → ∞, with lower bound n^{1/3-o(1)}·2^n.
- Radhakrishnan–Srinivasan (2000): m(n) ≥ (0.7+o(1))·sqrt(n/ln n)·2^n.
- Cherkashin–Kozik (https://arxiv.org/pdf/1310.1368): a simpler random-greedy proof of the sqrt(n/ln n) order, using Pluhár's method.
- Erdős–Lovász conjecture: m(n) is of order n·2^n. Open.
- Exact values: m(2)=3, m(3)=7, m(4)=23 (Östergård).
- Small n: m(5) ≤ 51 and m(6) ≤ 147. Lower bounds m(5) ≥ 32 and m(6) ≥ 64 are from Grill–Linzmayer; higher values claimed in December 2026 are unreviewed.
- Explicit constructions: Gebauer, and Kozik (https://arxiv.org/abs/2102.11674) with 2^{n+Õ(sqrt n)} edges. These are much weaker than the random upper bound.

## failed approaches
- Plain random colouring gives only 2^{n-1}.
- Random colouring followed by recolouring, and random-order greedy colouring (Beck, Spencer, Radhakrishnan–Srinivasan, Pluhár, Cherkashin–Kozik), stops at sqrt(n/ln n). As I understand it, pairs of edges meeting in one vertex and conflicting in the random order are the bottleneck; I did not check a formal tightness theorem for this.
- The random upper-bound construction has stayed at n²·2^n since 1964.
- Explicit and algebraic constructions have overheads far above polynomial, apart from claims about efficiency that do not improve the edge count.
- SAT and symmetry searches for small n: cyclic symmetry looks too restrictive (the joaquimmj repo found a minimum of 33 edges for n=4 on 11 vertices, against m(4)=23). Small-n data does not determine the asymptotics.

## tractability
1

## attack
A full estimate would in practice settle the order of m(n), including the Erdős–Lovász n·2^n conjecture, a well-known barrier. Only modest partial progress is realistic, and improved small-n bounds would not answer the question. I do not see a counterexample or degenerate-case shortcut, since 'estimate' is an asymptotic request.

1. Upper bound below n²·2^n. Replace independent random edges on about n²/2 vertices with correlated or group-invariant edge families, so that near-balanced colourings are hit more efficiently. Obstacle: a union bound over 2^v colourings forces about v·2^n·e^{n²/(2v)} edges, optimised at v ≈ n². Any gain needs the set of colourings that must be checked to be much smaller than 2^v, for example through a container or clustering structure.

2. Lower bound above sqrt(n/ln n). Combine structure theorems for near-extremal obstructions (large pairwise intersections, high codegrees, spread, as claimed in the Davis/Codex notes) with a two-case argument: random greedy handles hypergraphs with few one-vertex overlaps, and a second method handles the clustered ones. Obstacle: the structured case still needs a colouring method that beats the local lemma, and the structural claims are unreviewed.

3. Unconventional: colour by a continuous random walk or stochastic-localisation process, as in Lovett–Meka discrepancy rounding, freezing vertices adaptively according to the current state of the edges instead of using a random order fixed in advance. Obstacle: the number of edges is about 2^n, far beyond where discrepancy bounds say anything (they control imbalance of order sqrt(n), not the extreme tail). A new potential function would be needed, and the online lower-order barriers suggest the adaptivity must use global information.
