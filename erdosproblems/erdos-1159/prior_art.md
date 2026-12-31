# Prior art for Erdős Problem 1159

## verdict
open

## evidence
- Asgarli, Ghioca and Yip, arXiv:2510.15332 (v2 30 Sep 2026; listed as Des. Codes Cryptogr. 94, 2026), says Erdős's question is still wide open: https://arxiv.org/abs/2510.15332
- Ledger 2026-11-26 (C. Davis with Codex, Lean part by another author): covers only translation planes of bounded dimension over a kernel field of bounded characteristic. The page says the absolute bound for all planes is open and independent review is pending: https://itsdavis.com/solved-conjectures/results/erdos-bounded-blocking-set/
- Zenodo record 25298162 and joaquimmj/erdos-1159 claim only c(PG(2,13))=5 and finite computations; the README says #1159 remains open.
- Heinz1729 and jrusakie claim logarithmic upper bounds for all planes, about e ln q. Both state that a constant bound is open.
- lefttosolve2 PR 324001 (R3) is a reduction that leaves two hypotheses unproved: approximate bounded blocking in Desarguesian planes of characteristic at least 11, and in non-Desarguesian planes. These carry essentially the open content.
- arhancanli, Victorlavado and lluiseriksson give values or upper bounds for particular small planes only. All disclaim a solution.
- My web and arXiv searches, including December 2026 queries, found no claimed proof or disproof for all planes, and no public reservation on the full problem.

## not checked
- erdosproblems.com, including its comments for #1159 (excluded by instruction).
- DataCite: retried once and it timed out again. The Zenodo record from status.json did load on retry, but I did not open its archive or paper.
- No Lean code or certificates were compiled or re-run. All repository claims are as their authors state them, mostly from README summaries.
- Not opened: the other lefttosolve2 PRs (R1, R2 and sub-lemmas; the two open batch PRs), backlands420/erdos-1159-order16, the 1337isnot1337 issue and formal-conjectures issue 1986.
- teorth/erdosproblems issue 618 appeared in search results, claiming C>=3 and small witnesses, but returned 404.
- The original papers (Erdős–Silverman–Stein, Boros, Bruen–Fisher, Illés–Szőnyi–Wettl, Ughi, Illés–Pisinger) were not read; bounds are quoted secondhand. MathSciNet and zbMATH were not searched.

## known results
- All finite planes: Erdős–Silverman–Stein give a blocking set with O(log q) points per line (constant above 2e). Recent unreviewed claims: ceil(e ln q - (1/2) ln ln q + 64), and for large q ceil(e L - (e+1/2) ln L + 200) with L = ln q.
- PG(2,q), odd q: unions of about log q conics give O(log q) (Abbott–Liu, Ughi).
- PG(2,2^r): bounded, with k<=6 for r even and k<=7 for r odd in the strict convention |S∩l|<k (Illés–Szőnyi–Wettl).
- PG(2,3^r): k<=5 (Bruen–Fisher).
- PG(2,p^r) with r>=2 and p odd: at most about p+1 points per line (Boros), so bounded for bounded characteristic. The open Desarguesian cases are large characteristic, above all prime p.
- Translation planes of bounded dimension over bounded characteristic: uniform bound (claimed 2026, not independently reviewed).
- Lower bounds: counting rules out cap 2 for all q and cap 3 for q>=5. A computer-assisted claim gives c(PG(2,13))=5. I found no lower bound that grows with q.
- Small planes: c=4 reported for q=5,7,8,9,11,16. Explicit upper bounds 7 to 10 for q in {121,169,289,361,529}.

## failed approaches
- Unions of a bounded number of conics cannot work: Ω(log q) conics are needed for odd q.
- Unions of a bounded number of geometrically irreducible curves of fixed degree d>=3, in characteristic above d, also fail: the number needed tends to infinity (Asgarli–Ghioca–Yip).
- Uniform random and greedy or repair methods stop at order log q. The 2026 refinements improve only constants and second-order terms.
- A purely combinatorial generalisation to set systems with pairwise intersections at most 1 (Erdős #664) is reported disproved by Alon, so a proof must use more of the projective plane structure. I saw this only in secondary summaries.
- SAT on Singer-orbit unions: Victorlavado reports that one cap lower was UNSAT or timed out at the same orders, and local search fell 1 to 8 line orbits short.
- Computation on finitely many planes cannot settle the question, since any fixed finite set of planes has bounded c.

## tractability
2

## attack
A full solution is very unlikely; the realistic target is a new partial theorem. Computation can guide these lines but cannot decide the question.

1. **Disproof through prime planes: show c(PG(2,p)) grows, or at least exceeds 4 for all large p.** A cap-C set has about λp points with bounded λ. Its line-intersection distribution must avoid 0, whereas a random-like set misses about e^(-λ) of the lines. Try an inverse theorem: Fourier analysis on F_p^2, incidence or sum-product stability, or Rédei and lacunary polynomials, to show that missing no line forces algebraic structure that then forces a rich line. Obstacle: first and second moments give only C>=4, and there is no handle on unstructured sets.

2. **Construction in PG(2,p) beyond bounded-degree curves.** Use SAT or exact search for cap 5 or 6 sets invariant under large collineation subgroups, across many primes. Look for a rule in the orbit choices, such as cyclotomic classes or curves whose degree grows with p but whose line intersections stay bounded. Obstacle: the Asgarli–Ghioca–Yip theorem excludes bounded unions of fixed-degree irreducible curves. Small-order witnesses may also carry no pattern that persists as p grows.

3. **Unconventional, for general planes: semi-random or nibble construction with entropy compression or the local lemma, aimed at o(log q).** Keep a partial set in which no line exceeds C, and add points chosen to hit the still-unmet lines using correlated rather than independent choices. Any o(log q) bound would be new. Obstacle: the coupon-collector logarithm, and the reported #664 counterexample shows the argument must use that any two lines meet and any two points are joined.

A smaller, more achievable target is to extend the translation-plane result, or Boros's construction, to other coordinatised families such as semifield or André planes of unbounded dimension. Check first what Davis's theorem already covers.
