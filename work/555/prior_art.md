# Prior art for Erdős Problem 555

## verdict
open

## evidence
- I found no source that determines R_k(C_2n) for all k and n. The formal-conjectures file still tags erdos_555 'research open'; only the Chung–Graham C4 upper bound is tagged solved: https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/555.lean
- Caveat for review: open PR https://github.com/lefttosolve2/open-math-agents/pull/260921 has a Lean 'solution' to the formal statement, with no sorry in the file as shown. Its 'formula' counts the m below an explicit cutoff at which an inclusion–exclusion sum over all sets of 2n-cycle copies in K_m is positive. That is exponential brute force which restates the definition. I judge that it does not determine the value in the mathematical sense, so I do not count it as an answer. I did not compile it. If any computable expression counts for this pipeline, change the verdict.
- The formal statement takes an arbitrary function answer(sorry), so it can be satisfied this way. A solver should not treat the Lean statement as the target.
- Kapre (2026-12-15) treats only translation-invariant colourings on cyclic and abelian groups and says the unrestricted problem remains open: https://sarveshkapre.com/papers/erdos555-even-cycles/erdos555-even-cycles.pdf
- Ivaj1's repository (lower bounds only, not human-reviewed) says the problem remains open: https://github.com/Ivaj1/erdos-555-even-cycles
- Kirtchakov's record claims only R_6(C4) >= 37 and not the exact value: https://zenodo.org/records/25110422
- The Yi Yu record I opened (24701755) gives only a lower bound, R_2n(C_2n) >= (2n-1)^2+n when 2n-1 is a prime power: https://zenodo.org/records/24701755
- The vibemathing repository shows a candidate-only research scaffold and no solution claim: https://github.com/vibemathing/problem-um-ep-555-erd-s-problem-555-8f190d8a

## not checked
- erdosproblems.com/555 and its comments (excluded by robots.txt).
- The PR's Lean file was not compiled. The fetch summarised only the first 100,000 of about 312,000 characters of the diff, and I did not check its merge status beyond the 'open' lead.
- Two of the three Yi Yu records (24722920 and 24706159) were not opened; their titles indicate partial extension results.
- The current revision of Radziszowski's 'Small Ramsey Numbers' survey was not read, so the small values and bounds below need checking against it.
- Fan Chung's problem page returned 404.
- Knierim–Su, Li–Lih, Lazebnik–Woldar, Sun–Yang–Xu–Li and Benevides–Skokan were not read in the original. Statements about them come from search snippets, other papers' summaries or my background knowledge.
- Possible newer version of the Kirtchakov record, and arXiv 2509.03784 (small multicolour Ramsey numbers), were not opened.
- I found no 2025–2026 arXiv paper on the classical multicolour problem, but search coverage is not exhaustive.

## known results
- R_2(C4)=6 and R_2(C_2n)=3n-1 for n>=3 (Rosta; Faudree–Schelp). From background knowledge, not re-checked.
- R_3(C_2n)=4n for all sufficiently large n (Benevides–Skokan, building on Figaj–Łuczak's (4+o(1))n).
- Fixed k>=4, n large: upper bound (k-1/2+o(1))2n (Knierim–Su, https://arxiv.org/abs/1801.04128). Earlier upper bounds are due to Łuczak–Simonovits–Skokan, Sárközy and Davies–Jenssen–Roberts.
- Lower bounds of order (k-1)·2n (Sun–Yang–Xu–Li: at least 2(k-1)(n-1)+2; Dzido–Nowik–Szuca give further constructions). Ivaj1 claims +1 over Sun et al. and an affine-plane bound for small prime powers q <= 2n-2.
- C4: R_k(C4) <= k^2+k+1 for k>=2 (Chung; Chung–Graham). Matching-order lower bounds of about k^2 for prime-power-related k (Irving; Lazebnik–Woldar), so R_k(C4)~k^2.
- Order of magnitude in k: R_k(C6)=Theta(k^(3/2)) and R_k(C10)=Theta(k^(5/4)) (Li–Lih). For C8 and other lengths I know of no matching bounds (background knowledge).
- Small values: the 2002 and 2009 survey revisions give 27<=R_5(C4)<=29. For R_6(C4) the survey is quoted as 34–38, with a claimed improvement to 37–38 (Kirtchakov, 2026).

## failed approaches
- Connected-matching and regularity methods give the exact answer for k=3 and large n, but for k>=4 leave a gap between about (k-1)·2n and (k-1/2)·2n. The upper bound rests on density arguments for the densest colour class, which do not use how the colours interact.
- Translation-invariant (cyclic or abelian) colourings: Kapre shows they give only 2k+1 plus a bounded periodic correction for a fixed cycle length, so they are weak in this regime.
- For k large with n fixed, lower bounds come from algebraic C_2n-free graphs (generalized polygons), which exist in suitable form only for C4, C6 and C10. C8 and longer are blocked by the even-cycle extremal number problem.
- Affine-plane extension constructions gain at most an additive O(n), according to the Yi Yu titles and abstract (unreviewed).

## tractability
1

## attack
A full determination is out of reach: it would settle the growth of R_k(C8) and other lengths, which is tied to the long-open even-cycle extremal problem. Only partial targets are worth computing.

1. Exact small values by SAT with symmetry breaking, for example R_5(C4) (27–29), R_6(C4) (37 or 38), or R_4(C6). Obstacle: the search space is huge at these sizes and UNSAT proofs are far harder than finding colourings. Restricting to prescribed automorphisms finds lower bounds only.

2. Fixed k=4 and large n: decide whether the truth is (3+o(1))·2n. Set up the fractional connected-matching problem in a reduced 4-coloured almost-complete graph and search for extremal weighted colourings by LP or flag-algebra-style computation, to find either a construction above 3·2n or a better stability argument than density counting. Obstacle: the connected-component structure across 4 colours has many cases, and three-colour proofs were already long.

3. Unconventional: search for colourings of K_m that are invariant under non-abelian groups, or are blow-ups or lifts of small designs, with local search or an evolutionary program search scoring the number of monochromatic cycles. This targets C6 and C8 at k=3 to 6, to beat the Sun et al. and affine-plane bounds and suggest new infinite families. Obstacle: small-n gains often are additive constants that do not generalise.

None of these would answer the problem as stated.
