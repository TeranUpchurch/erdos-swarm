# Prior art for Erdős Problem 714

## verdict
open

## evidence
- The statement asks for ex(n;K_{r,r}) >> n^{2-1/r} for each r. It is known for r=2 and r=3 only. I found no proof, disproof or claimed solution for any r >= 4.
- Erdős Ledger (https://erdosledger.com/problems/714): the full question is listed as open. Its three accepted claims cover only r=2 and r=3, and it reports no full solution claim.
- All plasma-ai leads listed in status.json are classical r=2 or r=3 results by their titles (Kővári-Sós-Turán, Erdős-Rényi-Sós, Brown). The Kővári-Sós-Turán theorem is mainly an upper bound.
- lefttosolve2 PR #25280 is a reduction, not a solution. It proves r=2 and assumes r=3 (Brown) and r>=4 (which it calls open) as hypotheses: https://github.com/lefttosolve2/open-math-agents/pull/25280
- lefttosolve2 PRs #334476, #291159 and #115366 show only intermediate reductions or transfer steps. None of the fetched pages claims the full statement. #334476 says the construction of dense matrices is separate.
- vibemathing repo: its README page describes a candidate-only workspace and claims no result. Its subfolders were not inspected.
- arXiv API listings sorted by date (query 'Zarankiewicz', newest 40; query 'Turán number' + 'complete bipartite', newest 25): no entry claims a new lower bound for balanced K_{t,t} with t>=4.

## not checked
- erdosproblems.com, including its comments and any reservations there (excluded by robots rules).
- The plasma-ai claim pages were not fetched; I judged them from their filenames and the Ledger summaries.
- The backlands420 and f3rnandomoreno repos were not opened. Their descriptions concern exact values at n near 2r, which cannot settle an asymptotic statement.
- Most lefttosolve2 PRs listed in status.json were not opened, and no Lean file contents were read.
- OEIS A400308 and teorth/erdosproblems PR #621 were not opened.
- MathSciNet, zbMATH, paywalled journals, social media and talks. The arXiv listings cover only two queries, so a preprint worded differently could be missed.

## known results
- Upper bound (Kővári-Sós-Turán 1954): ex(n;K_{r,r}) = O(n^{2-1/r}), so the question asks whether this is tight in order.
- r=2: Theta(n^{3/2}) (Erdős-Rényi-Sós 1966 and Brown 1966, from finite geometry).
- r=3: Theta(n^{5/3}) (Brown 1966 lower bound).
- r=4: the best lower bound I found is still Omega(n^{5/3}), inherited from K_{3,3}. The exponent 7/4 is not known for K_{4,4}.
- r=5,6: Omega(n^{7/4}) from norm-graph type constructions (K_{4,7}-free, Ball-Pepe 2012 for K_{5,5}), short of 9/5 and 11/6.
- Unbalanced K_{s,t}: Theta(n^{2-1/s}) is known when t > (s-1)! (Kollár-Rónyai-Szabó, Alon-Rónyai-Szabó) or t > C^s (Bukh 2024). Neither covers t=s>=4.
- General r: the probabilistic deletion bound gives Omega(n^{2-2/(r+1)}). Stronger classical refinements exist by logarithmic factors (Bohman-Keevash, from memory, not re-checked here).

## failed approaches
- Extending Brown's or the incidence-geometry constructions over the reals: Blagojević-Bukh-Karasev (arXiv:1108.5254) show every hypersurface in R^s x R^s contains a large grid. They argue the K_{2,2} and K_{3,3} constructions cannot generalise to s>=4.
- Projective norm graphs: they give K_{s,(s-1)!+1}-freeness, so for t=s they fall short once s>=4. NG(q,4) actually contains K_{4,6} (arXiv:1908.05190, 1908.05591).
- Random algebraic constructions (Bukh and successors): they reach exponent 2-1/s only when t is very large compared with s.
- Deletion and H-free process methods give exponents strictly below 2-1/r.

## tractability
1

## attack
This is the balanced Zarankiewicz problem, a famous barrier, and I don't recommend it as a proof target. The most concrete line is r=4: find an algebraic (finite-field, probably higher-codimension or non-hypersurface) graph with about n^{7/4} edges and no K_{4,4}. It must exploit features specific to finite fields, because real-hypersurface analogues contain large grids. It must also bound common neighbourhoods by 3, whereas known norm-graph and random-algebraic methods only bound them by (s-1)! or a very large constant. Even success at r=4 would not settle the problem for all r. A realistic swarm goal is limited to formalising the r=2 and r=3 cases or small-n exact values.
