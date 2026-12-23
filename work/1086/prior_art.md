# Prior art for Erdős Problem 1086

## verdict
open

## evidence
- The best bounds found are n² log log n ≪ g(n) ≪ n^(20/9). The lower bound is Erdős–Purdy's lattice section; the upper bound is Raz–Sharir, arXiv:1501.00379. The orders do not match, so g(n) is not determined.
- The arXiv abstract page shows v2 (April 2015) as current, with O(n^(20/9)). Several web searches found no later improvement of either planar bound.
- formal-conjectures 1086.lean (read through a summarizing fetch) leaves the main Θ answer as `sorry`. Only the two known bounds are marked solved.
- lefttosolve2/open-math-agents PR 261682 (open) includes a file for the main Lean statement. From the first 100k of about 600k characters of the diff, it sets the 'answer' to a decision-procedure expression proved equal to g(n) itself, and its header says it claims no sharpening of known bounds. This exploits the open-ended answer placeholder and is not an estimate of g(n). I did not compile it.
- lefttosolve.com page for the main statement shows 'open' and 'No verified solution yet', with one unverified submission logged.
- The Palomar/ledger item of 2026-12-18 and the Davis/Codex page concern equal-volume simplices in higher dimensions (e.g. d=6 triangles). The Davis page says the planar triangle estimate is separate.
- The ledger item of 2026-12-15 is a formalization of the n² log log n lower bound only. The 2007, 2015 and 2017 leads are a convex-position construction, a three-line case and convex Cartesian grids, all special cases or variants.

## not checked
- erdosproblems.com was not opened (excluded by its robots.txt). A third-party mirror appearing in search results was seen only as a search summary, and it listed the problem as open.
- The remaining ~500k characters of the PR 261682 diff; no Lean code was compiled or audited.
- github.com/incrediblecrab/erdos-1086 returned 404. A search summary described it as listing the problem open, with an informal constant in the lattice lower bound, g(5)=7, g(6)=12 and grid counts, all unreviewed.
- The Raz–Sharir paper was read only through a model summary of the ar5iv version. Its PDF could not be rendered locally.
- Apfelbaum–Sharir's suggestion that the lower bound is the truth was seen only through a low-reliability GitHub page and search summary (citing arXiv:1001.4764), not in the paper.
- Citation lists of Raz–Sharir (MathSciNet, Google Scholar, Semantic Scholar) were not searched systematically.
- The Palomar entries and most lefttosolve2 sub-goal PRs were not opened individually; judged from their titles and ledger text.

## known results
- Erdős–Purdy: g(n) ≫ n² log log n, from a √(log n) × n/√(log n) section of the integer lattice.
- Erdős–Purdy: g(n) ≪ n^(5/2).
- Pach–Sharir (1992): O(n^(7/3)).
- Dumitrescu–Sharir–Tóth: O(n^(44/19)); also Ω(n log n) unit-area triangles for points in strictly convex position (arXiv:0710.4109).
- Apfelbaum–Sharir: O(n^(9/4+ε)), later O(n^(9/4)) (arXiv:1001.4764).
- Raz–Sharir: O(n^(20/9)), the best general upper bound found (arXiv:1501.00379). The same paper gives Θ(n²) when the three vertices lie one on each of three fixed lines.
- Raz–Sharir–Shkredov: O(n^(37/17) (log n)^(2/17)) for convex Cartesian grids.

## failed approaches
- Line-incidence (Szemerédi–Trotter) counting stopped at n^(7/3).
- Quadratic-curve incidences stopped at n^(44/19).
- Raz–Sharir charge triangles to sides, split lines by richness k, apply Cauchy–Schwarz, and bound the quadruple set Q by point–surface incidences in R^4 (Solymosi–de Zeeuw), giving |Q| = O(n^(8/3)). Balancing n²k against n|Q|^(1/2)/k^(1/2) at k = n^(2/9) gives n^(20/9).
- Special structure (convex grids, three lines) gives better bounds but has no known reduction from general point sets.
- The automated formal 'solution' only restates g(n) as a computable expression and gives no asymptotic information.

## tractability
1

## attack
The most concrete line is to sharpen the Raz–Sharir bound on the quadruple set Q by using the special algebraic form of its surfaces in R^4 instead of a general incidence theorem. From their balancing, |Q| = O(n^α) gives g(n) ≪ n^((4+α)/3), so any α < 8/3 improves 20/9. The obstacle is that the incidence bound for this surface family has resisted improvement. Even a success would give only a smaller exponent: closing the gap to n² log log n would need a different method, since the richness split and Cauchy–Schwarz step lose too much. A smaller side target is matching upper bounds for lattice or near-lattice sets, which would not settle the problem.
