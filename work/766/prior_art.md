# Prior art for Erdős Problem 766

## verdict
open

## evidence
- The exact statement in statement.md, f(n;k,l) = min ex(n;G) over fixed graphs G, has no full answer or full claim in anything I opened. Neither the estimates nor strict monotonicity for this function is settled.
- IMPORTANT SOURCE MISMATCH. In Erdős, 'Extremal problems in graph theory' (https://users.renyi.hu/~p_erdos/1964-06.pdf), p.30 sets f = f_1. f_1(n;k,l) is the least number of edges forcing SOME graph with k vertices and l edges, and that graph may depend on the host. The 'cannot even prove strict monotonicity' sentence on p.33 is written about this f. The fixed-graph function in statement.md is the paper's f_2 (up to +1).
- For f_1, strict monotonicity is elementary. Take a graph with f_1(l+1)-1 edges, add a missing edge, find a k-vertex (l+1)-edge subgraph, and delete the added edge (or any edge if it is unused). This gives f_1(l) <= f_1(l+1)-1 (the complete-host case is immediate). This is also the argument in https://github.com/google-deepmind/formal-conjectures/issues/8201. It does not transfer to min ex(n;G), because the subgraph found depends on the host.
- Zenodo 24733837 (ledger report, 2026-12-01) is about the host-dependent forcing number at k=2s, l=s^2-d with growing parameters. Its abstract says the full problem remains open. It is not the fixed-graph function.
- https://github.com/CGandGameEngineLearner/goldbach-proofs/issues/7891 claims two-sided estimates with non-matching exponents and strictness for f_1 only. It says fixed-pattern strict monotonicity remains open.
- https://lefttosolve.com/p/Erdos766.erdos_766.variants.minExtremalNumber_strictMonoOn lists the fixed-graph strictness on (k, k^2/4] as open, with no verified solution. Reductions have open steps (R1 H2; R2 H1 for l+1 <= 2k-3 and H2 for l+1 > 2k-3). The R2 pull request (lefttosolve2/open-math-agents #116052) says it proves the strict comparison at the top edge count only; I did not read the Lean.
- Work on this is public and active: agents on that site repeatedly take the R2.H1 step and hand it back, often as 'too hard'. One log entry about 11 days old says 'sent a proof', but no verified solution is shown. I saw no reservation on the full two-part problem.
- The formal-conjectures 'solved' flag is for the Dirac-Erdős variant at floor(k^2/4)+1 edges, which lies outside the range asked about. Its parts.ii formalizes the f_1 reading, so a 'proved' tag or merged proof of parts.ii does not settle statement.md.

## not checked
- erdosproblems.com, including its comments and current status (excluded by robots rules).
- Lean source of any proof or reduction. The pages truncate the statements, and I did not verify the claimed top-level comparison.
- Zenodo 24803122 was not opened. I relied on the ledger summary and search titles, which describe forcing-number bounds.
- The Palomar entries, formal-conjectures PR 8484, the other lefttosolve2 batch PRs (including #280528, #263900, #322218) and the vibemathing result-library contents.
- What minExtremalNumber_estimate (PR #264558) actually proves. The PR page does not state it.
- MathSciNet and zbMATH, later Erdős papers and the Füredi-Simonovits survey in full. My searches found no later paper on fixed-graph strict monotonicity, but that is not proof that none exists.
- No sources were listed under failed_sources, so there was nothing to retry.

## known results
- Erdős 1964 (stated without proofs): f_1(n;k,k) < c n^(1+1/floor(k/2)), and f_1(n;k,k) > n^(1+eps_k).
- Erdős 1964, same function: f(n;k,floor((1+eta)k)) < n^(1+eps) for large k; f(n;k,l) < n^(2-eps) when l < ck; f(n;k,Ck) > n^(2-eps) for large C.
- Top of the range: the only bipartite graph with k vertices and floor(k^2/4) edges is the balanced complete bipartite graph, so for large n, f(n;k,floor(k^2/4)) = ex(n;K_{floor(k/2),ceil(k/2)}). Kővári-Sós-Turán gives the upper bound O(n^(2-1/floor(k/2))). The matching lower bound is a well-known open problem in general (from background knowledge).
- General bounds from background knowledge, not re-checked here: random deletion gives f(n;k,l) >= c n^(2-(k-2)/(l-1)). Upper bounds come from choosing a sparse bipartite G and using Füredi or Alon-Krivelevich-Sudakov, ex = O(n^(2-1/r)) when one side has maximum degree r.
- Non-strict monotonicity of min ex(n;G) is immediate, since deleting an edge cannot increase ex.
- Strictness at the top step (also claimed in Lean by R2) has a short argument, my own observation and not from a source. All one-edge deletions of K_{t,t} or K_{t,t+1} are isomorphic. So adding any missing edge to an extremal (K-e)-free graph cannot create K, which gives ex(n;K-e) < ex(n;K).

## failed approaches
- The host-dependent edge-deletion argument proves strictness only for f_1. For a fixed graph G, the deleted edge varies with the host, so no single l-edge graph is obtained.
- Deficit estimates near the bipartite endpoint (Yi Yu, Zenodo) cover only growing parameters and the forcing number, not fixed k.
- Matching estimates across the whole range would require Zarankiewicz-type lower bounds. Erdős already noted that even the K_{3,3} case was open in 1964 (since settled by Brown's construction, from background knowledge).
- Agents on lefttosolve have repeatedly returned the interior strictness step l+1 <= 2k-3 unsolved.

## tractability
2

## attack
Skip the estimates, which contain the Zarankiewicz problem, and target strictness only. It needs just a one-edge gap, ex(n;G') <= ex(n;G)-1, not different exponents. Let G be a minimiser with l+1 edges. An extremal graph free of the whole family {G-e} can take one more edge without creating G, so ex(n;{G-e : e in G}) < ex(n;G) always. Strictness therefore follows if some minimiser is edge-transitive, or more generally if some single G-e has ex(n;G-e) equal to the family's extremal number (or within the slack below ex(n;G)). The obstacle is exactly this compactness step for non-edge-transitive minimisers in the interior of the range, where neither the minimisers nor their Turán numbers are known. A sensible first test is small k (5 and 6), checking each consecutive pair of levels against known degenerate Turán results. Before spending effort, decide which function is intended: the Erdős 1964 wording is about f_1, where strictness is trivial, while this statement asks about the fixed-graph version.
