# Prior art for Erdős Problem 761

## verdict
open

## evidence
- No source I read claims to prove or disprove either question. Both are the Erdős–Neumann-Lara conjecture (1979), with δ(G) read as the maximum over all orientations.
- The two questions are equivalent. (i) implies (ii) trivially, since ζ(G) ≤ χ(G), so G itself is the required subgraph. (ii) implies (i) because Alon–Krivelevich–Sudakov (J. Graph Theory 1997) give every graph with χ = n a subgraph with ζ = Ω(n/ln n). So one proof or counterexample settles the whole problem.
- formal-conjectures 761.lean marks parts.i and parts.ii 'research open'. Only variants.parts_ii_imp_i is 'solved', and that is one half of the equivalence, not an answer.
- arXiv:2603.01020 (v2, April 2026) proves only the list-colouring analogue.
- The lefttosolve page for parts.i says open with 'no verified solution yet'. Its R1 and R2 are reductions with open hypotheses. The parts.ii page also says open, with no verified solution. The merged 'parts.i.R1/R2' PRs are those reductions, judging by the page; I did not see the Lean files.
- The itsdavis / 1337isnot1337 results are partial and state that the conjecture 'remains open, even for two colours'. Issue #69 there released its claim on the unrestricted problem, so I found no active reservation on it.
- Zenodo 25558107 covers only graphs with at most 13 vertices and says it does not solve the problem. The vibemathing repo states no result.
- The 30 newest math.CO arXiv entries matching 'dichromatic' (up to 2612.11938, 7 December 2026) include no title claiming an answer. I judged these by title, apart from 2603.01020 and 2609.21895.

## not checked
- erdosproblems.com, including its comment thread (excluded by robots rules).
- Full text of the Alon–Krivelevich–Sudakov paper: the PDF did not extract. The theorem as stated above comes from search summaries of its abstract.
- Lean source files in lefttosolve2/open-math-agents and 1337isnot1337, including the reduction hypotheses. PRs 290253, 290386, 193878, 298462 and 20969 were not opened.
- The Palomar registry entries and the Harutyunyan–Puig i Surroca E-JC paper (relied on the status.json summary).
- Abstracts of most recent arXiv entries, including 2612.06264 and 2612.11938.
- The proofs in any of the partial results. The itsdavis bounds are unreviewed and only partly checked in Lean.
- The Erdős–Neumann-Lara literature in MathSciNet or zbMATH, and unposted or unindexed work from December 2026.

## known results
- Mohar–Wu (arXiv:1510.05982): fractional version. χ_f ≥ t forces fractional dichromatic number at least t/(4 log2(2et^2)). So the hard case is large χ with bounded χ_f.
- Harutyunyan, Picasarri-Arrieta, Puig i Surroca (arXiv:2603.01020): list version. Minimum degree d gives an orientation with list dichromatic number Ω(log d).
- Harutyunyan and Puig i Surroca (E-JC 32(3), 2025): for large n and 2 ≤ k ≤ n/2, δ(KG(n,k)) ≥ χ(KG(n,k))/16. Borsuk graphs BG(n+1,a) with large a have dichromatic number n+2.
- Large cliques suffice, because tournaments on many vertices can have large dichromatic number. So a counterexample can be taken with bounded clique number.
- Claimed, unreviewed (Davis with Codex): if δ(G) ≤ q with q ≥ 2 fixed, then χ(G) = O_q(ln n / L_q(n)), where L_q is the q-fold iterated logarithm. The fixed-palette order bound is stated to be Lean-checked.
- Claimed, unreviewed: for fixed-dimensional set-defined graphs with χ = s, some orientation needs at least c_d s/(ln 2s)^3 colours, even forbidding only monochromatic directed 4-cycles.
- Claimed, computational (Zenodo 25558107): every graph with χ ≥ 7 on at most 13 vertices has an orientation with dichromatic number at least 3.
- The uncountable analogue (orientations of graphs of size and chromatic number ω1) is reported independent of ZFC (arXiv:1608.06981, seen only in a search summary).
- Even the first threshold is open: is there C such that χ ≥ C forces δ ≥ 3?

## failed approaches
- Fractional relaxation: large χ does not force large χ_f, so Mohar–Wu does not apply.
- List version: large list dichromatic number does not give large ordinary dichromatic number.
- Reduction to tournaments: large χ does not force large cliques, and completing the missing edges does not transfer bounds back.
- Controlling the chromatic number of each acyclic set over a fixed number of random or chosen orientations: a claimed construction (any girth, degeneracy s−1) has a common acyclic set of chromatic number s for all of them (Davis/Codex, unreviewed).
- Exhaustive small-graph census: it cannot give the uniform statement, and it has only reached 13 vertices for the χ ≥ 7 threshold.
- Splitting into Lean sub-hypotheses (lefttosolve R1, R2): the hypotheses remain open.

## tractability
2

## attack
Aim only at question (i), since the two are equivalent. These lines are my own suggestions and have not been tested.

1. **Stress-test sparse families with bounded χ_f (possible disproof).** Take generalized Mycielskians, Schrijver graphs, Burling graphs, iterated shift graphs and Zykov-type graphs. Use SAT/CEGAR (an orientation solver against a 2-colouring solver) to decide whether small members have δ ≥ 3, and extract either a uniform orientation or a uniform 2-colouring rule. A rule that works for every orientation of a family with unbounded χ would disprove the conjecture. Obstacle: finite data must generalize to an inductive proof, and the interesting instances with large χ grow very fast. Check the literature family by family first, since some may already be covered.

2. **Topological lower bounds (partial progress).** Extend the Kneser and Borsuk results to all topologically t-chromatic graphs, starting with generalized Mycielskians and Schrijver graphs. The idea is a random or order-based orientation combined with Borsuk–Ulam or Ky Fan, to show that no q acyclic classes can cover the graph. Obstacle: the large complete bipartite subgraphs that topology guarantees are not enough on their own. A full proof would also need graphs with no topological obstruction.

3. **Unconventional: functorial or compactness constructions for a counterexample.** Look for a graph operation, such as an arc-graph adjoint or an exponential graph, that keeps χ unbounded while turning any orientation into a bounded acyclic colouring of the output, built from a colouring of the input. The ZFC-independence of the uncountable analogue is a possible source of ideas: see whether the combinatorial core of the consistent negative side has a finitary shadow. Obstacle: the orientation is chosen adversarially after the graph, so the colouring rule must depend on it non-locally. Infinite independence results do not transfer to finite graphs automatically.

A realistic target for hours of computing is the k = 3 threshold or a new graph family, not the full conjecture.
