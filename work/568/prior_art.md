# Prior art for Erdős Problem 568

## verdict
open

## evidence
- Demin, Zenodo 25081176 (11 Dec 2026, unrefereed; abstract page summary only): claims near-linear and subquadratic bounds, including O(m*sqrt(v)*log m) under R(G,K_n) <= A n^2. It does not claim the full implication and names dense-core plus large-sparse-tail targets as the remaining obstruction.
- 1337isnot1337/solved-conjectures issue 1148: says the quadratic conjecture remains open. It claims only that R(G,K_t)=O(t^{5/4}), up to a subpower factor, suffices (self-checked), and records that the author released the claim.
- Javilop/erdos-568-clique-test README: claims R(G,K_t) <= t^{4/3+o(1)} suffices, and a somewhat larger exponent (about 1.3869) for bipartite G. Both are far short of t^2.
- lefttosolve2/open-math-agents PR 86692: R1 is a reduction only (H1 -> H2 -> erdos_568). The merged and open PRs listed under R1 are for H1, which by the PR 116320 header is the Ramsey-alternative glue step feeding H2. No R1.H2 proof appeared in the title search.
- PR 336907 proves a subgoal labelled R2.H1. I could not see the definition of R2 or its H1, and the title search showed no R2 main file or R2.H2.
- formal-conjectures 568.lean still tags the statement 'research open' with sorry.
- lean4human L4H-20261216 repo is a template target for this statement and reports no proof or disproof. The vibemathing repo page shows a research harness with no results.
- Web searches for the problem number and for the mathematics returned no full proof or disproof.

## not checked
- erdosproblems.com, including its comment thread (excluded by the rules). A search tool summary said the site lists #568 as open, but I did not open or verify that page.
- The full text and proofs of Demin's preprint.
- The body of Hng-Ji-Lamaison arXiv 2603.25453: the PDF could not be rendered. Its abstract as summarised concerns odd cycles and cliques, not this implication.
- The original Erdős-Faudree-Rousseau-Schelp 1993 paper and MathSciNet or zbMATH citation lists.
- The open lefttosolve2 batch PRs (339263, 290533, 282386) and the R2 reduction file (my guessed raw URLs returned 404).
- Lean compilation of any repository mentioned.
- The arXiv listings were searched only through web search, not by a systematic listing of the last few weeks.

## known results
- For fixed G the tree hypothesis is automatic: Chvátal gives R(K_g,T_n)=(g-1)(n-1)+1. The question is therefore whether R(G,K_n)=O(n^2) implies G is Ramsey size-linear.
- Erdős-Faudree-Rousseau-Schelp 1993: connected G with at most v(G)+1 edges is size-linear. Graphs with at least 2v-2 edges are not (their clique Ramsey numbers grow faster than n^2).
- Bradač-Gishboliner-Sudakov line (arXiv 2202.10388 abstract): every subdivision of K4 on at least 6 vertices is size-linear.
- Barría (Preprints.org 202609.2254, unreviewed): every K4-minor-free graph is size-linear. This is a restricted family, not the implication.
- Demin (unreviewed): O(m*sqrt(v)*log m) under the quadratic clique hypothesis; near-linear bounds in v for d-degenerate H; O(m^{2-(2/3)^s}) if deleting s vertices from G leaves a size-linear graph.
- Claimed sufficient clique exponents below 2 (unreviewed): t^{5/4} (issue 1148, attributed to Davis in the Javilop README) and t^{4/3+o(1)} (Javilop).

## failed approaches
- Container-based embedding: Demin claims a random-blowup barrier below which one particular container method cannot go (not verified).
- Degree-scale and vertex-ordering arguments have so far reached only clique exponents 5/4 and then 4/3, not 2.
- Demin's degree-split, containers, subsampling and locally-sparse (Alon-Krivelevich-Sudakov) toolkit leaves a log or sqrt(v) loss, and fails on multi-scale H with a dense core and a large sparse tail.
- Automated Lean reduction attempts (lefttosolve2) have only visibly proved glue or subgoals, leaving the main embedding statement.

## tractability
2

## attack
Target the case Demin identifies as the obstruction: H with a dense core of high-degree vertices and a large sparse tail, in a G-free host on N=Cm vertices. A concrete line is a multi-scale degree decomposition of H, embedding the core first into a set chosen by dependent random choice or a triangle-count-based ordering (as in Javilop's 4/3 argument), then extending through the tail while keeping candidate sets large. The obstacle is that R(G,K_t)=O(t^2), applied hereditarily, only guarantees independent sets of order sqrt(|S|) in the colour-G-free graph. That loses a factor at each degree scale, and existing methods convert it into a sufficient exponent of at most about 1.39 or into extra log or sqrt(v) factors. Any proof must use the G-freeness beyond these independent-set bounds, or find an embedding that does not pay per scale. A disproof would need a G with a proven O(n^2) clique bound that is not size-linear, and I found no candidate for which both can currently be established.
