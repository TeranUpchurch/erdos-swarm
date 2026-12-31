# Prior art for Erdős Problem 568

## verdict
open

## follow-up on triangle-rich hosts and two-part cores

- [Lubotzky, Samuels and Vishne, Sections 2 and 4](https://arxiv.org/pdf/math/0406217) provide the building links and the simply transitive lattice used in Theorem 36. The separate CAT(0) metric argument checks the forbidden graph in the building before taking a locally injective finite quotient. The regular progression hypergraph is the Behrend–Ruzsa–Szemerédi method with a fixed larger number of roles.
- [Bradač, Gishboliner and Sudakov](https://people.math.ethz.ch/~lgishboli/Ramsey_sizelin.pdf) supply the bipartite-target regularization and codegree split. Theorem 37 changes the poor-pair threshold using locally sparse independence and includes bounded-back-degree tails inside the two target parts.
- The [Erdős Problem a Day report](https://www.erdosproblemaday.com/report/568) and [Open Proof Network](https://openproofnetwork.org/problems/erdos-568/) continue to give an open main statement. The local checker again could not reach its network sources, and the indexed paper and repository searches did not find a solution. [Wigderson's minimal non-size-linear result](https://ywigderson.math.ethz.ch/math/static/RamseySizeLinear.pdf) is an existence argument from a dense source with a superquadratic clique lower bound, and it does not verify the quadratic hypothesis for a minimal subgraph.

## follow-up on unequal quotient parts

- [Bollobás and Scott, Exact Bounds for Judicious Partitions of Graphs, Theorem 2](https://people.maths.ox.ac.uk/~scott/Papers/bipartitions.pdf) give the unweighted two-part bound with prescribed shares. Lemma 32 extends that argument to edge weights in \([0,1]\) and iterates the resulting bound. Theorem 33 uses background weights to bound the size and edge count of each anchor part simultaneously.
- The high-girth hypergraph ingredient in Proposition 35 is the standard Erdős–Hajnal alteration, as in the [high-girth hypergraph lecture notes](https://kostochk.web.illinois.edu/math581/581Lec17-F23.pdf#page=5). The argument retains the stronger property that every fixed-fraction set contains a hyperedge and uses the book graph on each hyperedge.
- The [Left to Solve main statement](https://lefttosolve.com/p/Erdos568.erdos_568) and the [Erdős Problem a Day working report](https://www.erdosproblemaday.com/report/568) continue to list the full problem as open. The local checker still returned UNKNOWN because direct network calls failed. The attempted quotient closure applies to a class of red hosts and does not change that status.

## follow-up on the arbitrary-target bounds

- [Erdős Problem a Day](https://www.erdosproblemaday.com/report/568) still reports the \(K_4^*\) case as part of the open problem. The [Formal Conjectures issue](https://github.com/google-deepmind/formal-conjectures/issues/797) supplies the statement. The local status checker again could not reach its network sources. Fresh indexed searches of papers, GitHub and X returned no full resolution.
- [Kang, Kim and Zhang](https://arxiv.org/abs/2612.33206) give the degree-product packing theorem used for the conditional bound. The protected-pool ordering verifies its ordinary packing hypotheses before the highest-degree vertices are assigned. The searches for the new logarithmic bounds in Theorem 29 and the transfer exponents in Corollary 30 returned no matching statement.

## follow-up on Cayley hosts and codegrees

- The [Erdős Problem a Day working report](https://www.erdosproblemaday.com/report/568) and the [Open Proof Network entry](https://openproofnetwork.org/problems/erdos-568/) report partial progress and an open main statement. A fresh indexed X search for the problem number and Ramsey terminology returned no relevant resolution. Live X search previously required sign-in.
- [Cores of Cubelike Graphs, Section 2.2](https://arxiv.org/abs/1808.02051) uses the conjugation-invariant meaning of normal Cayley graphs. Theorem 25 states the connection-set assumption explicitly because the term also has another meaning. The paper is a reference for the symmetry, and the Ramsey argument uses that symmetry together with uniqueness of the diamond spine.
- [Bradač–Gishboliner–Sudakov, Sections 3 and 4](https://people.math.ethz.ch/~sudakovb/ramsey-size-linear-graphs.pdf) use lower-degree portions of neighborhoods and counts of low-codegree pairs or triangle edges. Theorem 27 adapts this averaging to quantitative host bounds for arbitrary targets. The sources checked did not show the Cayley sampling statement or the constant-common-codegree consequence.

## follow-up on packing, two-part targets, and finite geometry

- The [Open Proof Network entry](https://openproofnetwork.org/problems/erdos-568/) and the [Erdős Problem a Day report](https://www.erdosproblemaday.com/report/568) still give no accepted resolution. The latter records that the order-five case reduces to \(K_4^*\).
- [Kang, Kim and Zhang, Theorem 1.3](https://arxiv.org/abs/2612.33206) permits an absolute logarithmic gain in degree-product packing once all neighborhoods of one factor have bounded fractional chromatic number. A \(C_4\)-free link qualifies, giving Theorem 21.
- The proof of [BGS Theorem 3](https://people.math.ethz.ch/~lgishboli/Ramsey_sizelin.pdf) uses bipartiteness only in the many-poor-pairs case. Theorem 24 replaces that embedding step using the closure of high-degree seeds. Targeted searches did not locate the resulting \(O((1+d)m)\) bound for partitions into two \(d\)-degenerate target parts.
- The [Mattheus–Verstraëte construction](https://cris.vub.be/ws/portalfiles/portal/115825623/Mattheus_Verstraete_with_adjustment.pdf) forbids \(K_4\) by the absence of O'Nan configurations and independent bipartitions of the point cliques. Proposition 23 tests the same construction against \(K_4^*\), which arises from a different configuration. Standard ovoids for the Hermitian generalized quadrangle are surveyed in [On ovoids of the generalized quadrangle \(H(3,q^2)\)](https://cage.ugent.be/geometry/Files/441/Ovoids.pdf).

## follow-up search on the ordered-core bound

- [The public Left to Solve entry](https://lefttosolve.com/p/Erdos568.erdos_568) still shows no result for the main problem. The direct local status checker again gave UNKNOWN because its outbound network calls failed. See the separately verified live Ledger record in the previous refresh below.
- The [BGS paper](https://arxiv.org/abs/2202.10388) supplies the bipartite-target case used for the bipartite-core consequence of Theorem 20. [Yi Yu's mixed ordering preprint](https://aixiv.online/abs/2612.00276) concerns \(K_{3,3}\) as the forbidden graph. A [GitHub file named candidate solution for #567](https://github.com/neelsomani/gpt-erdos/blob/main/data/solutions/567/candidate_solution.md) explicitly reports that the general cases remain open. The searches did not locate the additive \(K_4^*\) bound in Theorem 20 or the canonical tip-pool construction in Theorem 19.

## status and literature refresh, 2026-12-24

- The local status checker returned UNKNOWN because its direct network calls failed. The last saved run, at 00:14 UTC, returned CLEAR. The [live Erdős Ledger record](https://erdosledger.com/api/problems/568) opened in the browser with status open and an empty claims list, release date Dec 24. The [Erdős Problem a Day problem entry](https://www.erdosproblemaday.com/problem/568), [Formal Conjectures statement on GitHub](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/568.lean), [Left to Solve](https://lefttosolve.com/p/Erdos568.erdos_568), [Thesis](https://thsis.org/problems/erdos-568) and [Open Proof Network](https://openproofnetwork.org/problems/erdos-568/) give no full resolution. The GitHub Lean file has a sorry at the main statement.
- Left to Solve shows an open embedding step under R1. [GitHub PR 336907](https://github.com/lefttosolve2/open-math-agents/pull/336907), merged on Dec 23, concerns R2.H1. Its page gives no main proof. [Solved Conjectures issue 1148](https://github.com/1337isnot1337/solved-conjectures/issues/1148) explicitly says the quadratic case remains unresolved and records a released claim.
- The [Erdős Problem a Day working report](https://www.erdosproblemaday.com/report/568) reduces to connected targets of minimum degree at least two and isolates \(K_4^*\) as the remaining test on at most five vertices. [ProofXiv's #567(iii) report](https://proofxiv.org/problems/erdos-problem-567-erdos-567-parts-iii) independently identifies the nonbipartite targets and the gap between clique exponents \(2\) and \(5/2\).
- [Bradač–Gishboliner–Sudakov, Section 6](https://people.math.ethz.ch/~sudakovb/ramsey-size-linear-graphs.pdf#page=17) proves the \(O(t^{5/2})\) upper bound by counting diamonds. [Barría's November preprint](https://www.preprints.org/manuscript/202611.0216) still tabulates \(O(t^{5/2})\) for the graph6 entry D]w, the 5-vertex \(K_4^*\). Theorem 15 in partial.md applies the [Alon–Krivelevich–Sudakov coloring theorem](https://people.math.ethz.ch/~sudakovb/sparse.pdf) at both counting levels to save a factor \((\log t)^{5/2}\).
- The exact problem/title and subject searches included web-indexed arXiv, Zenodo, MathOverflow, GitHub, aiXiv, ProofXiv and X/Twitter results. Direct X live search redirected to sign-in. Indexed [posts from Barría](https://www.nitter.gq/ai_gonchi) describe the \(K_4\)-minor-free family and the 49-graph computation. Those papers leave the \(K_4^*\) and #568 questions open. No indexed X result claimed a resolution.
- The browser retrieved [Daniil Demin's Dec 11 Zenodo preprint](https://zenodo.org/records/25081176). Read the LaTeX and README as text from its public ZIP, including the \(H_5\) section and the container obstruction. The preprint proves/claims \(O(t^3/(\log t)^3)\) for \(R(H_5,K_t)\), \(O(m^{3/2}/(\log m)^{3/4})\) unconditionally for arbitrary \(H\), and \(O(m^{4/3})\) under the quadratic premise. Its logarithmic saving for actual clique sources concerns \(R(K_r,H)\). Its single-scale blowup gives a lower bound on the size of sparse induced reservoirs. Theorems 16 and 18 obstruct actual embeddings through a multiscale target. The sources checked did not show the bounds from Theorems 15 and 17, although priority beyond this search remains open.
- The [November preprint on #566](https://hexagonmath.org/pdf/2611.00786v1#page=1) gives an exponential lower bound against cliques for its example graph, which fails the premise of #568.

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
