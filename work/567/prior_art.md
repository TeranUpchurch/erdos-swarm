# Prior art for Erdős Problem 567

## verdict
open

## evidence
- I found no full proof or disproof, claimed or reviewed, for any of Q_3, K_{3,3} or H_5. This rests on the searches and pages listed here.
- Bradač–Gishboliner–Sudakov, arXiv:2202.10388 (read through an ar5iv summary): for H_5 = K_4 with one edge subdivided, R(H_5,F)=O(e(F)) only for bipartite F. They note R(H_5,K_n)=O(n^{5/2}) and hope to reduce the exponent to 2. https://ar5iv.labs.arxiv.org/html/2202.10388
- Demin, Zenodo 25081176 (2026-12-11): the claimed bounds for all three graphs are superlinear, and the sharper ones are conditional on R(G,K_n)=O(n^2). https://zenodo.org/records/25081176
- Yi Yu, Zenodo 24698563 (Q_3) and 24698805 (K_{3,3}) (2026-11-30): linear bounds only for restricted classes of H. Both say the full problem remains open and are AI-reviewed only. https://zenodo.org/records/24698563 https://zenodo.org/records/24698805
- Javilop/erdos-567-subdivision: for H_5, linear bounds only for restricted targets and O(m^{5/4}/log^{5/2}(2m)) in general. It says none of the three questions is settled.
- lefttosolve/open-math-agents PRs: the diffs of #228098, #237801 and #294230 are Lean reductions that leave a core hypothesis H2 unproved. The lefttosolve.com page for part (iii) shows no verified solution.
- Erdős Problem a Day report on #567: partial only (exact values against matchings nK_2). It states that the arbitrary-target problem remains open. https://erdosproblemaday.com/report/567
- A search result reports that Hng–Ji–Lamaison (arXiv:2603.25453, March 2026) lists K_{3,3} size-linearity as open. The abstract page I fetched does not show this.
- GitHub issue 1337isnot1337/solved-conjectures#1574 (December 2026): work on K_{3,3} with no proof or disproof. The claim was released and the label set to claim-released on 2026-12-14.

## not checked
- erdosproblems.com, not opened per the rules.
- The full text of arXiv:2202.10388: PDF rendering failed, so statements come from small-model summaries of ar5iv and search snippets. Confirm the O(n^{5/2}) remark for H_5 against the PDF.
- conjectures.io result 145e01a5 (HTTP 522). The status.json ledger text says it used size Ramsey numbers and did not resolve the question.
- Most lefttosolve PR diffs, including the later R1.H2.R2 and R4 ones and the batch PRs. I sampled three, so a later chain closing every H2 is not ruled out from the diffs, though the part (iii) page shows no verified solution. I did not check the pages for parts (i) and (ii).
- Yi Yu records 24701922, 24701886, 24701842 and 24701824 were judged from their titles. They state conditions on the target H, so they are restricted results.
- The vibemathing repository's internal folders.
- No proofs or Lean files were verified or compiled.
- I found no dedicated source for the best bounds on R(K_{3,3},K_n) and R(Q_3,K_n), or any paper after 2022 improving R(H_5,K_n).

## known results
- Erdős–Faudree–Rousseau–Schelp (1993): connected G with e(G) ≤ v(G)+1 is Ramsey size-linear, and G with e(G) ≥ 2v(G)−2 is not. All three graphs fall in between.
- Taking H=K_n shows that a positive answer requires R(G,K_n)=O(n^2). I found no proof of this for any of the three graphs.
- H_5: linear against bipartite H (Bradač–Gishboliner–Sudakov). R(H_5,K_n)=O(n^{5/2}) is noted there.
- Every subdivision of K_4 on at least 6 vertices is Ramsey size-linear (same paper), so H_5 is the one subdivision left.
- Connected G with e−v ≤ 4 has R(G,K_n)=O(n^3) (same paper). This applies to K_{3,3} and Q_3.
- Claimed, unreviewed (Demin): for general H, O((m/ln m)^{5/4}) for Q_3, O((m/ln m)^{3/2}) for K_{3,3} and O(m^{3/2}/(ln m)^{3/4}) for H_5. The repository bound of O(m^{5/4}/log^{5/2} m) for H_5 is stronger.
- Claimed, unreviewed: linear bounds when H meets degeneracy or cross-degree conditions (Yu; Javilop).
- Balister–Schelp–Simonovits: path-extension criteria for size-linearity. They do not cover these three graphs.

## failed approaches
- Extremal-number route: size-linearity follows from ex(n,G)=O(n^{3/2}) up to logs. It cannot work for K_{3,3}, where ex is Θ(n^{5/3}). It stalls for Q_3, where the best upper bound is O(n^{8/5}).
- The Bradač–Gishboliner–Sudakov embedding lemma for H_5 needs a bipartite target, and no non-bipartite version is known.
- Greedy and local-repair embeddings (Yu, Javilop) reach linearity only when H has degeneracy or degree about m^{1/3} to m^{2/5}, with log gains.
- K_{3,3} counterexample attempts using projective norm graphs, shifted norm graphs and linear quotient graphs over F_2 were reported to have independent sets too large (issue #1574, unreviewed).
- Plain random or deletion lower bounds give at most about n^2 up to logs for these graphs, since their 2-density is at most 2. So they cannot disprove linearity against cliques.

## tractability
2

## attack
These are suggestions that I have not tested.

1. Disprove the H_5 case with an algebraic construction (the unconventional line). Aim for R(H_5,K_n) ≥ n^{2+c}, which would give a negative answer to the problem as stated. Adapt the Mattheus–Verstraëte method: take a graph built from a unital or other incidence geometry as a union of cliques, replace each clique by a random bipartite or other sparse gadget, then sample and count independent sets. H_5 contains two triangles sharing an edge, plus a two-edge path joining their tips. The geometry's forbidden configurations might exclude every way of spreading this across cliques.
Obstacle: every distribution of H_5's edges over the cliques must be excluded, and the host must still have few independent sets. I don't know of a geometry that does both.

2. Prove the clique case first: R(G,K_n)=O(n^2), starting with Q_3 or H_5. This is necessary for the full statement. For Q_3, greedy handles degree up to about N^{1/2} and ex(N,Q_3)=O(N^{8/5}) caps the average degree at N^{3/5}, so only that window remains. In a Q_3-free graph, each neighbourhood avoids Q_3 minus a vertex, and pairs of neighbourhoods span restricted bipartite graphs. Dependent random choice or container methods could exploit this.
Obstacle: a polynomial gain is needed, and Shearer-type local sparsity arguments give only logarithms. Success would still leave general H.

3. Computer search for a K_{3,3} or H_5 obstruction, using SAT or local search over Cayley graphs on F_q^k and other groups, with forbidden G in red and sparse non-clique targets H in blue. Look for families whose independence numbers or blue embedding failures scale better than n^2.
Obstacle: small cases cannot show asymptotics, so the search is only useful for spotting an algebraic pattern to prove. The obvious norm-graph families are reported not to work.
