# Prior art for Erdős Problem 62

## verdict
open

## evidence
- I found no proof, disproof or public claim for the two-graph question, either the chi=4 form or the aleph_0 form, in the leads and searches listed here. This is a bounded search, not an exhaustive one.
- github.com/jrusakie/erdos62-partial-results (updated 2026-12-22) states 'Does not settle the problem' and that the case of two arbitrary aleph_1-chromatic graphs remains open.
- erdosproblemaday.com/report/62 is partial: it covers only pairs of canonical shift graphs, and says the general intersection lemma for arbitrary graphs remains open.
- The Presencis Lean disproof and its Palomar entry (2026-12-21) concern only the large-girth variant: one aleph_1-chromatic host omitting large-girth 4-chromatic graphs. A single host omitting some graphs does not give two hosts with no common 4-chromatic subgraph, so it does not settle the main question.
- google-deepmind/formal-conjectures FormalConjectures/ErdosProblems/62.lean tags erdos_62, the aleph0 variant, both finite-collection variants and large_girth as 'research open'. The large_girth tag predates or has not yet absorbed the Palomar claim: PR 11352 (2026-12-22) is open to link it.
- The lean4human repositories (2026-12-16) restate the question as undecided. In the two I inspected by file tree (partly truncated) I saw no proofs directory, and the targets.json I read gives the state as an open question.
- lefttosolve2/open-math-agents PR 35670 adds only a Lean statement with no proof. The vibemathing repository claims no solution.
- The TheJustinSunPrize (Sidon sets) and 1337isnot1337 issue 1229 (a prime series) leads are unrelated by their titles. The lefttosolve2 batch PR 290386 names other problems in its title. I did not open these.

## not checked
- erdosproblems.com/62 and its comment thread (not opened, per the robots rule). One search summary claimed the site lists #62 as 'PROVED', while mixing it with a question about cycles of length 2^n. I treat this as a likely summarizer mix-up, but did not verify it.
- The PDFs and Lean code in jrusakie/erdos62-partial-results. I read only the README summary, and its claims are unreviewed.
- The Lean statement and proof in the Presencis large-girth repository. Not built or audited.
- The full text of Komjáth–Shelah, 'On Taylor's problem' (arXiv:math/9402213): I read only the abstract, as the PDF could not be rendered. So the definition of K^{n,e} and the exact hypotheses are unverified.
- Erdős's 1987 and 1995 originals, Erdős–Hajnal–Shelah 1974, and Komjáth's 2011 survey.
- Soukup's open-problems handout and slides: not read directly. The wording about them comes from search and report summaries.
- MathSciNet, zbMATH citation chains and social media. Also the later part of the large lean4human file tree, and the fourth lean4human repository (large girth).
- No sources were listed under failed_sources, so there was nothing to retry.

## known results
- Erdős–Hajnal–Shelah (1974): every graph with chromatic number aleph_1 contains all sufficiently long odd cycles. So any two such graphs share a 3-chromatic subgraph.
- Erdős–Hajnal: the finite graphs contained in every uncountably chromatic graph are exactly the bipartite graphs. So no single 4-chromatic graph works for all hosts, and the common graph must depend on the pair.
- Komjáth–Shelah, 'On Taylor's problem' (arXiv:math/9402213), from the abstract: there are countably many classes K^{n,e} such that, under a hypothesis the quoted segments do not show, every lambda^+-chromatic graph of size lambda^+ contains all of K^{n,e} for some (n,e). It is also consistent to have a kappa^+-chromatic graph whose finite subgraphs all lie in such a class.
- Komjáth–Shelah (arXiv:math/0212064) and Lambie-Hanson (arXiv:1902.08177): the smallest n-chromatic subgraph of an aleph_1-chromatic graph can be arbitrarily large (consistently, and in ZFC respectively). So bounded finite searches cannot settle the question.
- Unsigned working report (erdosproblemaday.com): any two canonical finite-order shift graphs on infinite ordered bases share a finite 4-chromatic subgraph. The author claims no novelty.
- Unreviewed, AI-assisted claims (jrusakie repository): the pattern pair 0101/0110 has common finite graphs of every chromatic number, and some mixed patterns are also covered. 010110, 011001 and 011010 are listed as the first open ones.
- Claimed in Lean, not peer reviewed (Presencis, Palomar 2026-12-21): the large-girth variant is false.
- Elementary remark of mine, not from a source and worth checking: the aleph_0 form is equivalent to every pair having common finite subgraphs of every finite chromatic number. Disjoint copies can be found one at a time, because deleting finitely many vertices keeps the chromatic number at aleph_1.

## failed approaches
- The odd-cycle theorem of Erdős–Hajnal–Shelah stops at chromatic number 3. No analogous obligatory structure with chromatic number 4 is known for arbitrary hosts.
- Order-ideal and shift-graph embeddings handle only the canonical shift family. The report says they give no operation on arbitrary ages (the families of finite subgraphs).
- Computing further shift-graph thresholds (|P_5(3)|) is infeasible and would not give the general lemma.
- Bounded finite searches cannot close the problem, since the required common graph can be arbitrarily large.
- The jrusakie notes report that separate extension results do not yield a simultaneous colouring of the whole matching. Their arbitrary-graph case is still unresolved.

## tractability
2

## attack
Test the Komjáth–Shelah obligatory classes pairwise, which is a finite combinatorial problem.

**Step 1.** Read the definition of K^{n,e} in arXiv:math/9402213. Then decide whether any two such classes (n,e) and (n',e') share a graph of chromatic number at least 4. Start with the patterns the jrusakie notes list as open (010110, 011001, 011010), after independently checking their 0101/0110 argument.

**If some pair shares only 3-colourable graphs:** this points to a consistent negative answer. You would still need to show that both witness graphs can exist in one model, since the abstract gives consistency for a class and I have not checked that it works for two at once. That would rule out a ZFC proof of 'yes'.

**If every pair shares a 4-chromatic graph:** this gives a positive answer only where the Komjáth–Shelah dichotomy applies (graphs of size lambda^+ under its hypothesis).

**Obstacle.** A ZFC positive answer must handle hosts of arbitrary size and structure, where no obligatory class is known to exist. The combinatorics of general patterns is also uncontrolled, because one injective homomorphism has to satisfy two different order patterns at once.
