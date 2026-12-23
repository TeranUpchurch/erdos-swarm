# Prior art for Erdős Problem 596

## verdict
open

## evidence
- The exact statement asks for a classification of all pairs (G1, G2). I found no source, reviewed or claimed, that gives one.
- Erdős Ledger page for #596 (release of 2026-12-23) lists the problem as Open. It has one accepted partial result, the pair (C4, C6), and two partial reports: https://erdosledger.com/problems/596
- formal-conjectures 596.lean marks the main theorem erdos_596 (answer left unknown) and K4_K3_exceptional_iff as research open. The 'solved' variants cover only particular pairs or finiteness/Folkman facts: https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/596.lean
- The Erdős Problem a Day report (AI working report, 2026-07-27) claims a classification for G1 = C4 only and says the problem for arbitrary G1 remains open: https://www.erdosproblemaday.com/report/596
- A full classification must decide the pair (K4, K3), which is Erdős Problem 595. Shelah showed a K4-free graph that forces a monochromatic triangle under every countable edge colouring is consistent. Existence in ZFC is reported open (Komjáth problem list as summarised by a secondary wiki, and a recent GitHub research note): https://github.com/1337isnot1337/solved-conjectures/issues/1090
- The lefttosolve2 pull requests seen in status.json are named after variants, reductions or proof shortenings. I opened only #340060, whose page shows a title and no statement. The vibemathing repo front page claims no solution.

## not checked
- erdosproblems.com (excluded by rule).
- Primary texts: Erdős 1987, Erdős–Hajnal 1967, Nešetřil–Rödl 1975 and 1987 (including Theorem 7.2), Shelah 1989, and Komjáth, 'The Erdős-Hajnal Problem List', Bull. Symb. Logic 31 (2025). The Shelah and Komjáth statements here come from secondary summaries.
- Reiher, 'Graphs of large girth' (arXiv:2403.13571): the PDF could not be converted to text.
- Contents of the lefttosolve2 batch PRs and lefttosolve.com variant pages, the other lefttosolve2 PRs apart from #340060, and the subfolders of the vibemathing repo.
- Whether the C4 classification, or the type-graph argument in the attack section, already appears in the literature.
- No systematic search of MathSciNet, zbMATH or forward citations. failed_sources was empty, so there was nothing to retry.

## known results
- (C4, C6) is exceptional. Nešetřil–Rödl give, for every n, a C4-free graph that is n-colour Ramsey for C6. Erdős–Hajnal: every C4-free graph is a countable union of forests. This disproved the Erdős–Hajnal guess that no exceptional pair exists.
- Claimed in an AI working report, not independently reviewed: for G1 = C4 and finite F, (C4, F) is exceptional exactly when F contains no C3 or C4 and contains P4 (that is, F is not a star forest).
- (K4, K3): the finite side holds (Folkman; Nešetřil–Rödl). Shelah: it is consistent that countable escape fails, so exceptionality cannot be proved in ZFC, assuming that consistency result. Whether ZFC refutes it outright is Problem 595 and is open.
- Related ZFC fact (Hajnal, per a search summary): for finite F and any number of colours μ there is H with H → (F) on edges. It does not by itself control which subgraphs H avoids.
- My own observation, not from a source: if G1 is not bipartite and G2 is bipartite, the pair is not exceptional, because a large complete bipartite graph is G1-free and Erdős–Rado gives a monochromatic copy of G2 under any countable colouring.

## failed approaches
- The original Erdős–Hajnal expectation that there are no exceptional pairs is false, witnessed by (C4, C6).
- The C4 method (countable decomposition into forests) depends on G1-free graphs having countable colouring number. It works for bipartite G1 and gives nothing for non-bipartite G1.
- For (K4, K3), a ZFC proof of exceptionality is ruled out by Shelah's consistency result. A ZFC construction of the forcing graph has not been found. The GitHub note reports only partial obstructions concerning Shelah's graph.
- The finite side for general G1 is a restricted Ramsey question with no general criterion that I found.

## tractability
1

## attack
The score of 1 is for the full problem: any complete classification must decide (K4, K3), which is Problem 595, an old Erdős–Hajnal prize question. Partial classifications look much more reachable, so a solver should be aimed at a stated subfamily.

1. Bipartite G1. Here G1-free graphs have countable colouring number, so they split into countably many forests. Countable escape then holds whenever G2 is not a star forest. The problem becomes purely finite: for which (G1, G2) do G1-free n-colour Ramsey graphs for G2 exist for every n? Try G1 = C6 or K_{2,3}, or finite families of even cycles. The positive tools are partite-construction and girth Ramsey theorems (Reiher–Rödl). The negative tool is a bounded colouring built from how copies of G2 can overlap inside a G1-free graph; SAT search on small hosts can suggest which side is true. Obstacle: keeping the host G1-free when G1 contains cycles that the amalgamation itself creates.

2. Non-bipartite G1, using type graphs (the unconventional line; my own sketch, unreviewed). Take an uncountable type graph, such as a shift or Specker-type graph, and apply Erdős–Rado to the edge colouring. A homogeneous set gives a monochromatic copy of the finite type graph, in ZFC. So (G1, G2) is not exceptional if some single-type graph is G1-free and contains G2. Example: the shift graph is triangle-free and contains the 5-cycle (0,1),(1,2),(2,3),(3,4),(1,3), so (K3, C5) is not exceptional. The task is to classify which pairs of odd cycles, or of small graphs, are settled this way; this can be searched by computer over order types. Obstacle: type graphs containing a triangle appear to contain large cliques (not checked), so this probably cannot reach (K4, K3).

3. Matching consistency results. For the pairs that line 2 misses, check exactly which forbidden-subgraph classes Shelah's and Hajnal–Komjáth's forcing methods preserve. This would show which pairs cannot be proved exceptional in ZFC. Obstacle: it yields consistency statements only, so it does not decide those pairs in ZFC, and the original papers need to be read first.
