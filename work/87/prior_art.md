# Prior art for Erdős Problem 87

## verdict
open

## evidence
- Erdős Problem a Day report (https://www.erdosproblemaday.com/report/87, 2026-07-26) labels itself PARTIAL and says both full asymptotic questions remain open. It gives only a √2-base lower bound, a fixed-ε consequence for ε > about 0.628, a finite reduction and small cases.
- lefttosolve.com/p/Erdos87.erdos_87.parts.i shows the first question as open with no verified solution. Its reductions R1 and R2 each have H1 proved and H2 open (R1.H2, R2.H2).
- lefttosolve.com/p/Erdos87.erdos_87.parts.ii shows the c>0 question as open with no verified solution and one reduction step still open.
- The diff of merged PR 115209 (parts.i.R2) defines H1 and H2 only as hypotheses, and `main : H1 → H2 → target` is a conditional reduction. H2 is essentially the whole problem restated with ratios (j+1)/(j+2).
- The diff of PR 125121 (parts.ii.R2) is also conditional. Its H2 asks for the c>0 statement for connected, K_k-free, sparse-subgraph, few-vertex graphs, so it is a reduction and not a solution.
- PRs 332252 (parts.i.R1.H2.R2.H1) and 327713 (parts.ii.R1.H1) are named as sub-subgoals. Their pages do not claim the root theorem.
- The GitHub repo vibemathing/problem-um-ep-87-... describes itself as candidate-only research on an open problem, with no accepted result.
- mathattempts.pages.dev/erdos/87 lists an unreviewed GPT-5.2 Pro / Deep Research 'candidate solution' (N. Somani, GPT-Erdos, pending) and two LLM Hunter attempts marked wrong or unresolved. The page does not show what the candidate argues or whether it claims the full problem. This is the one unresolved caveat to the 'open' verdict.
- The teorth/erdosproblems AI-contributions wiki, as summarised by the fetch tool, has no row for #87.
- An article listing OpenAI's release of 23 Erdős proofs does not include #87.
- Several web and arXiv searches found no paper proving or disproving either statement, or implying one.

## not checked
- erdosproblems.com, including its comment thread and references (excluded by robots.txt).
- The content of the GPT-Erdos / Somani candidate writeup for #87: I could not locate the file or link. Someone should read it before relying on 'open'.
- Fan Chung's Erdős problem page on this question returned 404 on direct fetch; only a search snippet of it was seen.
- The Lean descendants under R1.H2 and the large batch PRs in lefttosolve2/open-math-agents were not opened individually. I relied on the lefttosolve.com status pages.
- Fetches were summarised by a small model, so Lean quotations and wiki absence were not verified against raw text.
- MathSciNet, zbMATH, citation graphs and non-arXiv journal literature.
- The proofs in the recent upper-bound preprints (Gupta et al. was seen as an abstract only; Chen-Fan-Wang is dated 2026-12-03).

## known results
- Trivial probabilistic bound: a k-chromatic G contains a subgraph with minimum degree at least k-1, so a first-moment argument gives R(G) > about 2^((k-1)/2). The base is √2.
- Combined with an upper bound R(k) ≤ B^(k+o(k)), the first question holds for every fixed ε > 1 - √2/B. The report uses B = 4e^(-0.14/e), about 3.80 (Gupta-Ndiaye-Norin-Wei, arXiv:2407.19026), giving ε > about 0.628.
- My own arithmetic, not stated in any source seen: the newer preprint bound R(k,k) ≤ 3.4451^k (Chen-Fan-Wang, arXiv:2612.04894, unreviewed) would improve this to ε > about 0.590.
- Erdős originally conjectured R(G) ≥ R(k). This is false for k=4: the wheel W6 has R=17, while R(K4)=18 (Faudree-McKay 1993).
- The report claims min R(G) = 17 over 4-chromatic G, relying on Faudree-McKay's computation. It also claims that testing R(G) ≥ T reduces to connected edge-k-critical graphs on at most ⌈(T-1)/(k-1)⌉ vertices.
- Related but different: chromatic Ramsey numbers (arXiv:2409.07535) do not settle this question.

## failed approaches
- A union bound using only edge density cannot beat base √2. The report gives K_(k-3) ∨ C5, an edge-k-critical graph with edge density about k/2, as the example.
- Exhaustive SAT for k=5 is infeasible: the report estimates about 870 GB for the CNF, and its probes at N=26 and N=30 were inconclusive.
- Formal-proof agent swarms on lefttosolve have produced only conditional reductions, with the core hypotheses left open and tasks repeatedly returned as 'too hard'.

## tractability
1

## attack
The only line that avoids determining the growth rate of R(k) is a relative transfer. Start from an extremal two-colouring with no monochromatic clique on (1-o(1))k vertices, or on k vertices, and modify it into a colouring on (1-o(1))^k R(k) vertices with no monochromatic copy of any k-chromatic G. A G that is critical and has no large clique is the case to handle.

The obstacle is that excluding cliques does not control the chromatic structure of a colour class. Colour classes of near-extremal Ramsey colourings have huge chromatic number, so blow-up or homomorphism arguments do not block G. No known technique compares R(G) with R(k) for sparse-looking k-critical G beyond the √2^k random bound, while R(k) itself is only known to lie between about √2^k and 3.4^k to 3.8^k.

A more modest target is an exponential improvement over √2 that holds uniformly for all k-chromatic G. That would lower the ε threshold but would not solve the problem.
