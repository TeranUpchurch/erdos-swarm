# Prior art for Erdős Problem 70

## verdict
open

## evidence
- I found no source that proves or refutes c -> (beta,n)^3_2 for all countable beta and finite n. Searches covered the web, arXiv (through search hits) and late-2026 material.
- Ledger entry says 'The full question remains open' and lists only partial or conditional claims: https://erdosledger.com/problems/70
- Left to Solve shows the main theorem unsolved. Open steps include n>=4 for beta above omega*2+1. The merged R1/R2/R3 pull requests are sub-steps or reductions (only PR 338262's page was opened): https://lefttosolve.com/p/Erdos70.erdos_70
- formal-conjectures tags erdos_70 'research open'; its solved variants are special or trivial cases: https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/70.lean
- Yi Yu's Zenodo preprints assume extra hypotheses. The ones opened (24803113, 24733408) say the unrestricted problem remains open. They are AI-reviewed, with no human peer review: https://zenodo.org/records/24803113
- jrusakie/erdos70-real-orders states it does not solve the problem; general colourings with beta >= omega*2+2 and n >= 4 remain open: https://github.com/jrusakie/erdos70-real-orders
- lean4human's 'ContinuumInitialOrdinalTriplePartition' repo shows a target statement but no verified proof or disproof on its page: https://github.com/lean4human/L4H-20261217-003707-A92E-ContinuumInitialOrdinalTriplePartition
- The vibemathing repo is tagged candidate-only and its page claims no solution: https://github.com/vibemathing/problem-um-ep-70-erd-s-problem-70-06cde43b

## not checked
- erdosproblems.com and its comment thread (excluded by robots.txt).
- Jones, 'Even more on partitioning triples of countable ordinals', Proc. AMS 146 (2018): the AMS pages returned 403. Its theorem omega_1 -> (omega*2+1,n)^3 comes from a search summary and the jrusakie README, not from the paper.
- Milner-Prikry 1991 full text. The statement omega_1 -> (omega*2+1,4)^3 comes from search summaries of bibliographic records.
- Fan Chung's problem page (404) and the text of arXiv:1904.07790 (unreadable PDF).
- The Palomar entries, most lefttosolve2 pull requests, most Yi Yu preprints and the jrusakie proof files were not opened. They are judged from titles, ledger summaries or the README.
- I found no survey or recent refereed statement of the current frontier, and no consistency result showing the relation can fail. I did not search MathSciNet or zbMATH.

## known results
- n <= 3 is trivial, so the content starts at n = 4.
- Erdős-Rado 1956, Theorem 31: lambda -> (omega+m, 4)^3 for the order type lambda of the reals.
- Milner-Prikry 1991 (Discrete Math. 95): omega_1 -> (omega*2+1, 4)^3. Since omega_1 <= c, this gives c -> (omega*2+1, 4)^3 for the initial ordinal c. The formal-conjectures variant omega*2 with n=4 is still tagged open but follows from this.
- Jones (Proc. AMS 2007 and 2018): omega_1 -> (omega+m, n)^3 and then omega_1 -> (omega*2+1, n)^3 for all finite n. Hence beta <= omega*2+1 is settled for all n under the initial-ordinal reading. jrusakie reports a repairable gap in the published proof of Jones 2018 Prop. 4.3 (unverified).
- Jones 2008: P -> (omega*2+1, 4)^3 for every partial order P with P -> (omega)^1_omega, which includes the real order type.
- First open case found: (omega*2+2, 4).
- The statement's wording 'ordinal of the real numbers' is ambiguous between the initial ordinal c and the real order type lambda (Erdős-Rado's setting). Under the lambda reading, omega_1 results do not transfer automatically. jrusakie claims a reflection argument that bridges them (unreviewed).
- Under CH the initial-ordinal version is exactly the Erdős-Hajnal question for omega_1. So a ZFC proof must settle omega_1 -> (beta,n)^3 for all countable beta.
- Unreviewed partial claims: all beta for Baire-measurable or Lebesgue-measurable colourings (jrusakie, which calls it probably folklore), and various sigma-ideal or link-regularity hypotheses (Yi Yu).

## failed approaches
- Conditional sigma-ideal, finite-tree and link-regularity criteria (Yi Yu) do not cover arbitrary colourings, and their authors say so.
- Formal and agent efforts (Left to Solve, lefttosolve2) closed only trivial or already-known cases. Several agents returned the problem as too hard.
- A Lean-passing submission for (omega*2,4) was declined as a bounty because it follows from Milner-Prikry 1991: https://conjectures.io/results/81f38614-217d-4eef-aadf-d3fd9d62a8d0
- Uncountable red targets cannot be used as a route: the ledger and search material point to a negative omega_1 relation (attributed to Hajnal, unverified).

## tractability
1

## attack
Do not aim at the full problem. The only concrete target is the first open case, c -> (omega*2+2, 4)^3, ideally through omega_1. One line is to follow Milner-Prikry and Jones: work in a ccc forcing extension with MA and strong pair partition relations, obtain the red set there, and pull the result back to ZFC by absoluteness, using a Jones-style 'wondrous graph' reduction. The obstacle is that the known constructions reach two omega-blocks plus one point. A second point above the second block needs coherence between the two blocks and two later vertices, which I have seen no method provide. Even success would give one countable ordinal, far short of all beta. A disproof would need a colouring of omega_1 triples (under CH or by forcing) with no blue 4-set and no red set of some type beta, and I found no candidate for one.
