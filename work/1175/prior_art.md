# Prior art for Erdős Problem 1175

## verdict
open

## evidence
- I found nothing that proves or disproves the statement: for every uncountable κ, some λ forces a triangle-free subgraph of chromatic number κ. Verdict is based on searches and summaries; several sources were not read in full.
- Land, 'A sequence-tree obstruction to preserving uncountable chromatic number' (6 Sep 2026; github.com/beetree/math_erdos_740): a ZFC graph with χ=ℵ1 whose triangle-free subgraphs are all countably chromatic. It kills only the witness λ=ℵ1 for κ=ℵ1. The problem lets λ be any larger cardinal. The manuscript, as summarised by the fetch tool, does not treat larger cardinals or mention 1175.
- The GitHub review issue lefttosolve2/open-math-agents#265776 and the merged PR for 'variants.aleph_one' concern only the κ=λ=ℵ1 variant, not the main statement.
- The Yi Yu Zenodo preprints of 1 Dec 2026 (titles retrieved from DataCite; one abstract read, record 24731673) are conditional results: rank, clique-completion, singular-cardinal or beth hypotheses. They are AI-generated and unreviewed, and the one read says the unrestricted problem is unresolved.
- The Erdős Problem a Day report (erdosproblemaday.com/report/1175) labels itself partial and leaves the general case open.
- google-deepmind/formal-conjectures ErdosProblems/1175.lean still marks the main statement open with `sorry`.
- Komjáth–Shelah 1988 (doi:10.2307/2274566) gives only a consistent counterexample at κ=λ=ℵ1, per the secondary summaries read.

## not checked
- erdosproblems.com pages and forum threads 1175, 739 and 740 (excluded by robots.txt).
- Full texts of Komjáth–Shelah 1988, Komjáth's 1988 'Consistency results on infinite graphs', and Komjáth's 2025 survey 'The Erdős–Hajnal Problem List' (only a third-party wiki summary of Problem 45). So I cannot confirm whether any published consistency result rules out every λ for some κ.
- Lambie-Hanson and Soukup, arXiv 2002.02480, Problem 5.8: the PDF was not readable through the fetch tool.
- Zenodo record 24731693 timed out; the abstracts of the other Yu preprints except 24731673 were not read.
- lefttosolve.com variant page returned HTTP 503.
- Land's Lean code was not compiled and the proof was not refereed; I read it only through summaries.
- DataCite retry succeeded for a title query on 1175 (9 of a reported 10 records listed); broader DataCite queries were not run.

## known results
- Erdős–Rado: for every infinite κ there is a triangle-free graph of chromatic number κ. So any graph containing K_κ has a triangle-free subgraph of chromatic number κ, and a counterexample for κ must be K_κ-free.
- Komjáth–Shelah 1988: consistently (with CH) there is an ℵ1-chromatic graph on ω1 whose triangle-free subgraphs are all countably chromatic; K4 can also be omitted. A K4-free graph with χ greater than the continuum contains an uncountably chromatic triangle-free subgraph (as reported in the status.json ledger summary).
- Land 2026 (unreviewed, with Lean formalisations): the ℵ1 obstruction holds in ZFC.
- My own observation, not reviewed: Land's argument appears to work verbatim with injective sequences of length below θ+ into θ. That gives χ=θ+ with every triangle-free subgraph θ-colourable. So for successor κ=θ+, any witness λ must exceed κ. This does not settle the problem.
- Erdős Problem a Day (unreviewed): if G is K_q-free and all its triangle-free subgraphs have χ≤θ (θ infinite), then χ(G)≤beth_{q−3}(θ). So every graph of finite clique number with χ=beth_ω(κ) has a triangle-free subgraph with χ>κ. This gives '>κ', not '=κ'.
- Komjáth 1988 (as cited by that report): 'exactly κ' cannot in general be replaced by descending from 'at least κ' in ZFC, so getting a subgraph of chromatic number exactly κ is a separate difficulty.
- Rödl: the finite analogue holds (large finite χ forces a triangle-free subgraph of large χ).

## failed approaches
- Splitting edges into triangle-free pieces and taking a product colouring: Erdős–Rado partition bounds show this cannot work for any choice of cardinals (per the Erdős Problem a Day report).
- Induction on clique number through local neighbourhood colourings: the bound grows by one exponential per level, so it gives nothing uniform once clique numbers are unbounded or infinite.
- Tree-comparability graphs (Land's type): large chromatic number needs long chains, hence large cliques, which Erdős–Rado then exploits. The injective-label colouring caps χ at θ+ when triangle-free subgraphs are held to θ colours.
- The Zenodo rank-restricted results do not remove their structural hypotheses.

## tractability
2

## attack
1. Disprove in ZFC with a higher-dimensional version of Land's graph. For κ=ℵ1, build graphs of arbitrarily large χ whose triangle-free subgraphs are countably colourable, using K_{ℵ1}-free but unbounded-clique structures: posets that are not trees, iterated sequence trees whose vertices carry towers of functions, or Todorcevic-style walks. The obstacle: an injective countable in-labelling caps χ at ℵ1. A new labelling must allow repeated labels while forcing any monochromatic consecutive pair of chosen edges into a triangle. It also needs a diagonalisation that still defeats arbitrarily many colours.\n\n2. Show a positive answer is not provable. Extend Komjáth–Shelah forcing, or use a class-length or large-cardinal-free iteration, to get for every λ a λ-chromatic graph with no uncountably chromatic triangle-free subgraph. Alternatively force over the generalised Land graphs. This would settle 'must there exist' in ZFC. The obstacle: chain-condition and amalgamation arguments are tied to ℵ1, and the K4-free theorem forces cliques to grow once χ exceeds the continuum. So the hosts need unbounded finite cliques.\n\n3. Unconventional: compactness through the finite case. Read Rödl-type or recent finite Ramsey and dependent-random-choice arguments as a 'local-or-dense' dichotomy, and run it along a continuous chain of elementary submodels (Davies trees) with λ far above κ, say beyond beth_ω(κ) or at a successor of a singular strong limit, using pcf-type club guessing to pick one edge per vertex. The obstacle: finite arguments lose too much per step to survive limits. Even a positive result must then also reach exactly κ, which needs a separate interpolation theorem for triangle-free graphs.\n\nA cheap first step: write out and referee the θ+ generalisation of Land's construction, which would show in ZFC that λ must exceed κ for successor κ.
