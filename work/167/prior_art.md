# Prior art for Erdős Problem 167

## verdict
open

## evidence
- The statement is exactly Tuza's conjecture (τ(G) ≤ 2ν(G) for all finite graphs). I found no proof or disproof of it, reviewed or unreviewed.
- The Erdős Ledger page (https://erdosledger.com/problems/167) calls it open. Its listed reports are partial results, weaker universal bounds, finite checks or formalizations.
- An arXiv search for 'Tuza triangle', newest first, showed 50 of 51 results. None of those 50 abstracts, as summarised by the fetch tool, claims the full conjecture either way. December 2026 items are 2612.12882 (factor 8/3) and 2612.26692 (complete 4-partite graphs, submitted 13 Dec).
- The hexagonmath, Zenodo and GitHub split-graph leads are restricted, according to the Ledger summaries. That includes Hicks's claim for every split graph, which is not a claim for all graphs.
- Zenodo records seen have restricted titles or text, even those titled 'Unconditional Resolution' (ν=4 only) or 'All Graphs' (ν≤5 or ν≤6, or co-chain graphs only).
- The lefttosolve2 Lean file reductions/erdos-167.R2.H2.R1.lean (PR 289695) is a conditional reduction H1 → H2 → target, with both hypotheses assumed (https://github.com/lefttosolve2/open-math-agents/pull/289695). I did not open the other lefttosolve2 PRs.
- The formal-conjectures PR 10444 proves only τ ≤ 3ν and the K4 example.
- People are working on it publicly. ProgramComputer/open-math-research issue 343 (https://github.com/ProgramComputer/open-math-research/issues/343) states a full proof or disproof as its aim, with the conjecture marked 'active'; what it reports are bounded-degree partial results. I did not count this as a reservation, since it is a tracker in the project's own repository. A stricter reading of the reservation rule could count it.
- the-omega-institute/trureturing issue 9524 (https://github.com/the-omega-institute/trureturing/issues/9524) says it does not expect to settle the conjecture.

## not checked
- erdosproblems.com, including its comments and any 'working on this' reservations (excluded by robots.txt).
- Full proofs of any paper or preprint. I relied on abstracts and tool-generated summaries, and verified no claimed result.
- The Zenodo result pages were truncated at about 100,000 characters, so later records were not read.
- One of the 51 arXiv search hits was not shown.
- The hexagonmath PDFs, the airr.science paper, zenodo.org/records/25323031 and the split-graph repositories were not opened; their scope comes from the status.json and Ledger summaries.
- The lefttosolve2 PRs other than the one file in PR 289695.
- status.json lists no failed sources, so there was nothing to retry.

## known results
- Trivial bound: τ ≤ 3ν.
- Haxell 1999: τ ≤ (66/23)ν for all graphs.
- Wang 2026 (arXiv:2609.13831, preprint, reports a Lean formalization): τ ≤ (165/59)ν.
- Yi 2026 (arXiv:2608.23010, preprint): another improved general bound via 2-colorable triangle families.
- Vuong, 8 Dec 2026 (arXiv:2612.12882, unreviewed): τ ≤ (8/3)ν for all graphs. This is the best claimed general bound I found.
- Krivelevich 1995: the fractional versions τ ≤ 2ν* and τ* ≤ 2ν; the conjecture for K3,3-subdivision-free graphs, which includes planar graphs (from background knowledge, not rechecked here).
- Puleo (arXiv:1308.2211): holds for maximum average degree below 7.
- Gupta (arXiv:2608.06538, preprint): maximum degree ≤ 7. Kandasamy (arXiv:2610.15269, preprint, computer-assisted): maximum degree ≤ 10.
- Tsujimura (arXiv:2611.11128, preprint): holds under limits on triangles per edge and maximum average degree ≤ 25/2.
- Liu–Zeng (arXiv:2610.15539, preprint): dense graphs under an edge-count condition.
- Chen–Hu (arXiv:2612.26692, preprint): τ ≤ (6/5)ν for complete 4-partite graphs on at least 6 vertices.
- Split graphs: several special cases, and an unreviewed claim by Hicks for all split graphs (hexagonmath 2612.03200).
- The constant 2 cannot be lowered: equality at K4 and K5, and asymptotically tight for dense families (arXiv:1408.4870).
- An exhaustive census reports the inequality for all graphs on at most 10 vertices (https://erdosproblemaday.com/report/167). Zenodo preprints by Ma claim it for ν ≤ 6 (unreviewed).

## failed approaches
- Local reducibility templates at maximum degree 8 (trureturing issue 9524): single-triangle and two-triangle templates each covered 0 of 266 hard residual graphs. A naive K4 reduction has a counterexample. K4-dense links were 92.1% of the hard cases.
- Degree-11 local reductions (ProgramComputer issue 343): singleton reductions can fail, and 18-, 27- and 29-vertex obstructions defeat particular reduction rules. No uniform local reduction has been found.
- Extending the degree-bounded method: it relies on growing finite case enumerations and gives nothing for unbounded degree.
- Packing-exchange and coloring arguments (Haxell, Wang, Yi, Vuong) have moved the general constant only from 2.87 to a claimed 2.67, still well above 2.
- Fractional relaxation (Krivelevich) gets factor 2 on one side only and does not give the integral inequality.

## tractability
1

## attack
Do not attempt the full conjecture: it has been open since 1981, is heavily worked, and I see no new idea that reaches factor 2. The most concrete line is to take Vuong's argument (a maximum packing plus two lexicographically chosen auxiliary packings, five covers, a weighted sum), first check it, then add further covers or auxiliary packings and use an LP over the local configuration types to see whether the constant can drop below 8/3. That would be a partial result, not a solution. The obstacle to reaching 2 is that K4 and K5 are tight and leave no slack for local exchange, while dense near-extremal families with τ close to 2ν rule out any method that only works with a constant margin. A counterexample search on small graphs is also unpromising, given the census through 10 vertices and the bounded-degree results.
