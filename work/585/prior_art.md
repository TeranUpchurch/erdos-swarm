# Prior art for Erdős Problem 585

## verdict
answered_or_claimed

## evidence
- Xiaolin Wang and Guangmiao Yu, 'A Solution to Erdős's Problem on Edge-Disjoint Cycles', Hexagon preprint 2612.05410v1, dated 2026-12-21: https://hexagonmath.org/abs/2612.05410v1. The abstract says they resolve the problem: the threshold for k pairwise edge-disjoint cycles on the same vertex set is Θ(k² n log log n) for every fixed k≥2 as n→∞. For k=2 this is the order of magnitude the statement asks for.
- The claim is unreviewed. The authors' provenance statement says the proof was developed with ChatGPT, is not formally verified, and has been only partly checked and understood by a human. The page shows one version and no comments or errata. An unreviewed claim still counts as answered_or_claimed.
- The PDF metadata title differs from the listing title ('Edge-Disjoint Cycles on a Common Vertex Set at the Regular Subgraph Threshold'): https://hexagonmath.org/pdf/2612.05410v1. The Ledger lead dated 2026-12-21 describes the same claim as an upper threshold C k² n log log n, with n large in terms of k, matched from below by Proposition 1.6 of Chakraborti et al.
- The lower bound of order n log log n was already known (Pyber–Rödl–Szemerédi graphs with no 4-regular subgraph), so the claimed upper bound would close the question up to a constant factor. It does not give the exact extremal number.
- The other leads I saw or that status.json summarises are partial: the formal-conjectures entries cover the earlier published bounds, and the Zenodo, GitHub and Erdős Problem a Day items cover small values, constructions or special cases. Search summaries still call the problem open, apparently because they have not picked up the 21 December preprint.

## not checked
- The body of the Wang–Yu paper. The PDF could not be rendered or converted to text here, so I read only its abstract, listing metadata and PDF metadata, not the theorem statements or the proof.
- Whether the proof is correct, and whether anyone has reviewed or disputed it. I found nothing either way, and my web searches did not index the preprint.
- erdosproblems.com was not opened, as instructed. One search summary quoted its status as open; I did not rely on this.
- The Zenodo records, the lefttosolve2 and vibemathing GitHub items and the other small-result repositories were not opened; I relied on the status.json summaries.
- Proposition 1.6 of Chakraborti et al. and the original Pyber–Rödl–Szemerédi and Erdős papers were not read directly.
- No systematic listing of recent arXiv submissions; only web searches. arXiv ID 2612.05410 is an unrelated speech paper, so the number is Hexagon's own.

## known results
- Claimed, unreviewed (Wang–Yu, 2026-12-21): the threshold is Θ(k² n log log n) for fixed k≥2, so Θ(n log log n) for the Erdős question.
- Pyber–Rödl–Szemerédi (1995): there are n-vertex graphs with Ω(n log log n) edges and no 4-regular subgraph, hence no two edge-disjoint cycles on the same vertex set.
- Chakraborti–Janzer–Methuku–Montgomery (arXiv:2404.07190, Adv. Math. 2025): n·(log n)^{O(1)} edges force k edge-disjoint cycles on the same vertex set. This is the best upper bound I found apart from the new claim.
- Janzer–Sudakov: the extremal number for k-regular subgraphs is of order n log log n, as summarised in search results.
- Small values: an Erdős Problem a Day report computes F(1..10) = 0,1,3,6,9,12,16,19,23,27. A Ledger summary of Albayrak's preprint (https://zenodo.org/records/24736092) reports a(11)=31, a(12)=36, a(13)=39, a(14)=44. These are not independently verified here.

## failed approaches
- Using the 4-regular subgraph theorem alone: a 4-regular graph splits into two 2-factors, but neither need be a single cycle.
- The Chakraborti et al. method (regularisation, expansion, absorption) loses polylogarithmic factors. Before the new claim, pushing it down to the log log n density scale was seen as the main obstacle.
- Exhaustive enumeration of small cases only gives finite values and cannot settle the asymptotic question.

## tractability
1

## attack
Do not attempt this as an open problem, because a full solution has been claimed. The useful work is to check the Wang–Yu preprint. First obtain readable text and confirm that the theorem matches k=2 with all quantifiers. Then audit the two steps the abstract names: (1) finding k edge-disjoint bipartite graphs on a common vertex set with large girth, regularity and expansion at density n log log n; (2) the Hamiltonicity criterion for them, including the method for sampling perfect matchings with controlled edge probabilities. The risk points are losing extra log factors in step (1) and turning 2-factors into single Hamilton cycles in step (2). If the proof fails, the gap returns to n log log n against n(log n)^{O(1)}.
