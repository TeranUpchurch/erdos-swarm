# Prior art for Erdős Problem 1178

## verdict
open

## evidence
- The statement is the general Brown–Erdős–Sós conjecture. The known lower bound is d_r(e) ≥ (r−2)e+3 (Brown–Erdős–Sós deletion construction, recalled from memory). The open part is ex = o(n²) for (r−2)e+3 vertices. Only e = 3 is settled, so even r = 3, e = 4, the (7,4) problem, is open.
- Erdős Ledger page (fetched): status Open, 'The full question remains open', no full-resolution claim and no reservation listed. https://erdosledger.com/problems/1178
- arXiv search for 'Brown-Erdős-Sós' (19 results, newest Dec 2026): the listed abstracts show no unrestricted proof or disproof. 2210.11338 concerns the existence of the quadratic limit at er−2(e−1) vertices, which is a different parameter from this problem.
- 2611.05261 (Kong, Shangguan, Wang) gives near-quadratic lower bounds n^{2−o(1)} for e = 6, 9, 10, 11. These are consistent with the conjecture and do not decide it.
- status.json lead 2612.20709 (from its summary there) is about the quadratic (10,8) density, not o(n²). The Zenodo lead reports finite values of f₃(n;7,4) for n = 16 to 21 and says they do not address the asymptotics.
- lefttosolve PR 274774 (R3) is a reduction whose author says the robust density estimate remains open. The RGerhardt-Pressmind Lean item covers only e = 3.
- Two web searches for late-2026 proofs or disproofs found none.

## not checked
- erdosproblems.com, including its comments and forum (excluded by robots.txt)
- Contents of the lefttosolve PRs other than 274774, the other open-math-agents batch PRs, the JSP-000983 award items and the davidbp87-droid repo
- Zenodo record 25527017, the plasma-ai claim pages and the full text of 2612.20709 (relied on the status.json summaries)
- Full texts of the arXiv papers. Claims are from abstracts or search summaries, except the statements of 2301.07758, read through ar5iv.
- Whether Conjecture 1.3 of Shapira–Tyomkyn has been proved or refuted since 2023
- Journal-only or non-arXiv manuscripts from the last few weeks

## known results
- e = 3, r = 3: the Ruzsa–Szemerédi (6,3) theorem, 1976. e = 3 for all r ≥ 3: Erdős–Frankl–Rödl, 1986.
- Sárközy–Selkow, 2004: o(n²) for e edges on e+2+⌊log₂e⌋ vertices (r = 3), with an r-uniform analogue. This matches the conjecture at e = 3 and is one vertex short at e = 4.
- Solymosi–Solymosi (from memory): (14,10) is o(n²), one better than Sárközy–Selkow at e = 10.
- Conlon–Gishboliner–Levanzov–Shapira (arXiv:1912.08834): o(n²) with e+O(log e / log log e) vertices.
- Janzer–Methuku–Milojević–Sudakov (arXiv:2311.12765): power saving O(n^{2−ε}) with e+⌊log₂e⌋+38 vertices.
- Special host systems: Solymosi (arXiv:1309.0133) proves (7,4) for finite groups. arXiv:1901.09871, 1902.07693 and 1902.07614 treat abelian or general groups for larger e. arXiv:2007.14824 and 2508.09841 treat dense settings (large uniformity, or density above 4/5).
- Shapira–Tyomkyn (arXiv:2301.07758): a Turán-type conjecture (every graph with Ω(n^{3/2}) edges contains a 2-degenerate graph on k vertices with 2k−t edges) implies Brown–Erdős–Sós up to an additive constant in the vertex count.
- Lower side: n^{2−o(1)} constructions for e = 3, 4, 5, 7, 8 (cited in the literature) and e = 6, 9, 10, 11 (2611.05261). So no power saving can hold at these e.

## failed approaches
- Hypergraph regularity and removal lemma, including the CGLS recursive use of r-graph removal for all r: stops at an excess of order log e / log log e over e+3, not a constant.
- Sárközy–Selkow style merging of configurations: loses about log₂e vertices and gives no (7,4).
- Algebraic reductions: groups are settled, but a general linear triple system is only a partial quasigroup with no associativity to use.
- Finite computation of f₃(n;7,4) for small n (Zenodo report): cannot decide an o(n²) statement.
- Automated Lean attempts (lefttosolve): reductions and the e = 3 case only, with the key robust density estimate left open.

## tractability
1

## attack
A full answer would settle the (7,4) conjecture, a famous barrier that has stood since the 1970s. No line below is likely to succeed with hours of computing.

1. **Shapira–Tyomkyn reduction.** Try to prove their Conjecture 1.3, that graphs with Ω(n^{3/2}) edges contain some 2-degenerate graph on k vertices with 2k−t edges, using dependent random choice or recent degenerate-Turán methods. Obstacle: the exponent 3/2 is at the limit of what these methods handle. Even success gives only e+d vertices for a large constant d, not d = 3.

2. **Improve the small cases through removal.** Look for a better gluing scheme that wins one vertex over Sárközy–Selkow or CGLS at specific e, such as e = 5 on 9 vertices or e = 4 on 7. Computer search over removal-lemma gluing patterns could test which certificates exist. Obstacle: the (7,4) case seems to need information that the (6,3)/removal machinery does not supply, and known partial results do not reach it. This could not settle all e.

3. **Unconventional: disproof by non-associative algebra.** Use SAT or local search for Latin squares or loops with no (7,4) configuration and many cells, then look for a pattern that extends to an infinite family. Groups are ruled out, so candidates must be far from associative. Partial-associativity results (Gowers–Long, from memory) could indicate where such examples can live. Obstacle: a disproof needs Ω(n²) density uniformly for infinitely many n. The removal lemma suggests strong structure in any dense candidate, and small-n data say nothing asymptotic.

The general-r statement adds little: the difficulty is already at r = 3.
