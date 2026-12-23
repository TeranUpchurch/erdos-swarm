# Prior art for Erdős Problem 1085

## verdict
open

## evidence
- The statement is 'estimate f_d(n)', where f_d(n) is really the maximum number of unit-distance pairs among n points in R^d. By dimension: d>=4 is settled. d=2 and d=3 still have a polynomial gap between the best lower and upper bounds. I found no source claiming to settle the order of growth in the plane or in R^3.
- d=4: Brass and van Wamelen (1999) give an exact formula for every n>=5: floor(n^2/4)+n if 8|n or 10|n, otherwise floor(n^2/4)+n-1. This is from the ledger entry; I did not open the source.
- Even d>=6: Swanepoel (arXiv 0707.0213) gives the exact maximum for all large n. Odd d>=5: Erdos and Pach (1990) give the asymptotics. Erdos (1960 and 1967) gives the leading coefficient (p-1)/(2p) n^2 with p=floor(d/2), and the Lenz construction matches it. Lean checks of the d>=4 coefficient are in the ledger.
- Plane, lower bound: the Erdos conjecture u(n)<=n^{1+o(1)} was disproved in May 2026 by an OpenAI model (the Alon-Bloom-Gowers-Litt-Sawin-Shankar-Tsimerman-Wang-Wood paper, arXiv 2605.20695, uses Golod-Shafarevich class field towers). Sawin (arXiv 2605.20579) gives n^{1.014}. The teorth tracker lists later unverified improvements up to about 1.048048 (Brian Yu, Lean-checked sequence statement, 16 Dec 2026). Chen and Wang, 15 Nov 2026, give 1.04117 (AI-generated, only partly human-checked). A tracker row for Tiruviluamala (18 Dec) reads >=1.04804804, pending replay.
- Plane, upper bound: Spencer-Szemeredi-Trotter O(n^{4/3}) from 1984 stands as the classical bound. OpenAI's 23 Sept 2026 preprint gives u(n)<=C n^{4/3-delta} for an unspecified delta. The ledger and plasma page mark it formalized in Lean, but 'prose proof not reviewed'. Chen and Wang give an explicit delta of about 2^{-2^{664}}/5e11. A plane order of growth is therefore not settled: the lower exponent is at most about 1.05 and the upper exponent is below 4/3 by a negligible amount.
- R^3: the best proved bounds I found are u_3(n)=Omega(n^{4/3} loglog n) (Erdos 1960) and O(n^{295/197+eps}) (Zahl, arXiv 1706.05118; exponent 3/2-1/394). Two December 2026 repos claim O(n^{103/69+eps}): rolottr, whose own README says 'claimed, not established' with no expert check, and zxcipo753's v1.0.0 release of 10 Dec. The README cites Wu and Peng as posting the same exponent on 10 Dec 2026; I could not find a Wu-Peng arXiv posting. These are unreviewed partial results, not a full answer.
- Exact small n: Moore and van den Berg (4 Dec 2026) give R^3 maxima 18, 22, 27, 31, 35 for n=8..12. Van den Berg also has a preprint on at most 11 points in space. Prizmic reports 72 as the planar maximum at n=25, conditional on an enumeration. f3rnandomoreno's repo claims f_d(2d+1)=2d^2-4 for d>=4 (AI-produced, partial). These do not bear on the asymptotic order.
- Ledger report of 22 Dec 2026 (Planar moment formulas): the authors state the planar growth remains open.

## not checked
- The full text of arXiv 2605.20695, 2605.20579 and Guth's survey 2609.10791 (Perspectives on the unit distance problem). The PDF bodies were unreadable to the fetch tool, so I do not know what they say about R^3 or about a possible n^{4/3+c} lower bound.
- The OpenAI Sept 2026 preprint and its Lean proof. I did not review the proof. Whether it is correct, and whether it counts as a power saving over 4/3, rests on the ledger and the teorth tracker.
- The Moore PDF (users.renyi.hu/~kjmoore) could not be read. The numbers come from the ledger summary only.
- Whether the Wu-Peng 103/69 preprint exists. No arXiv listing found.
- Primary sources for Brass-van Wamelen, Erdos-Pach and Swanepoel. I relied on ledger and plasma summaries.
- The plasma-ai claim pages other than the OpenAI one, and the lefttosolve pages. The statement is also ambiguous about which dimension and range counts as the answer.
- The arXiv listing for 2607.05374 (Minkowski grid) and 2608.14454 (distinct distances in R^3). Both were surfaced by search but I did not open them. The arXiv date-sorted listing I used showed Dec 2026 entries only; a few other recent results may be missing.

## known results
- Erdos 1946: u_2(n)<=O(n^{3/2}). Spencer-Szemeredi-Trotter 1984: O(n^{4/3}). Beck/Szekely: simpler proofs.
- Plane lower bound: n^{1+c/loglog n} (Erdos 1946, lattice), then n^{1+c} for some c>0 (OpenAI, May 2026). Sawin's explicit 1.014 (arXiv 2605.20579). Later exponents up to about 1.048 are unverified or partly Lean-checked sequences.
- R^3: Clarkson et al. 1990 O(n^{3/2}); Kaplan-Matousek-Safernova-Sharir 2012 gave a slightly improved bound (arXiv 1107.1077); Zahl 2019 O(n^{295/197+eps}). Lower bound n^{4/3} loglog n (Erdos 1960). The 103/69 claim is unreviewed.
- R^4: floor(n^2/4)+n or floor(n^2/4)+n-1 exactly (Brass; van Wamelen 1999). Even d>=6: exact for large n (Swanepoel 2009). Odd d>=5: Erdos-Pach 1990 asymptotics (p-1)/(2p) n^2 + o(n^2), p=floor(d/2). Lenz construction lower bound.
- Exact small values in R^3 for n up to 12 (Moore, van den Berg, 2026). Planar n=25 value 72 (Prizmic, conditional).

## failed approaches
- Senger (arXiv 2605.26145), 'An incomplete attack on the upper bound of the unit distance problem': an attempt to show 4/3 is not sharp in the plane. It states it did not yield a theorem.
- Upper bounds in the plane have resisted any gain over 4/3 for 40 years. Szemeredi-Trotter-type incidence arguments use only combinatorial properties of circles. The 2026 saving instead needs arithmetic or rigidity input (per the Chen-Wang abstract), and the resulting delta is astronomically small.
- In R^3, polynomial partitioning with cutting of circles into pseudo-segments (Zahl) stalls around 3/2-1/394. Improvements to 103/69 are claimed but unchecked. Reaching 4/3 would need new ideas for spheres, such as degenerate-sphere and incidence-rigidity control.
- Lower-bound constructions via number-field lattices improve slowly. The exponent is limited by root-discriminant bounds for class field towers (Golod-Shafarevich vs. GRH-type bounds). Whether the n^{1+c} exponent has a natural ceiling is unknown. No analogous improvement of n^{4/3} loglog n in R^3 was found.

## tractability
2

## attack
1) R^3 lower bound via number fields. The planar disproof uses class-field-tower number fields K with many small-norm elements. The analogous R^3 construction takes unit vectors in a quaternion-order or ternary-form lattice over a number field with many representations of 1 by x^2+y^2+z^2 (or a totally real quadratic form). Erdos's n^{4/3} loglog n is the integer-lattice bound. Obstacle: the planar gain comes from a very large unit group (the Minkowski/Dirichlet embedding into R^2 with discriminant control). In R^3 one needs a Hermitian-type ternary lattice from a field whose embeddings give a positive-definite form with many short vectors of norm 1. Whether the class-field-tower root-discriminant bound transfers to ternary forms is unknown. A search for a ternary lattice over a CM field with large theta series would be a computational attack. Nobody has publicly done it as far as I found; I could not read the 2605.20695 text to check.\n\n2) Check or sharpen the 3D upper-bound claim (103/69). Obtain the rolottr preprint and check Lemma 2.4 and the Appendix A cutting lemma, which the author flagged as needing expert review. A Lean or computer-algebra check of the per-sphere count would turn an unverified claim into a usable one. Obstacle: the argument depends on Zahl's pseudo-segment cutting, Guth-Zahl and Sharir-Zahl as black boxes. Exponents 103/69 vs 295/197 differ by only 64/13593, so gain is minor; reaching 4/3 needs a new idea.\n\n3) Unconventional: use the same algebraic structure as the plane upper-bound saving (OpenAI's power saving, with its 'rigidity obstruction' and finite-incidence regularization) to test whether 4/3 is also beaten in R^3 in the sphere-incidence version, or whether a point-sphere K_{3,3}-type obstruction gives a better bound. Also try a computational route: search (SAT or ILP, or lattice search in cyclotomic and quaternion rings) for point sets in R^3 where unit-distance counts beat the integer-lattice growth at n of a few thousand, and fit the exponent. Obstacle: small-n data say little about asymptotic exponents; the exact n<=12 values and the plane n=25 value show structure but not growth."]
