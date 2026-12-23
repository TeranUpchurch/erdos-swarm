# Prior art for Erdős Problem 201

## verdict
open

## evidence
- The exact question has two parts: determine the size of G_k(N) (and relate it to R_k(N)), and decide whether lim R_3(N)/G_3(N) = 1. I found no proof, disproof or claim of either, on the web or arXiv, up to 2026-12-23.
- google-deepmind/formal-conjectures 201.lean still marks erdos_201.parts.i and parts.ii 'research open'. Its 'solved' variants are only G_k <= R_k, the Komlós–Sulyok–Szemerédi (KSS) comparison and small values. https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/201.lean
- Palomar has three entries (19, 20 and 22 Dec): small values, the KSS bound R_k <= 64 G_k, and k=3 constant-factor bounds. The KSS entry says the limit question is still open, and the 22 Dec entry says it settles neither part. https://data.palomar-registry.org/api/v1/results?q=erdos%20201
- formal-conjectures PR 10989 only attaches a proof of the already-known comparison R_k(N) <<_k G_k(N).
- lefttosolve2 PR 327255 is a reduction of the problem to two unproved hypotheses (H1: positive additive energy regime; H2: intermediate subquadratic 3-AP-count regime), not a solution. PR 2972 adds only a statement. PR 290593 lists reductions/erdos-201.R1.lean, which I take to be that same reduction (not confirmed).
- rolottr/erdos-201-three-ap-ratio (G_3/R_3 >= 1242209/5120000) and backlands420's two repos (G_3 < R_3 or G_4 < R_4 at finitely many N) all describe themselves as partial and say the limit question is open.
- The hexagonmath 2612.02381 lead is a claimed upper bound on r_3(N) only. It is described as primarily AI-generated and unchecked, and says nothing about the ratio.
- The vibemathing repo page shows no result or claim.

## not checked
- erdosproblems.com, including its comment thread (excluded by rule), so a recent comment claim or reservation there would be missed.
- Original texts of Riddell (1969), Komlós–Sulyok–Szemerédi (1975), Abbott–Liu–Riddell (1974), Abbott (1990) and Erdős–Graham.
- Semchankau's theorem was read only through a tool summary of the ar5iv HTML; the arXiv PDF was unreadable. That summary says the 1/4 subsequence bound holds for all k >= 3, while rolottr's README says k > 3 only. Read the theorem directly before relying on the k=3 case.
- No Lean code or finite-value computation was compiled or re-run.
- The contents of the lefttosolve2 reduction file, the Ledger reports themselves, and the yaser92 repository.
- Semchankau–Shkredov arXiv:2601.12457 was not opened (from its title it concerns set addition, not this problem).

## known results
- Trivially G_k(N) <= R_k(N).
- Komlós–Sulyok–Szemerédi (1975): R_k(N) <<_k G_k(N), so the two have the same order of magnitude. For k=3 the original constant is G_3 >= (2^-15 + o(1)) R_3, as quoted by Semchankau. O'Bryant states without proof that about 1/34 is possible (attributed elsewhere to Abbott).
- Semchankau (arXiv:2010.04490; Math. Notes 102, 2017): G_k(n) > (1/4 + o(1)) R_k(n) along a dense infinite sequence of n (k-range caveat in not_checked).
- Claimed, Lean, unreviewed (Dec 2026): 1242209 R_3(N) <= 5120000 G_3(N) and 31 R_3(N) <= 128 G_3(N) for all N; R_k(N) <= 64 G_k(N) for all k >= 2.
- Small values: G_3(5)=3 < R_3(5)=4; G_3(14)=7 < R_3(14)=8. Claimed: G_3(14)=G_3(15)=G_3(16)=7.
- Claimed finite separations (unreviewed): G_3(N) < R_3(N) for further N up to 75, and G_4(N) < R_4(N) for some N. Whether G_3(N) < R_3(N) for infinitely many N is reported as open.
- Since G_k(N) is of order R_k(N), the size of G_k(N) is tied to the Roth/Szemerédi problem, whose upper and lower bounds remain far apart.

## failed approaches
- KSS-style compression or random modular embedding into a short interval, then intersecting with a translate or dilate of an extremal progression-free set. It loses a constant factor at each stage, and refinements (2^-15, 1/34, about 0.2426, 1/4 along a subsequence) stay far from 1.
- Finite computer search (hill climbing, symmetric families, branch and bound, SAT) finds G_3(N) < R_3(N) at isolated N. It gives no asymptotic separation; the SAT check also timed out at alpha = 21.
- The lefttosolve2 reduction handles some regimes but leaves the positive-additive-energy and intermediate 3-AP-count regimes assumed, which appear to contain the difficulty.

## tractability
1

## attack
This is my assessment, not a line from the literature. A negative answer looks like the more testable direction: find a structured family, such as projections of high-dimensional boxes or Behrend-type convex sets, whose largest 3-AP-free subset is at most (1-c) R_3(N) for infinitely many N, ideally with a product or blow-up step that turns one finite gap (for example 7 against 8 at N=14) into a persistent constant gap. The obstacle is that such amplification does not preserve the ratio in any obvious way, and R_3(N) is not known precisely enough to certify a constant-factor gap. A positive answer would need every N-set to map, on almost all elements and preserving 3-APs, into an interval of length (1+o(1))N with no density loss. Current embedding arguments lose a constant factor, and no idea for removing it is in sight. Realistic partial targets are better uniform constants, a full-range k=3 version of the 1/4 bound, or G_3(N) < R_3(N) for infinitely many N.
