# Referee report on Theorems L2/L3 (round 9), written between rounds 9 and 10

**Verdict: Theorem L3, f(k,9) <= 0.701k + O(1), checks out.** This supersedes the gap in REFEREE_r8.md (Theorem L at 0.71
is now implied by L3).

What was checked:
- Lemmas M1, N1, N2 by hand: request sizes (exactly T), the trace bounds (extremality for M1; gap rule + Step 2 + Theorem C
  for N1, N2), the list of live 2-covers and the bad atom pairs, and every mass formula. All correct. N2's "w + n <= 1 - p"
  follows from |G cap E3| >= p0 with W, N, G cap E3 disjoint.
- verify9.py: every root polytope, linear test and board matches the lemmas; pattern loads are STRICT (every atom of positive
  mass at the vertex is split), which is the sound vertex-to-leaf rule; tests are restricted to the pieces where they apply.
- `python verify9.py 701 1000`: ALL OK. The same run with exact vertex dedupe (no 7-decimal rounding) and a looser float
  filter: ALL OK.
- `python sample9.py`: 1500 random points per tree (10,500 total), each found in a leaf whose test holds AT the point
  (pattern loads by LP at the point itself, not at vertices). Worst load 0.70074 <= 0.701.

Remaining, routine: the O(1)/Hoffman bookkeeping (as in Theorem L), and Theorems C, G, K which earlier referee passes checked.
This is a new upper bound for r = 9 (below Javilop's unreviewed 33/46 = 0.7174), not a solution of either question in #644.
