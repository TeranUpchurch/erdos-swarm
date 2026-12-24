# Referee report on Theorem L4 (round 10), written between rounds 10 and 11

**Verdict: Theorem L4, f(k,9) <= 0.695k + O(1), checks out** (modulo the same routine O(1)/Hoffman bookkeeping as L-L3).

Checked by hand:
- Lemma A (no light triple, threshold 0.42k): the lex-least (max, median) choice; in M1L/N1L/N2L a reply with too small a trace
  would form a lex-smaller light triple. Correct, including the case q = p in N1L.
- Lemma G' (Theorem G with "distant" = at most dl k): Theorems F/G use the threshold only to exclude light triples (Steps 1, 2),
  which Lemma A now does; Steps 3-6 do not involve it. Correct.
- The chain with dl in place of T/2, and the pieces B, LL, LH, HH (they cover every extremal profile).
- Lemma M2 (first used here, piece LH): request, extremality bound w + n <= 1 - q, and its 9 bad atom pairs. Correct.
- Lemma D: request size T, w <= 2p+q-1, |G cap E1| <= p0 - 1 (so distant), G close to E3 by Lemma A, the 12 live atom pairs,
  and the derived triple (E1, E3, G) with sizes (q, w+g1, k+g3) and empty common part. Correct. Same for N2b-d's derived triple.
- verify10.py: all roots, tests, boards, masses and piece->lemma maps match the hand lemmas; strict pattern loads; K tests with
  one index per leaf; projection check of profile-only root constraints. The double-description vertex routine accepts every
  truly adjacent pair, so it cannot miss vertices (extra points only make tests stricter).

Run:
- `python verify10.py 139 200 21 50`: ALL OK (1m44s).
- `python sample10.py`: 11,160 random interior points over all 23 trees (rejection sampling in LP bounding boxes, no vertex
  enumeration), each in a leaf whose test holds at the point. Worst load 0.69473 <= 0.695. (The 8-dim Lemma D roots are thin;
  X_D3c got only 9 samples.)
