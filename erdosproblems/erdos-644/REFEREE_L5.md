# Referee report: Theorem L5, f(k,9) <= 0.6925k + O(1)

Checked between rounds 11 and 12 (24 Dec 2026). **Verdict: CHECKED.** This is still a partial result: the conjectured value is 2k/3.

## By hand
- **K1+.** Re-derived the new step of Case A (g_1 > 2t - x): the rows A ∪ (half of G_1) (two of them) and B ∪ Z_j (three of them, one also holding P_2 ∪ P_3 ∪ G_2 ∪ G_3) cover P_1 × G_1, P_2 × G_2 and P_3 × G_3. They fit exactly when |B| + m <= t and 3|B| + g_1 + m <= 3t. These follow from 9x + 2s <= 15t - 5 (with g_1 <= 1 - t + x) and from 3x + 2s <= 6t - 2 (with g_1 > 2t - x). The B = ∅ case uses only g_1 >= 1 - t + s. Cases D and S of Theorem K never used 2x <= 3t - 1, so they carry over unchanged. Correct.
- **Lemma T.** Enlarging G ∩ (E1 ∪ E2 ∪ E3) to k points of the union, still avoiding the request, only adds bad pairs: every 2-cover of E1, E2, E3 lies inside the union. Room exists because |union| - t = 3 - (p+q+r) - t >= 1. The bad pairs are the 2-covers of E1, E2, E3 that meet G, which gives the 12-atom board. Correct, and it uses no structural hypothesis.
- **Lemma U.** (1) is the gap rule (Lemma G' of Theorem L4). The extra point forces |G ∩ E_h| <= p0 - 1, so that trace is distant. (2) If G misses P_i (i = 1, 2), then (E_j, E_l, G) has empty common part, and in piece B its pair P_i is at most dl (the B root has q, r <= dl), so Lemma A applies. (3) If G misses P_3, then (E1, E2, G) competes with the extremal triple, so max(T_1, T_2) >= q. Derived triples: the pair sizes are (|P_i|, T_j, T_l), and the 6-atom board is the standard one. Correct.

## Encodings (verify11.py, verify12.py)
- Atom order, members' atoms, trace forms, distant (<= min(dl, d(p))) and close (>= p) cases, the light-triple and extremality cases, the h-condition (|E_h \ request| <= p) and the condition p + q + r <= 2 - t for Lemma T all match the lemmas.
- The 12-atom board E12 matches Lemma T's bad pairs. The pattern rule is strict: every atom has a nonempty mask set, masks are cross-intersecting on every bad pair, and loads are exact rationals at every vertex.
- K1+ forms match the statement. No leaf uses K2+ (I scanned every certificate), and none uses N2d. The K1+ counts match the write-up (light 2, LL 1, B 1).

## Runs
- `python verify11.py 277 400 P_light P_LL P_LH P_HH R_M1 R_M1L R_N1 R_N1L`: CHECKED (double-description test OK).
- `python verify12.py 277 400 0 2` and `... 1 2`: both OK. 91 Lemma U cells, 403 case polytopes (21 empty), only N1 used from the old lemmas. Matches the write-up.
- `python sample11.py 1500` (mine, independent of the checkers' case polytopes):
  - 7,500 random profiles over all roots and lemma roots.
  - 18,881 random reply and member states, drawn from the definitions (sizes, |G| = k or <= k, gap rule, Lemma A, extremality); 18,944 impossible states skipped.
  - Every state lies in a leaf whose test holds at that state, with loads computed by an independent LP.
  - Worst load 0.69239 <= 0.6925.

## Weakest points (unchanged from L4)
The O(1)/Hoffman bookkeeping, as in Theorem L; Lemma A; Lemma G'. All were checked in earlier reports.
