# Notes, problem 644. Proved results are in partial.md.

## Round 14 (focus, 2026-12-24, 13:02-15:32): TWO-REPLY BOARD ON THE LINE (work log, in progress)
Extends: notes round-13 Next 1 (two-reply board), research r13 idea 1 (Javilop second request containing G's traces).
- tw14.py: G = reply to R11_0_1 (rigid: G contains P1, T1 = d). NOTE g1 = |G n Q1| >= 0.09 there (P2 minus U has only 0.31).
  Javilop-type G' (request P1 u (G n Q1) u rest of G n P2 / P3): 4-row boards 0.72-0.78. Bad first reply.
- tw14b.py: G = WORST F3_2/3 state at (0.455,0.399,0.398), t = 0.69: (u_P1,u_P2,u_Q1,u_Q2,u_Q3) = (0.11,0.321,0.146,0.088,0.203)
  (g13.py V=1 output; G-only main board 0.6925 by CP-SAT).  G' request = all of P1 + all of Q1 (inside G) + 0.146 of P3 (total 0.69).
  Cases by close/distant of (T1',T2',T3',|G n G'|) + Lemma A on (E_i,E_j,G'), (E_i,G,G') + sum rule; boards: 4-row main board on 24 atoms,
  G'-alone 5-row board, derived triple (E2,E3,G') (G' misses P1).  Sampled vertices (heuristic): worst 0.6925 (cccc), 0.7025 (ccdc),
  0.6975 (cdcc), the other 7 labels <= 0.69.  Variant with 0.146 of G n P2 instead of P3: worse (0.70 in two labels).
  CAVEAT (cpd): its argument t is the UPPER bound of the load variable and floor is measured from it: value >= t - floor. Use floor >= 0.2.
- tw14s.py (local search over the 12 request amounts, 2 s CP-SAT, 3 samples per label; tw14e.py = evaluate one request, prints states):
  plateau at 0.695 (60 iterations).  Best found: P1 all, P2nG 0.07, P3 0.136, Q1 0.046, Q2\G 0.02, Q3nG 0.02 (it makes T2' <= 0.446 < p0, so
  G' is forced distant from E2).  Longer check (tl 6-8 s, 6 samples): worst 0.7025 in label cdcc.  So NO WIN at the worst G state.
- WHY (main finding of round 14): the worst G' is a NEAR-CLONE INSIDE E1 u G: G' = P2 (0.33) + all free P3 (0.32) + (Q1 n G) + (Q3 n G) +
  0.07 of G's outside part, i.e. G' is contained in E1 u G, trace on E1 = 0.75.  A confined reply always exists: |U* \ R| = |E1uE2uE3uG| - t
  = 1.877 - 0.69 > 1.  Outside points are dead on every board, so the adversary prefers replies inside the current union U*.  The barrier
  is a CONFINED, CLONING adversary: the family it reveals lives on ~1.75-1.88k points, where only Theorem B-type (static: 0.4|U*|) or
  genuinely adaptive arguments apply.  No request can exclude confined replies; only structural rules (gap, Lemma A, sum rule) cut them.
- IDENTITY on the line: the gap width p0 - d(p0) = 3p0 + t - 2 equals the confined slack |U| - t - 1 (U = E1 u E2 u E3): a reply
  inside U is U \ R minus exactly the gap width.  (Both come from Step 2 being tight.)
- CONFINED GAME (conf14.py; adversary = all k-subsets of U, |U| = n; completion = static CP-SAT plan for the remaining rows, ignoring
  future extras, which is valid since extras only help): at n = 1.745 the completion after ONE free anchor is already 0.69 (< Theorem B
  0.698), and with a greedy adversary the adaptive play reaches 0.685 and stays there.  So the confined adversary alone is NOT a barrier
  at 0.69; the line's barrier comes from replies using points outside U (the 3-anchor board is the only scheme where outside points are
  harmless, and with E1,E2,E3 fixed the static U-board is 0.691 > 0.686).
- NEW PROVED RESULT (partial.md Theorem B+, checked by chkbplus14.py): one anchor E0, A = V \ E0, B = E0, explicit masks:
  tau <= (n+k)/4 + 9 (r = 9), (2n+k)/6 + 7 (r = 7), (3n+2k)/10 + 8 (r = 8).  Tight at n = nu k/(nu-1); slopes 1/4, 1/3, 3/10 instead
  of 1/nu.  E.g. a (9,2)-family with tau > 0.69k + 9 has n > 1.76k.  (bplus14.py finds the masks; values match the formulas at all n tried.)
  Remark (partial.md): with rows on U only, an outside point is harmful only if it lies in all 4 replies of one B-mask.
- NEW ARCHITECTURE (most promising lead of round 14): TWO ANCHORS + ABSORPTION.  Anchors E1, E2 with |E1 n E2| = s (P3), 7 rows on
  E1 u E2 only.  Patterns: P3-points get a mask S (rows), E1\E2 points {E2} u mask, E2\E1 points {E1} u mask.  A point x OUTSIDE E1 u E2
  has M(x) containing {E1, E2}, so it meets every pattern except P3-patterns; it is harmful only if x lies in E_j for ALL j in some
  P3-mask S.  two14.py (static CP-SAT; atom 'rest' = absorbed outside mass, its masks must meet every P3-mask):
    s = 0.455, rest 0   : 0.635   (!)  ; s = 0.455, rest 0.2 : 0.6825 (P3-masks {2,4,5,6}, {4,6,7,8}; rest-mask {4}).
  ADAPTIVE ABSORPTION: request rows 2,3,5,6,7,8 first, then row 4 last with R_4 += X, X = outside points lying in E_2 n E_5 n E_6 or in
  E_6 n E_7 n E_8.  Every non-absorbed outside point misses some E_j of each P3-mask; absorbed ones miss E_4 (4 is in every P3-mask).
  So with the rest-0.2 plan: tau <= 0.69 UNLESS three early replies share > 0.2 points outside E1 u E2.  This uses NO structure
  (any two members meeting in 0.455k), so it is a general lemma: "2-anchor absorption".  The open step: kill a large SHARED OUTSIDE
  CORE W (|W| > 0.2, inside 3 replies to known rows).  Ideas: gap rule / Lemma A on pairs/triples of core-sharing replies; re-anchor on
  a core-sharing pair; include W in later rows (it is now known) and iterate; choose plans whose P3-masks are bigger (4-wise cores).
- abs14.py (largest absorbable outside mass sig with static value <= 0.69, t = 0.69):
    s = 0.42: sig 0.2 -> 0.695 NO.   s = 0.455: sig 0.2 ok (0.6825), 0.25 ok (0.6875), 0.3 NO (0.695).
    s = 0.50: 0.25 ok (0.69), 0.3 NO.   s = 0.54: 0.3 ok (0.69).   So larger anchor intersections absorb more.
  Plan at s = 0.455, sig = 0.25 (two14.py 400 30 1.795 0.455; rows 2..8; value 0.6875):
    P3 = E1nE2: {2,3,5,6} 0.205, {3,4,5,8} 0.25;  E1\E2: {2,3,6} 0.04, {2,4,7} 0.2525, {6,7,8} 0.2525;
    E2\E1: {4,6} 0.1825, {3,7} 0.1775, {2,8} 0.1825 (+ tiny);  absorbed outside: {5} 0.2325, {3} 0.01 (+ tiny).
  Adaptive use: request rows 2,4,6,7,8, then 3 and 5 with X = ((E_2 n E_6) u (E_4 n E_8)) \ (E1 u E2) added (mostly to R_5).
  => tau <= 0.69k + O(1) unless two early replies (2,6) or (4,8) share about 0.25k points outside E1 u E2.  NOT CERTIFIED (grid 1/400
  CP-SAT plan, not re-verified exactly; trivial to verify: fixed masks -> exact LP).
- Two anchors with arbitrary s (two14.py n = 2.0): s = 0 gives 0.78 (worse than B+), s in [0.2,0.6] 0.715-0.735 (better than B+ 0.75):
  a second anchor helps only if the overlap is not small, and the adversary controls the overlap.
- Adaptive confined game at n = 1.7 (conf14.py): B+ 0.675, adaptivity gives nothing (0.68 with grid noise).

## Round 13 (focus, 2026-12-24, third session): SUM RULE + CHAINING THROUGH GAP-RULE "C-BOXES" (work log)
Extends: research r12 ideas 1-2 (sum rule, rigid request R), notes round-12 Next item 1 (chained replies), Theorem L5 (g12 engine).
- g13.py = g12 + SUM RULE (both-distant replies missing P3 have T1+T2 >= q+r) + rigid requests R<h><f>_mu_nu + piece 'C' (casesC).
- Rigid requests at EXACT line points (0.455,.4,.4),(0.465,.38,.38) report WIN with 0 leaves: BOGUS (nu=1 kills Q2 exactly, the g2 range
  is 0, the polytope is lower-dimensional and fromineqs returns None; the 1/1000 relaxation in groot covers only the case constraints).
  Just off the line (0.455,0.399,0.398) every R request and F3_2/3, F3_3/4 LOSE with the sum rule too.
- F3_2/3 at (0.455,0.399,0.398): worst reply state has main-board CP-SAT value 0.6917 AND derived triple (E1,E2,G) = (0.455, 0.456, 0.239)
  static 0.6917 (both > 0.69 by 0.0017).
- KEY: the gap rule and Lemma A are GLOBAL (they hold for every pair/triple of the family, p0 fixed), so a derived triple containing the
  minimal pair (E1,E2) [size exactly p0] with one close and one distant trace may be attacked by a FRESH gap-rule reply ('C' piece:
  labels by gap rule, light rule for the distant pair; no extremality). At (0.455,0.457,0.239) request TE WINS (8 cases, 1 leaf each).
  So: certify "C-boxes" {(p0, y, z): y >= p0 close, z <= min(dl,d(p0)) distant} and use them as derived-triple tests in piece B.
- c13.py certifies C-cells (exact trees, gap rule, casesC) -> clib_69_100.pkl (15 cells at t = 0.69, p in [0.45,0.47], mostly z >= 0.2 by
  TE/E, some z in [0.11,0.2] by T2/TE4).  g13.py uses them as linear tests 'C<j>a/b@3' on the derived triple (E1,E2,G) in piece B
  (only for i = 3: that triple contains the minimal pair, so its first size IS p0).  Not yet in verify12 (would need: C-cell trees checked
  like Lemma U cells with casesC; the test is a linear conjunction in (p, T1, T2), so convex).
- FAKE experiments (g13.py FAKE=1 FZ=.. FY=..: assume every C triple with z >= FZ and y <= p+FY won): with the SUM RULE, F3_2/3 wins the
  line point (0.455,0.399,0.398) and F3_3/4 wins (0.465,0.379,0.378) and (0.47,0.37,0.368) if C triples with y in [p, p+0.015] (0.03 at
  p = 0.47) and z in [0.08 (0.04), d] are won; the small-z states are won by the main board.  With FY = 0.01 they LOSE.  With the max rule
  (no sum rule) the 'ddc1' case survives.  So the line reduces EXACTLY to the C triples (p0, p0 + [0,0.015], [0.08, 0.16]).
- C MAP at t = 0.69, p = 0.455 (cmap13.py, xs13.py): static wins z >= 0.25; TE z ~ 0.2; T2 z ~ 0.1-0.13 for y <= p+0.01;
  LOST: y = p+0.013..0.02 with z in [0.08, 0.15], and all z <= 0.05.  Tried there: every F1/F2/F3_f, D12/D13/D21/D23, TE/TE4/E/T/T2, and a new
  family X_a_b_c (all of P3 and P1, the rest t-p-z split a:P2, b:Q2, c:Q1, rest Q3), with and without the SUM RULE carried into the C triple
  (SC = eps: valid when the main profile has q+r >= 2d(p)-eps, because (E1,E2) is the same minimal pair).
- WHY IT IS CIRCULAR (main finding of this round): in the C triple, any request missing P3 has cases (i) 'cdc': a NEW C triple (E1,E2,G'),
  and (ii) 'ddc': both traces distant, so by the sum rule T1'+T2' >= 2d-eps, i.e. T1' = T2' = d up to eps: the derived triple (E1,E2,G') is a
  B profile ON THE LINE again (X_1_0_0 at (0.455,0.47,0.09): state T1' = T2' = 0.4, CP-SAT PROVES the main board > t).  Requests that do not
  miss P3 lose on the main board.  So B-line -> C -> B-line: one reply + 5 rows, chained, cannot break the line.  The rigid configuration
  (|E1 cap E2| = p0, every member missing P3 is close to E1 or E2 or meets both in exactly d) reproduces itself.
- Conclusion: the single-reply method (any chaining depth) is stuck at about 0.69 on this line; a 2-REPLY board (E1,E2,E3,G,G' + 4 rows)
  or a global argument is needed.  Theorem L5 (0.6925) is unchanged; nothing new is proved this round.
- Also at t = 0.6915 (between L5 and the line): FAKE (C triples y <= p+0.01, z >= 0.1 assumed won) does NOT win (0.465,0.377,0.376) or
  (0.47,0.367,0.366), and the needed C points (0.465, 0.47-0.475, 0.1-0.14) are lost.  So no cheap improvement of L5 by C-chaining.
- Caveat: "circular" is shown for the request families tried (F, D, R, X, T, TE, E, T2), not proved for all requests.
- Tools added: g13.py (sum rule; C piece; R and X requests; FAKE/FZ/FY; SC), c13.py (C-cell certifier, clib_<t>.pkl), cmap13.py, xs13.py,
  val13.py (long CP-SAT on one reply state), cl13.py (list clib).

## Next (round 15)
1. TOP: TWO ANCHORS + ABSORPTION (round 14 above).  Everything is reduced to the SHARED OUTSIDE CORE case: replies to known rows
   R_2, R_6 (or R_4, R_8) inside E1 u E2 share > ~0.25k points outside E1 u E2.  Concrete steps:
   (a) verify the s = 0.455 plan exactly (fixed masks, exact LP) and find the s-interval where it works (s = p0 is in [0.445,0.47]
       on the line, but the lemma is general: ANY pair of members meeting in about 0.455k-0.54k; Lemma G' always gives a pair with
       intersection in (dl, beta] = (0.42, 0.54]; s = 0.42 fails, so the low end needs the gap rule / p0-minimality);
   (b) find plans whose P3-masks need 3- or 4-wise cores (masks of size 5-6 with 2 absorbing rows), so the adversary must put a common
       core into 3-4 replies;
   (c) attack the core: the core-sharing replies E_a, E_b meet in >= 0.25 + (their overlap inside E1 u E2); choose R_a, R_b so that
       either (E1,E_a,E_b) has empty common part (R_a u R_b contains E1) -> Lemma A forces a large pair, or the pair (E_a,E_b) is a new
       window pair -> re-anchor on it; or re-plan the absorbing rows by CP-SAT with the core as a known atom (it lies in E_a, E_b);
   (d) game check: adversary "all early replies contain the same core W, otherwise inside E1 u E2"; re-plan the last rows with the
       actual atoms; find the largest w the player survives.  If that is >= the forced core size, the scheme closes.
   If (a)-(d) work at t = 0.69 this would bypass the whole rigid line (it does not use E3 at all).
2. Old: TWO-REPLY BOARD on the line (round 14 found it plateaus at 0.695-0.70 at the worst F3_2/3 state, the worst G' being a
   near-clone of E1 inside E1 u G).  Low priority now.
3. Old round-14 list below.

## Next (round 14)
1. TOP: TWO-REPLY BOARD on the line (research r12 idea 5).  Under the sum rule, request R11_0_1 (all P3; 1-2p of P2; all of Q2 (= t+p-1 on the
   line); one more point of E1) forces T1 = T2 = d: G contains ALL of P1 and all but p-d of (P2 \ U1) u Q1.  The mirror G' contains all of P2 and
   most of (P1 \ U2) u Q2.  Then E1,E2,E3,G,G' + 4 rows.  Note P1 x P2 is fully live (P1 in G, P2 in G'), so choose U1, U2 to make G and G' miss
   complementary parts.  Start with an area score (live area / 4 vs 0.69^2/4 per row), then a CP-SAT probe on the ~28 Venn atoms at the
   extreme states, then thicken (eps off the line, the sum rule makes everything eps-rigid).
   PROBE DONE (two13.py, heuristic): the NAIVE MIRROR pair (G contains P1, G' contains P2) is BAD: at the worst state (|P1 n G'| = |P2 n G| = 0.31,
   |G n G' n Q3| = 0.2) CP-SAT gives 0.80 with 4 rows (0.72 even with 5); at (0.2,0.2,0.1) 0.72 with 4 rows.  Cause: P1 x P2 is entirely live.
   So G' must be chosen AFTER seeing G and must avoid G's big parts (e.g. all of P1 or of G n P2), not be the mirror of G.  Design that first.
2. CONSTRUCTION TEST of the rigid line (research r12 idea 9 / main-thread idea A): block family on U = P1..Q3 at p = 0.455 (|U| = 1.745k, so
   Theorem B allows tau up to 0.698k): members = k-sets whose block profile lies in a set S closed under the rigid replies.  Exact (9,2) test =
   an LP over intersecting H on [9] per 9-tuple of profiles; restrict H to near-optimal nu_9 patterns to keep it small.  A feasible S with
   tau > 0.69 would show the three-anchor method cannot go below 0.69 (and, if it scales, test c_9 = 2/3).
3. DEAD: single-reply chaining through C triples on the line (this round), also with the sum rule carried into the C triple.

**Referee:** Theorem L5 (0.6925k) is CHECKED (REFEREE_L5.md; sample11.py draws reply/member states from the definitions). L4, L3 too.
**Main thread (24 Dec, research round 12b):** no new outside work. r = 9 alone cannot answer (i) or (ii), but it is the best place for a first exact c_r. Idea A there (test the barrier line as a real construction with an exact MILP) is a cheap check worth one sub-task. Soft Fekete routes to (ii) fail.


## Round 12 (focus, 2026-12-24, second session of the day): GAP-RULE REPLIES FOR ARBITRARY REQUESTS (work log)
Extends: the unfinished round 11 below (c11.py engine, cells11.py, verify11.py) and Theorem L4's gap rule + Lemma A.
- g12.py: one reply G to ANY request (affine amounts of the six atoms P_i, Q_i, possibly "one more point" forcing |G n E_i| < p0); case split
  by the gap rule on each trace |G n E_i| (<= min(dl,d(p)) or >= p0); boards = 12-atom main board + derived triples. gc12.py builds piece B
  cell by cell (centre screening of requests, then a certified tree); asm12.py assembles; verify12.py = independent checker.
- At t = 0.69 and 0.685 the pieces light, LL, LH, HH are done or nearly done with cells11.py. ONLY piece B near the line q = r = d(p),
  p in [0.445, 0.47] resists: static CP-SAT (N=1000) is 0.689 at (0.445,0.42,0.42), 0.691 at (0.455,0.4,0.4), 0.693 at (0.465,0.38,0.38), and
  the replies there are RIGID and reproduce the same profile (derived triple (E1,E3,G) = (0.455,0.4,0.4) again): main boards 0.6937-0.73.
- RESULT f(k,9) <= 0.6925k + O(1) (partial.md Theorem L5): all certificates built AND verified (verify11, verify12, neg12 all OK); not refereed yet.
  REFEREE TODO: Lemma U's case list, K1+ proof, Lemma T's enlargement of G to |G| = k inside E1 u E2 u E3. light/LL/LH/HH in seconds; piece B = 188 leaves, 91 gap-reply
  cells (D21_0_0 41, TE 14, T 12, T1 11, T2 8, D21_0_1/2 5) plus static patterns on fine cells near (0.46,0.385,0.38) (static there is 0.692).
  RUN: cells11.py 277/400 {light,LL,LH,HH} 0 1 0.045 15 60 3 ; lemma11.py 277 400 25 R_M1 R_M1L R_N1 R_N1L ; gc12.py 277/400 0 1 0.045 40 560 4 8
  (resumable, repeat) ; corner12.py 277/400 0.045 0.0008 10 240 0 1 ; assemble11.py 277/400 0.045 light LL LH HH ; asm12.py 277/400 0.045 ;
  CHECK: verify11.py 277 400 P_light P_LL P_LH P_HH R_M1 R_M1L R_N1 R_N1L ; verify12.py 277 400 part nparts (slow) ; neg12.py 277 400.
- At t = 0.685: M1's root fails truly at (p,q,w,g,n) = (0.4903,0.3345,0,0.36,0.638) (M1 is redundant in B: N1 covers its test region there);
  R_N1, R_M1L, R_N1L, light, and LL up to a few untested cells are won; HH near (0.438,0.438,0.438) and LH near (0.426,0.435,0.407) are not.
- CHAINED REPLIES (new, promising): a derived triple with empty common part may be attacked by a FRESH reply, since E's not in it are dropped.
  So boxes of triple sizes won UNCONDITIONALLY (only |G| <= 1) can be used as extra tests for derived triples (ubox12.py, ulib_<t>.pkl, 'U' tests in g12.py).
- BUG TO REMEMBER: c11.cut returns None for lower-dimensional faces, so rigid cases look EMPTY. g12.groot now relaxes the case constraints by
  1/1000 before calling a case empty. (srch11.py still has the bug: its "best request" F3 at (0.455,0.4,0.4) is bogus.)

## Round 11 (focus, 2026-12-24): THE DOUBLE-CUT REPLY ("LEMMA T"), target t = 0.685 (work log)
Extends: research r11 (K1+, K2+), Theorem L4 chain, the reply-lemma method of rounds 8-10.
- K1+ / K2+ (research r11) re-derived by hand and checked by kplus.py (exact, extreme + random states): correct. In map11.Kforms.
- KEY FINDING: requests that avoid about t/3 of EACH pairwise intersection P1, P2, P3 (T), or an affine variant (E: leave equal
  remainders; TE: the mean; T2: all of P1 and (t-r)/2 of P2, P3), win almost every profile with p <= 0.5 using ONLY |G| = k:
  no gap rule, no extremality, no light triples. So these wins are UNCONDITIONAL for any triple with empty common part.
  Rounds 4-10 missed this: earlier searches used weak pattern finders that reported 0.69-0.70 where the optimum is 0.67.
- WLOG |G| = 1 inside E1 u E2 u E3 (extending G only enlarges the set of live pairs on the main board). This saves one
  dimension. WARNING: that reduction is NOT valid for the derived-triple board (E_i,E_j,G) nor for the gap rule: do not mix them.
- Tools: win11.py (does a request win at a point), srch11.py (descending request search), fails11.py, umap11.py / pmap11.py (maps),
  c11.py (new certifier: exact polytopes, vectorised, 8-dim reply polytopes in seconds), cells11.py (profile cells x requests).
- At t = 0.68 one reply FAILS truly near (0.5111,0.252,0.252): CP-SAT proves main-board values 0.685 / 0.69 for D, bal13, bal23, T.

## Round 10 RESULT: f(k,9) <= 0.695k + O(1)  (partial.md Theorem L4; REFEREED: CHECKED, see REFEREE_r10.md)
Run: python final10.py 139 200 21 50 ; python verify10.py 139 200 21 50 (ALL OK) ; python sample10.py 300 <names> (interior
points, all OK) ; python vtest10.py (DD vertex enumeration = brute force).
Ingredients: Lemma A (no light triple with threshold dl = 21/50; lex-min (max, median) light triple + M1L/N1L/N2L), Lemma G'
(Theorem G with the new threshold), pieces B/LL/LH/HH with p >= dl, lemma D (4 boxes, cases c/d) and N2 bands N2b/N2c/N2d in B,
derived-triple boards (r10b.Multi). The unbounded N2 (p >= 12/25) is NOT certified at 0.695 (fails at (q,p,r) = (0.27,0.48,0.27));
it was replaced by D3 + N2d.
REFEREE TODO: Lemma A's lex-min argument; Lemma D's live-pair list (r10b.py spec 'D' = verify10 E10); projection check semantics
(only profile-only root constraints are checked; the mixed ones are lemma-derived, listed with comments in verify10.rep_root).

## Next (round 13)
1. TOP (untried): break the RIGID LINE q = r = d(p), p in [0.445,0.47], by CHAINED replies. There a request on (E1,E3) returns G whose triple
   (E1,E3,G) has the same profile. Use F3_f (avoid all of P3, f(t-p) of P1, (1-f)(t-p) of P2): the derived triple is (p,T1,T2) with
   T2 <= 1-p-f(t-p), so an uneven f puts it at about (0.455, <=0.47, <=0.24). Such triples are mostly won unconditionally. At t = 0.69 the boxes
   TE on [.42,.46]x[.38,.46]x[.19,.27] and T2 on [.42,.456]x[.38,.45]x[.09,.2] are built (ulib_69_100.pkl, ubox12.py). Missing: sizes
   [.455,.48]x[.436,.46]x[.18,.26] (TE fails at the vertex (.48,.46,.21), wins at smaller x) and z < 0.09. Bisect that box, then test F3_2/3 and
   F3_3/4 with cell12.py. verify12.py must first learn the 'U' tests: boxes are ordered and a box may use only earlier ones.
2. Iterate: a box of the unconditional region may itself use derived triples in earlier boxes. The set of won triples is the winning set of a game of
   unbounded depth (E's are dropped, only the last step needs 9 members). Compute it by value iteration on a grid (u12.py is a start).
3. If 1 works, certify 0.69 then 0.685 (HH/LH corners near (lam,lam,lam) need the same chaining).

## Old Next (round 11)
1. TOP: t = 0.69 with dl = 0.42. Profile map (r10c.py 69 100 21 50 ... P_B / P_LL): pockets (a) B corner p = b = 0.54, q,r -> 0:
   static 0.72 and K1 fails (2b = 1.08 > 3t-1 = 1.07). Extend N1's root to q >= 0 (now q >= 1/20) or use K2 / lemma D-type request
   there; (b) LL near (lam, 0.355, 0.34) = (0.4367, 0.355, 0.34), static 0.6925: try N2L/N2LL-type and D-type (S3 in P1) at
   p ~ lam, and M1/N1 with the derived triple (r10b.Multi); (c) LH, HH, light, M1, N1, M2 already won at 0.69 (round 10 runs).
   Then recertify D boxes / N2 bands at 0.69 (final10.py takes all boxes from r10.DBOX and the NBOX table in final10/verify10:
   KEEP THE TWO TABLES IN SYNC).
2. dl is a free parameter: at t = 0.69 try dl = 0.41, 0.43 (light cube must stay won; LL/LH/HH move).
3. Tooling: use r10c.solve2 (CP-SAT at uncovered vertices; floor t-0.01). lib.py local search is too weak on 8-10 atom boards.

## Round 10 (focus, 2026-12-24): RAISED LIGHT THRESHOLD dl = 0.42 removes the HH corner. (Work log; result above.)
Extends: research r10 idea 1 (raise the light threshold), Theorems C, G, L3 chain; research r10 idea 3 (derived triples).
- THEORY (hand-checked this round, to go in partial.md once certified): call a triple LIGHT if empty common part and all three
  pairs <= dl. CLAIM A: no light triple when tau > T. Proof plan: take a light triple with lexicographically least
  (max, median) of its pair sizes, p >= q >= r. Tests: static 6 rows, K1/K2 (unconditional), and three reply lemmas that use
  only the lex-min choice: M1L (= M1's request: |G cap E1| < q, so the new triple (E1,E2,G) forces |G cap E2| >= q, else its
  median is < q with the same max p), N1L / N2L (N1/N2's request: |G cap E1| < p forces |G cap E3| >= p, by the same
  argument applied to (E1,E3,G)). Then Theorem G and Theorem L Steps 1-3 go through VERBATIM with "distant" = "<= dl"
  (Theorem C is used only through Claim A; Step 1 needs a <= dl only for (t-a)/2 <= k-a; Steps 2-6 unchanged; need dl < beta).
  Pieces become B: p in [max(lam,dl), b], q,r <= min(dl, d(p)); LL: p in [dl, lam], q,r <= dl; LH: q in [p, h(p)], r <= dl;
  HH: p <= r <= q <= h(p), p >= dl. The HH corner (t/2, h(t/2), .) is GONE (p >= dl = 0.42 > t/2).
- r10.py (engine eng8, static finder = lib.py local search) at dl = 21/50:
  t = 0.69: light cube ALL WON (static + N1 + N2(L) + M1); LH, HH WON (HH by one static pattern!), M1, N1, M2 (band 3/50),
  N1L, N2L, N2LL reply polytopes WON. LL left 6 tiny cells near (0.436, 0.36, 0.34) (p just above lam; static ~0.685-0.69).
  B: NOT done (pockets near (0.475,0.35,0.34) static 0.699, (0.48,0.27,0.25) 0.695, (0.48,0.0x,0.0x)).
  t = 0.695: light, LH, HH, LL, M1, N1, M2, N1L, N2L, N2LL ALL WON. Only piece B is open.
- dl = 0.40 is worse (HH corner moves to (0.40,0.45,0.40) with static ~0.69 at t=0.69); 0.42 is the right size.
- NEW LEMMA D (piece B, r >= p+t-1): request P2 + (1-p-q, plus one point) of P3 + S3 inside P1 (|S3| = t+p-1). Then
  |G cap E1| = w + g1 < p (w <= 2p+q-1), so G is distant from E1 (w+g1 <= d(p)); (E1,E3,G) has empty common part (G misses
  P2) and q distant, so G is close to E3: k + g3 >= p (K = G cap P1). Case c: G close to E2 (w+k+g2 >= p); case d: distant
  (w+k+g2 <= d(p)). Board (10 atoms W, P3\W, K, P1\K, P2, G1, Q1\G1, G2, G3, Q3\G3; Q2\G is dead): bad pairs listed in
  r10b.py spec 'D'. PLUS the derived triple (E1,E3,G) (profile (q, w+g1, k+g3)) may be won statically or by K1/K2:
  r10b.Multi = several boards per state. Certified (r10c.py, both cases) for p in [0.46,0.49], q,r >= 0.32 at t = 0.695.
- KEY TOOL FINDING: for these 8-10 atom reply boards, lib.py local search gets stuck at ~0.6975 while CP-SAT (farm.cps /
  r10c.cpsm, min max load, 3 workers) finds 0.68-0.69 in seconds (and proves optimality). r10c.solve2 = solver that asks
  CP-SAT at the farthest UNCOVERED vertex; it reports "LOST?" with CP-SAT's value and bound.
- N2 band (r in [p+t-1, p+t-1+3/50]) extends to p in [lam, 12/25] for q >= 3/10 at 0.695 (cert ok); for q >= 1/5 it FAILS
  truly at (q,p,r) ~ (0.262, 0.464, 0.219), value 0.6975 = CP-SAT lower bound.
- STATUS of piece B at 0.695 (r10c.py P_B, CP-SAT static finder): leftovers near (0.4777, 0.26, 0.175) [r = p+t-1 exactly:
  between N1 (r <= p+t-1) and N2 (p >= 12/25)], (0.4733,0.22,0.07) and (0.45,0.34,0.22) (big cells, timeouts).

**Referee:** Theorem L4 (0.695k) is CHECKED (REFEREE_r10.md); L3 too (REFEREE_r9.md). Keep certificates strict and audit them at random interior points (sample10.py).

## Round 9 RESULT: f(k,9) <= 0.701k + O(1) (partial.md Theorems L2 (0.705), L3 (0.701)), STRICT certificates;
## AND a gap found in round 8's certificate (Theorem L's statement survives via L2/L3).
Run: python cert9.py {prof_B,prof_LL,prof_LH,prof_HH,M1,N1,N2,M2} 701 1000 ; python verify9.py 701 1000 ; python neg9.py 701 1000
- GAP IN ROUND 8: eng8.py / verify8.py dropped atoms whose neighbours all vanish at a vertex (Q1 when r = 0). Not convex-sound
  (the real profile has r = O(1/k) > 0 and Q1 must be placed). verify8s.py (strict copy) REJECTS cert8_prof_B and cert8_rep2.
  eng8.STRICT = True now (default). verify9.py is strict. Theorem L's statement survives via L2.
- NEW LEMMAS (extend research r9 Lemma M / Lemma N; Javilop r=7 'first reply' = kill a private class + one point of a double):
  M1: request P3 + Q1 + pt of P2 + S2 (P1 in S2, |S2| = t+q-1). Extremality => g2 >= q, g2 <= 2-t-p-q. Needs q >= 1-t,
      r <= q+t-1. lemM9.py: won at t = 0.705, 0.70, 0.69, 0.68, 0.67 (old narrow region q >= p; these early runs and the
      N1 runs at 0.69/0.67 were NON-STRICT, so recheck with eng8.STRICT = True); at 2/3 cells left near
      (4/9,4/9,4/9,...) and (1/3, 1/2, ...). Applies in every piece (only extremality used).
  N1: request P2 + Q1 + pt of P3 + S3 (P1 in S3, |S3| = t+p-1). Gap + Theorem C => G close to E3, g3 >= p. Needs q distant,
      r <= p+t-1, q >= 1/20. lemN9.py N1: won at 0.705, 0.70 (q >= 1/20), 0.69, 0.67.
  N2: same with S3 inside P1 (r >= p+t-1). Won at t=0.705 and 0.70 for q >= 1/5, p >= 12/25. Fails at p ~ 0.465, w = t/2.
  M2 / M2H (S2 inside P1, piece LH / HH): only partially won; M2 not needed at 0.705.
- MAP at t = 0.705 with M1, N1, N2 + static + K1/K2: all pieces covered (cert9.py, verify9.py 141 200 OK, neg9.py all rejected).
- MAP at t = 0.70: LL done; LH leaves a thin line p = q, r = q-0.3 (M1 boundary; M2 fails partly there); B covered except
  cells at q,r ~ 0.25 with p in [0.44, 0.48) (N2 fails at p ~ 0.465) [LATER: B at 0.70 fully covered by static+K1+N1+N2,
  LH by adding the M2 band]; HH: the corner (t/2, h(t/2), ~0.375) where the
  STATIC VALUE IS EXACTLY 0.70 (CP-SAT with exact masses N=400, 800, 1600 all give 0.7000). Patterns there are all tight at
  the corner; eng8.CUTSLACK = Fr(0) (exact cuts) added but the corner cell was still not closed in 45 s.
**`REFEREE_r8.md`:** Theorem L (0.71k) has a certificate gap (per-vertex atom skipping in verify8/eng8 `lp`); 9 vertices fail `verify8_strict.py`.
ADDRESSED IN ROUND 9 (found independently): eng8.STRICT = True; verify9.py places EVERY atom of positive mass at every
vertex, so its per-vertex value is the all-atom fixed-pattern LP, which is convex in z. This implies the referee's leaf-wide
NEED rule (atoms outside NEED are placed too, which only makes the test harder). Theorems L2/L3 pass it.
(verify8_strict.py itself is written for the cert8 boards and was not run on cert9 files.)

- t = 0.701 (L3): every piece and reply polytope certified (M2 not needed). t = 0.70: all but a neighbourhood of the single
  HH corner point (t/2, h(t/2), 0.375) (static exactly 0.70 there; corner9.py with exact cuts got to 3 cells of diam 2e-4,
  not closed). t = 0.69 leftovers (strict, cert9.py 69 100): HH around (0.384, 0.452, 0.385) (static ~0.69) and the corner
  (0.345, 0.4825, r) (static ~0.70 > t); LH just beyond the M1 boundary r = q-0.31 with p ~ 0.386 < 2/5 (M2's band needs
  p >= 2/5); plus timeout cells.
- gen9.py (heuristic one-reply evaluator at a fixed profile; gap rule, light triples, extremality, K1/K2 on new triples):
  BUG FIXED this round: eng8.cut drops lower-dimensional slivers, and the RIGID extremality case (trace = its maximum) is
  exactly such a face, so it was treated as empty and produced bogus "WIN (0, 0)" results. Now bounds are relaxed by 1/1000.
  Earlier gen9 WINs in this round (e.g. B profiles at 0.69) may be bogus; none entered a certificate.
  With the fix: at the HH corner (0.347, 0.4815, 0.38), t = 0.69, 50 requests (incl. the rigid balanced ones) all LOSE.

## Next (round 10)
1. TOP: the HH corner p0 -> t/2, q = h(p0) (Q1 = (t-p0)/2 exactly). Static is exactly 0.70 there, one reply + 5 rows seems
   to fail at 0.69 (gen9). Rigidity: by extremality EVERY member avoiding P3 has a trace >= h(p0) = the most the balanced
   request allows, so for every balanced request (P3 + U1 + U2, |U_i| = (t-p0)/2) the reply contains E1\(P3+U1) or
   E2\(P3+U2). Use TWO such replies G, G' (U1 = U1' = Q1, U2, U2' disjoint inside P1 u Q2) + 4 rows: write a two-reply
   evaluator (reply polytope of G' depends on G only through atom refinements; both rigid cases give a face, so the state is
   low-dimensional). If it wins at t = 0.69, add it as lemma R and rerun cert9.py at 0.69 / 0.695.
2. LH below 0.70: extend M2's band to p >= t/2 (now p >= 2/5) and certify; the 0.69 LH leftovers sit at p ~ 0.386.
3. HH interior (0.38, 0.45, 0.38) at 0.69: static ~0.69; try M2H (lemN9.py M2H) restricted there, or N-type with hub E2.
4. Exact-arithmetic closing of a tight static corner (t = 0.70 exactly): needs exact LP solutions at vertices (the GLOP
   rationalisation can overshoot t by 1e-8). Low value (0.701 already proved).

## Round 8 RESULT: f(k,9) <= 0.71k + O(1) CERTIFIED [round 9: certificate has a gap (non-strict atom rule); see top] (partial.md Theorem L). Beats Javilop's claimed 33/46 = 0.7174.
cert8.py builds 9 certificate trees (cert8_*.pkl); verify8.py (independent re-encoding of all regions and tests, brute-force
exact vertex enumeration, coverage of each tree, exact loads) prints OK for all 9. Total: 29 leaves, 434 vertex checks.

Proof chain (partial.md Theorem L): Theorem G window pair -> least p0 -> Step 2 gap (distant <= min(t/2, 2-t-2p0)) ->
EXTREMAL triple (min over all minimal pairs and E3 avoiding P3 of the larger trace q) -> profile pieces B/LL/LH/HH by TYPE
(distant/close of q, r) -> leaves: static 6-row patterns, K1, reply lemmas adB (K2 request, gap rule) and adC (extremality).
O(1) errors handled by Hoffman's bound + pattern rounding.

## Next (round 9)
1. TOP: push below 0.71. At t = 0.705 (delta = 1/25; cert8.py prof 141 200 1 25) the reply polytopes all pass, but the
   profile map leaves two pockets: (a) B near the corner (p0, d0, d0) with p0 ~ 0.505, q ~ 0.283, r ~ 0.262: BOTH q, r exceed
   p0+t-1, so adB does not apply (G need not be distant from E1). Needed: a request making G distant from E1 AND E2 (avoid u of
   P3 with u > 2-t-2p0 plus parts of P1, P2; research r8 'requests tuned to the gap rule'), then G must be close to E3 or a
   light triple appears; certify with adB8-type polytopes (6 dims if g1, g2 split). (b) LH near (0.43, 0.432, 0.10) with
   p+q+r in (0.96, 1): adC with delta = 1/50 is needed there; at 0.705 case A with delta = 1/50 left cells near x+s = 0.978.
   Try splitting hh into g1, g2 (exact constraints w+g1 <= d, w+g2 <= d in case A; g1 <= d-w in case B) before giving up.
2. Engine bug seen once (adB8 141/200 A without a seeded library): it looped on a 0-diameter cell (cut slack min(1/4000,
   ev/2) can be ~0). Seed libraries with seed8.py; add a guard that bisects when a cut does not shrink the cell.
3. The same engine can certify the Theorem-G-free parts of other r (r = 8: 5 rows after anchors) if wanted.

## Round 8 (focus, 2026-12-24): exact polytope-splitting certifier; pocket lemmas (gap rule on the K2 reply) at t = 0.70
Extends: research round-8 ideas 1-4 (gap rule on replies, extremal E3, cap d = min(t/2, 2-t-2p0)) and round-7 certify7.py.
- NEW TOOL eng8.py (exact): state polytopes in Q^n with exact vertex lists (double description, combinatorial adjacency);
  a cell is won if ALL vertices pass ONE test (fixed mask pattern LP re-verified in exact rationals, or linear tests).
  Splitting is along the violated LP-dual inequality of the best pattern (t - sum_a m_a(z) min_{S in pat_a} lam(S) >= 0),
  not by grid bisection. Much faster than certify7.py. stat8.py = profile pieces (B, LL, LH, HH with the cap) and
  adB8.py = the reply polytopes of the pocket lemmas (5 rows, reduced atoms W, P', G, Phi, P12, G12).
- POCKET LEMMA B (research r8 idea 1, generalised): profile in B (p = p0 in [lam, b], q,r <= d), K2 request
  (avoid P1, P2 and t-s of P3), r = min(q,r) < p0+t-1. Then G distant from E1, close to E3 (else light triple), so
  g = |G cap Q3| >= p0 and s <= 1-p0; for p0 >= 1/2 G distant from E2; for p0 < 1/2 either distant from E2 (case A)
  or close to E2 (case B: w + g2 >= p0). adB8.py at t = 0.70: cases A (p in [13/30, b]) and B (p in [13/30,1/2])
  are FULLY WON for s <= 9/20. Case A at t = 0.69 (s <= 21/50) and t = 0.68 (s <= 2/5) leaves cells near s ~ 0.36-0.39.
  At s up to 1/2 cells remain near the boundary s = 1-p0 (g ~ p0, w ~ 0.05) and near p0 ~ 0.48 (case B).
- POCKET LEMMA C (research r8 idea 2): piece LH, extremal E3 (least larger trace q among all E3 avoiding P3 over all
  minimal pairs), request P1 + P3 + (t-p-r) of P2; if r < q+t-1 then g2 = |G cap Q2| >= q. adB8.py case C at
  t = 0.70 and 0.71, x = q in [t/2, 1-3t/4], s = p+r <= 11/25: FULLY WON. Also won at t = 0.69 (s <= 11/25); at t = 0.68
  and 0.67 (s <= 11/25, 21/50) cells remain near x ~ 0.44-0.50, s ~ 0.42-0.44.
- PROFILE MAP AT t = 0.70 (stat8.py with light, K1, K2, static 6 rows, adB (s <= 9/20), adC (s <= 11/25)):
  LL fully won; HH one cell left near (0.354, 0.47, 0.369); LH 3 cells near (0.3665,0.4665,0.2835), (0.38,0.42,0.05)
  [probably timeout], (0.41,0.43,0.33); B 7 cells, mostly s in (0.45, 0.49) plus one big timeout cell (0.48,0.11,0.04).
  Several B leftovers have s > 1-p0, which the lemma makes CONTRADICTORY (add that test).

## Round 7 (focus, 2026-12-24): Theorem K proved; rigorous cell certifier; t = 0.71 leftover map
Extends: research round-7 Lemmas K1/K2 (now partial.md Theorem K) and the round-6 B_res / C reduction (Theorem G chain).
- PROVED (partial.md Theorem K): K1 (request Z + filler of Q1) and K2 (request P2 u P3 + t-s of P1) with all row loads AND the
  filler totals written out. Conditions: K1: x+s <= t, 2x <= 3t-k, 3s <= 3t-k.  K2: s <= t <= x+s, 2x <= 3t-k, 4x+3s <= 7t-2k,
  2x+3s <= 4t-k. tau <= t+2. (The research sketch omitted the filler total in case A; it needs 4x+2s <= 7t-2, implied by case D's.)
- MAP AT t = 0.71 (left7.py, grid step 1/6 of each range, 413 points; static = CP-SAT 2 s, 1 worker = WEAK upper bound):
  40 points not covered by light/K1/K2/static6. Two families:
  (i) region C piece "LH": p0 in (0.355, 0.43], q = |E1 cap E3| in [p0, h(p0)], r <= 0.355, e.g. (0.3836,0.4532,0.0592) 0.72,
      (0.412,0.421,0.118) 0.72, (0.355,0.4675,0.1775) 0.72; also (0.355,0.411,0.355). Static values 0.711-0.72.
  (ii) B_res corner p0 = b = 0.5267 with q in [0.16,0.24], r in [0.04,0.24] (values 0.713-0.732), plus (0.44,0.41,0.07) 0.73,
      (0.469,0.35,0.29) 0.72, (0.498,0.29,0.05).
  So at t = 0.71 static + K1 + K2 is NOT enough; one more adaptive lemma per family is needed.
- KEY FINDING: K2's HAND LAYOUTS ARE FAR FROM OPTIMAL. With the SAME K2 request and optimal 5-row layouts on the reduced atoms
  (W, P1', G1, Phi, P23, G23; k2red.py, grid of maximal replies, heuristic) the worst value at (x,s) = (0.5267,0.316), t=0.71, is
  0.67 (hand K2 conditions fail there). k2scan.py at x = 0.36: worst <= 0.70 for s <= 0.45, about 0.715 for s >= 0.5.
  k2scan.py t=0.71 (1 s CP-SAT, 5x5 reply grid, merged model; columns s = .2 .3 .35 .4 .45 .5 .55 .6, '-' = s>t or x+s<t):
    x=.36:  -    -   .593 .667 .698 .715 .715 .715
    x=.40:  -    -   .630 .672 .703 .718 .722 .720
    x=.43:  -  .607 .643 .677 .708 .730 .717 .730
    x=.46:  -  .625 .658 .675 .707 .725 .717 .738
    x=.50:  -  .645 .672 .677 .717 .715 .730 .723
    x=.527: .663 .658 .683 .693 .723 .712 .723 .712
    x=.55:  .675 .673 .702 .705 .730 .713 .713 .742
  So K2' should win s <= 0.45 (x <= 0.46) and s <= 0.40 (x = 0.5); it fails for s >= 0.5 (values may drop with longer CP-SAT
  and without merging P2,P3). Family (ii) has s <= 0.473: mostly inside. Family (i) at (0.3836,0.4532,0.0592) is x=.453, s=.443:
  borderline (.707).
  So the natural next lemma is K2' = K2 request + better layouts, certified in the REDUCED 5-dim space (x,s,w,g1,g23),
  where cells have 32 corners: feasible. The reduced model merges P2,P3 and G2,G3 (over-cover), so its wins are sound.
- TOOL (certify7.py, rigorous except the GLOP solve, whose solution is then re-checked in exact rationals): grid cells in
  [0,1]^3 mapped multilinearly onto a piece (B, LL, LH, HH); image of a cell is inside the hull of its 8 corner images, and
  every test is convex (light; K1/K2 with fixed index; fixed static mask pattern), so all 8 corners passing one test proves the
  cell. Library of patterns in cert7_lib.pkl. First run on B at t = 71/100 (n=4, depth 3): after 2 of 4 slabs
  K 13, static 59, left 13 cells; then crashed with MemoryError (two CP-SAT processes at once; the machine was short of memory).
  RUN ONE PROCESS AT A TIME.
- Rounding for static cells: floor each x_{a,S}, leftover < 63 per atom on one mask: +O(1) per row. For K: +2 (partial.md).

## Next (round 8)
1. TOP: lemma K2' — keep K2's request, find layouts for its reduced 6-atom board problem by CP-SAT, and certify them over cells of
   (x, s, w, g1, g23) with g23 = min(1-w-g1, 2-2x-s) handled by splitting into the two linear pieces (value is monotone in
   w, g1, g23, so maximal replies suffice; moving a point from Phi to G1 only adds bad pairs). Then rerun certify7.py with K2'
   as a test. Target: B_res corner at p0 = b (family ii) at t = 0.71.
2. Family (i) (two large intersections through the hub E1, |Q1| = 1-p0-q small): the same reduced approach with the request
   "P_c (small) + all of P_b + t-b-c of P_a" (K2 with x = p0) and with x = q; check by k2red.py-type scans which index wins.
3. If both pockets close, certify7.py over B, LL, LH, HH at t = 71/100 gives f(k,9) <= 0.71k + O(1) (< 33/46 = 0.7174).

**PRIORITY FOR THE NEXT ROUND: "Next (round 11)" item 1 (top of file). Round 10 did NOT need the two-reply lemma R of
"Next (round 10)" item 1: raising the light threshold removed that corner.
(Old: "Next (round 10)" item 1. "Next (round 9)" item 1 was DONE in round 9
(pocket (a) by N2, pocket (b) by M1), giving 0.701.**
(Old priority: "Next (round 8)" item 1) (lemma K2' in reduced variables, then certify7.py at t = 0.71).
(Old: "Next (round 7)" item 1, partly done in round 7: Theorem K proved, certifier written, leftover pockets mapped.)
DONE in round 6: Javilop paper.tex Section 5 read. His chain = our Theorem G at general t plus static six-row certificates
(regions I, II); the static certificates are the ONLY thing stopping him at 33/46 (corner (d0,d0,b) has static value ~t there).
`external/INDEX.md` lists the other repos (untrusted; never run their scripts).

## Round 6 (focus, 2026-12-23): Z-avoiding fourth member (in progress)
Extends: Javilop Section 5 (read: his 33/46 is limited ONLY by the static six-row certificates, regions I/II; his gap lemma
and closing step equal our Theorem G at general t, window top 1-2t/3 = 24/46), and the one-adaptive-row searches of rounds 4-5.
- Static six rows at t = 0.70 FAIL on the region left even with window top 0.52 (r6scan.py): worst (0.518,0.053,0.053) 0.717,
  (0.454,0.423,0.032) 0.7145. So beating 33/46 needs a fourth member.
- NEW REQUEST: let G avoid Z = P1 u P2 u P3 (all three pairwise intersections) plus S. Then the 2-covers of E1,E2,E3,G are
  only P_i x (Q_i cap G), i = 1,2,3 (P_i x P_j pairs miss G). Hand count for (x,eps,eps): 5 rows win for x up to ~0.55 at t = 2/3.
- Earlier "one adaptive row fails at (0.52,0.01,0.01)" (tune.py) was an artefact of restricted requests AND of the weak
  12-atom local search in lib.py (it reported 0.77 where an explicit cover gives 0.65; pat4.py). New exact CP-SAT evaluator
  ex4.py + adv4x.py (worst over maximal reply vertices; value is monotone in G's masses, so maximal vertices suffice
  for a fixed request; convex for a fixed mask pattern). (0.01,0.01,0.52), request Z + 0.1267 of Q3: worst 0.6417 < 2/3.
- THE REGION THE PROOF NEEDS (rigorous chain, general t; lam = (2-t)/3, b = 1-2t/3 (Theorem G), h(p) = 1-t/2-p/2).
  Let p0 = least intersection in W = (t/2, b]. If p0 >= lam: the balanced reply to E1,E2 has traces < p0, hence <= t/2,
  hence (Step 1 with beta = p0-1) <= 2-t-2p0: region B_res = {p0 in [lam,b], q,r <= min(h(p0), 2-t-2p0)}.
  If p0 < lam: region C = {p0 in (t/2,lam], q,r in [0,t/2] u [p0,h(p0)]}. NOTE region.py's "cube" version needs the
  unrestricted B (q,r <= h(p)), which is strictly harder: (0.0731,0.3932,0.5136) and (0.0106,0.3256,0.5024) at t=0.70 are
  lost there but are NOT in B_res.
- SCAN AT t = 0.70 (scanR.py, grid vertices of B_res and C; static6 = CP-SAT 6 rows; else search4 request search):
  EVERY grid point won. Static wins most; adaptive member needed at (eps, y, p) with eps = 0.02, e.g. (0.02,0.02,0.5)
  [request Z + 0.16 of Q3], (0.02,0.4333,0.4333) [request 0.016,0.342,0.342 of P1,P2,P3: part of Z only], (0.02,0.47,0.36).
  So f(k,9) <= 0.70k + O(1) looks reachable by: Theorem G at t=0.70 + p0 case split + these certificates. Heuristic only:
  grid points, not regions; values are CP-SAT feasible solutions (upper bounds), so wins are genuine at those points.
  Region C (p0 < lam): all 57 grid points won. Region B_res: grid points that search4's narrow search missed were then won
  by one4.py (broad random requests, unconstrained adversary):
    (0.02,0.30,0.50)       R = [0.02, 0.2209, 0.2072, 0.0739, 0.0044, 0.1735]   (static 0.7117)
    (0.1167,0.1167,0.5333) R = [0.1167, 0.1167, 0.2106, 0.0751, 0.0045, 0.1764] (static 0.7167; this corner (d0,d0,b) is what
                           stops Javilop's static chain at 33/46)
  Pattern of winning requests at the corners: all of P1,P2 (the small intersections), about 0.21 of P3, 0.075 of Q1, 0.17 of Q3.
    (0.02,0.2333,0.5333)   R = [0.02, 0.2333, 0.1125, 0.2334, 0.0789, 0.0219]   (static 0.72)
    (0.1167,0.2333,0.5333) R = [0.0123, 0.2333, 0.3955, 0.0021, 0.0553, 0.0016] (static 0.7183)
  (0.2333,0.2333,0.5333): static 0.70 with 2 CP-SAT workers (search4 run); 1 worker only found 0.7167, so ex4 static
  values with num_workers=1 and tl=5 are weak upper bounds: retry before calling a point lost.
  RESULT: all 41 + 57 grid points of B_res and C at t = 0.70 are won (static or one adaptive member). HEURISTIC: grid only.
- adv4c.py: the same evaluator with the GLOBAL constraints on G at a minimal window pair (every trace <= d or >= p0; light
  triples with a distant anchor pair excluded). Not yet needed; it is the fallback if some profile stays lost.

## Round 5 (focus, 2026-12-23): Theorem G, closing-step slack, adaptive tests on minimal window pairs
Extends: research round-5 idea 1 (transitivity through X∩Y, from Javilop's preprint), partial.md Theorem F, adv1/tune searches of round 4.
- PROVED (partial.md Theorem G): no pair in (t/2, beta] with beta >= k-2t/3, 2k/3 <= t <= 3k/4  ==>  tau <= max(t, 2ceil(k/3)).
  At t = ceil(2k/3): window (k/3, 5k/9]. New Step 3: D avoids k-beta points of X∩Y plus up to k-2beta+d-1 points of Z\Y. Every step re-checked with integers.
  General-t form: a (9,2)-family with tau > t+1 has a pair meeting in (t/2, k-2t/3]. At t = 0.70: (0.35, 0.533]; at t = 0.72: (0.36, 0.52].
- CLOSING STEP HAS LARGE SLACK (heuristic; closing.py, hallcl.py, clcheck.py, clshow.py). Arbitrary A, 4 rows, all 15 Venn atoms of B_1..B_4:
  the best general 4-row covers give worst values of about 0.58 at beta = 13/24 and 0.65 at beta = 1/2 (t = 2/3). The Hall layout of Step 6
  (row j contains A∩B_j) is tight at 5/9 and fails below it (0.708 at 13/24, even "need-based", where points with no partner get no row).
  The LP covers broadcast A∩T_j (A's points lying in 3 B's) to all rows and put A's private and degree-2 points in only 1-2 rows.
  So the window top is limited by Step 2 (13/24, research's alternative proof, not yet written) and Step 3 (8/15), not by the closing step.
  Gain at most 5/9 -> 13/24. Not written up: a hand proof needs a non-Hall cover for every Venn configuration (28 masses).
- MINIMAL WINDOW PAIR: let p0 = the least intersection in (t/2, 5/9]. If p0 > (2-t)/3, the balanced reply has traces < p0, hence <= t/2,
  and (Step 1 argument with beta just below p0) every pair <= t/2 is <= d0 = 2-t-2p0. So the profiles left are (p0, y, z), y,z <= d0.
  ONE ADAPTIVE ROW + 5 static (tune.py, vertices only, heuristic) at t = 2/3 FAILS everywhere tested: (0.52, {0.29,0.15,0.05,0.01}, ...) 0.70-0.727;
  (0.54, 0.25, 0.25) 0.737; (0.505, 0.32, 0.32) 0.713. Typical worst reply: F = (P1 minus R) plus almost all of Q1.
  At t = 0.70 one row wins (0.5,0.3,0.1), (0.5,0.3,0.3), (0.475,0.35,*), (0.44,0.35,*), (0.39,0.455,*) and loses (0.5333,y,z) with
  small y,z (0.71-0.726) and (0.43,0.433,0.433) at 0.7167. So even beating the claimed 33/46 needs at least 2 adaptive rows.
  TWO ADAPTIVE ROWS (adv2.py, weak search): (0.52,0.01,0.01) -> 0.671; (0.54,0.25,0.25) stays 0.719 (no gain over static).
- THE (x, eps, eps) DISCONTINUITY. With p_2 = p_3 = eps -> 0, Q_2 and Q_3 (mass 1-x each) stay live but pair only with the tiny P_2, P_3.
  In the limit P_2, P_3 cost nothing (put them in every row), and Q_2 ∪ Q_3 become "singletons" that need one row each. Static: 2/3 + x/6 > 2/3.
  In the game a singleton dies as soon as a reply misses it, so adaptivity should win, and 2 rows nearly do (0.671). Corner profiles
  (p0, d0, d0) are the hard ones, and they sit at the Step 1 boundary (the pair E_1,E_3 meets in exactly d0).

**Read `papers/papers.md`:** digest of FKW 1999 (f(k,7) <= 7k/8 by a good-triple lemma; the same method as our Theorem C) and Kostochka 2002 (Erdos asked whether complete hypergraphs are asymptotically worst, which is our c_r = 1/(nu_r-1) conjecture). Neither paper covers r = 8, r = 9 or nu_r.

**Read `epad_submissions.md`:** all ten erdosproblemaday.com submissions on 644, summarised. Moreno has f(k,8) <= 4k/5 and an r = 7 window theorem. No one has posted r = 9 work.

## Round 4 (focus, 2026-12-23): r = 9, evaluator fix, adaptive search, Theorem F
Extends: research round-4 ideas 1-3 (evaluator bug, Theorem F, one adaptive row) and Javilop's closing step (1+4+4 edges).
- PROVED (partial.md Theorem F): if no two members meet in (t/2, ceil(7k/12)], t = ceil(2k/3), then tau <= ceil(2k/3)+1.
  This shrinks Theorem D's window (k/3,2k/3] to (k/3,7k/12]. Steps: distant pairs are <= d = 2k-t-2beta (balanced request plus Theorem C);
  no 3 pairwise distant members; closeness is transitive (a count inside Y, the ONLY step needing 7/12); two classes; 1+4+4 closing by Hall.
  Research's 5/9 version: I could not verify its transitivity (8/15 claim). The closing step itself works at 5/9.
- NEW EVALUATOR cov.py (local search over spectrum families plus exact GLOP LPs; drops atoms with no bad pair, merges twins).
  It gives UPPER bounds only, with explicit covers. lib.py keeps a pattern library with dual-price screening: about 500 LPs/s.
  Corrected static values at t=2/3 (upper bounds): (1/2,1/3,0) .6905, (4/9,4/9,0) .7083, (5/12,5/12,0) .6875, (1/2,1/3,1/3) .70,
  (5/9,1/3,1/3) .711, (4/9,1/3,1/3) .689, (5/12,5/12,5/12) .683, (4/9,4/9,4/9) .685, (1/3,1/2,1/2) .6875.
- ONE ADAPTIVE ROW (adv1.py, map1.py; the reply vertices plus random interior points were tested, so this is heuristic):
  it wins at 2/3 for (1/2,1/3,0) [request 1/3 of P1 + 1/3 of P2], (5/12,5/12,0) [same], (1/2,1/6,1/6) [1/3,1/6,1/6].
  Not won by one adaptive row: (1/2,1/3,1/3) best 0.6875, (5/12,5/12,5/12) 0.674, (4/9,1/3,1/3) 0.670, (4/9,4/9,0) 0.6825,
  (5/9,2/9,2/9) 0.68. Two adaptive rows (adv2.py) found nothing better, but that search is weak.
- STATIC LIMIT OF THE THREE-ANCHOR SCHEME (region.py): with the region the balanced request leaves (cube [0,(2-t)/3]^3 plus
  p in [lam, 1-2t/3], q,r <= min(1-t/2-p/2, 2-t-2p)), static 6-row covers fail at t = 0.70 and 0.71. The worst profiles found are
  (b, 0.24, ~0) and (b, 0.38, ~0) with values about 0.718-0.722. So static rows stall near 0.72, consistent with Javilop's 33/46 = 0.7174.
  Note: L is DISCONTINUOUS at p_i = 0, because a tiny P_i makes the whole of Q_i live (each Q_i point needs a row).
- DEAD, AND WHY (important): the "confined adversary" experiments (confined.py, confscan.py, conf2.py, lostmap.py, pairgame.py,
  step.py, play.py). The adversary fixes S with |S| = k+t and always replies S \ request. At t = 2k/3 exactly, this is the complete
  family on 5k/3 points, which IS a (9,2)-family with tau = t+1. So the player MUST lose those games: they test nothing.
  The many "LOST" results there (for example the disjoint opening after the balanced (4,4) reply) carry no information.
  With slack t = (2/3+eps)k the confined adversary is illegal (binom(S,k) breaks (9,2)). Any game search must keep slack
  eps > 0, or use the random-replier LP of round 2.

## Round 3 (focus, 2026-12-23): r = 9 at the conjectured 2/3. Two sessions; the first was cut off before writing notes.
Extends: research round-2 light-triple lemma, research round-3 idea 1 (FKW windows at r=9), the b_s(G) static relaxation.
- PROVED (partial.md Theorem C): light-triple lemma for r = 6+3n. A triple with empty common intersection and pair
  intersections <= t/2 gives tau <= t whenever t >= 2k/(n+2).
- PROVED (partial.md Theorem D, new this session): if no two members meet in (t/2, T] points (T = max(t, 2k-2t)), then
  tau <= t. At r=9 with t = ceil(2k/3): window (k/3, 2k/3]. Proof: E_2 avoids t points of E_1, and E_3 avoids the remaining
  k-t points of E_1 plus 2t-k points of E_2 \ E_1. All three pairwise intersections are then <= t, hence <= t/2 by hypothesis,
  and Theorem C applies. This is the r=9 analogue of the r=7 middle-window theorem (structure.tex), without the entropy argument.
- EXACT STATIC MAP (exact_static.py / static_map.py: CP-SAT, integer masses; static_cont.py: SCIP, slow, 40 s per point).
  OLD map12.txt and seeded.py/g9.py are HEURISTIC and too pessimistic (they said (1/3,1/3,0) is 0.722; the exact value is 2/3).
  Do not trust them. smapc12.txt = exact L on the 1/12 grid with k=120 (some points NOTOPT within 20 s; those values are upper bounds).
  OK at 2/3: the whole light region; (1/2,1/2,1/2); (2/3,1/3,1/3); (5/12,5/12,1/3); (5/12,0,0); (1/3,1/3,0).
  [ROUND 4: every value with some p_i = 0 here is WRONG (isolated-Q bug); see round 4.] BAD: (1/2,0,0) 0.7167; (5/12,5/12,0) 0.7083; (1/2,1/2,0) 0.75; (3/4,1/4,1/4) 0.7083; (5/12,1/4,0) 0.6833.
  L is NOT monotone in p (more overlap shrinks the Q classes).
- WHERE THE STATIC METHOD STOPS: a pair in the window. With |E_1 ∩ E_2| = x in (5k/12, 2k/3] and E_3 disjoint from E_1 ∪ E_2
  (allowed to the adversary: E_3 only has to avoid E_1 ∩ E_2 plus 2k/3-x more points), the profile (x,0,0) is statically bad (checked at x = 1/2 only; 5/12 is exactly 2/3).
  With x = 0 (disjoint opening) the reachable profiles include (1/2,1/2,0), bad. So any proof of c_9 = 2/3 needs adaptive rows
  or another anchor choice exactly for "window pairs". One adaptive step did not close (1/2,1/2,0) in the first session's
  heuristic runs (adapt1.py, 0.733), but those runs used the weak heuristic static evaluator, so re-test with exact_static.
- Longer CP-SAT runs (few.py, 90 s): (5/12,1/3,1/3) <= 0.683, (1/2,1/3,1/3) <= 0.70, (7/12,1/3,1/3) <= 0.708, (5/12,5/12,5/12) = 0.683
  (proved optimal), (5/12,5/12,1/3) = 2/3 (proved optimal). For the unproved points the lower bound stays at the trivial 1/2.
  CP-SAT needs symmetry breaking (rows are interchangeable) or LP-dual cuts to prove optimality.
- WHY THE WINDOW (k/3, 2k/3] CANNOT BE SHRUNK BY THIS SELECTION: if E_1 ∩ E_2 = y, forcing both |E_3 ∩ E_i| <= a costs
  2 - 2a - y, so a >= 2/3 - y/2. The binding case is y = 0, i.e. disjoint openings. A family with no two members meeting in
  fewer than delta*k points would get the window (k/3, 2k/3 - delta/2]. Not written up; small gain.
- r = 7 has no light-triple lemma of this kind: with 3 shared rows plus one common row, Hall's condition for I = {1,2,3} reads
  4t - P >= 3k, so at t = 3k/4 it forces P = 0 (pairwise disjoint, trivial).

## Next (round 7)
1. TOP: TURN THE t = 0.70 SCAN INTO A PROOF OF f(k,9) <= 0.70k + O(1) (beats Javilop's 33/46 = 0.7174, the best claim).
   The theory is all in place (round 6 section): Theorem G at t = 0.70, the p0 case split into B_res and C, Theorem C.
   What is missing is certificates over REGIONS, not grid points:
   (a) finish the grid: rerun scanR.py B with one4.py-style broad random requests as fallback (search4's 7 Z-type seeds are too narrow);
       add finer grid points near q or r = 0 (eps = 0.005, 0.01) because of the p_i -> 0 discontinuity;
   (b) certificates: split the profile region into simplices; per simplex, a request affine in the profile and, for each piece
       of the joint (profile, reply) polytope, ONE mask pattern checked by LP at all vertices of that piece (fixed pattern =>
       LP value convex in the masses => vertices suffice). Static simplices: one pattern at the 4 vertices;
   (c) rounding: fractional cover -> integer cover with O(1) extra load (floor every x_{a,S}; leftover < 31 points per atom; put them on one mask).
   If the margins at t = 0.70 are too thin for few pieces, prove t = 0.71 first (still < 0.7174).
2. Then push t down (0.69, 0.68) with the same scan; the global reply constraints of adv4c.py are the next resource.

## Old Next (round 6)
1. TOP: corner profiles (p0, d0, d0), p0 in (1/2, 13/24], d0 = 4/3-2p0, which are hard for the triple game (0.72 even with 2 adaptive rows).
   Do NOT keep playing the triple game there. Use the global structure: E_1,E_3 and E_2,E_3 meet in exactly about d0, so the Step 1 request on
   the pair (E_1,E_3) returns a member whose traces are about p0, i.e. a NEW window pair at minimal size. Look for a configuration of 4-5
   members (two window pairs sharing E_3, say) where a light triple or a Theorem-G-type class argument is forced. Separate the regimes:
   class arguments for p0 near 13/24, the triple game (2 adaptive rows) for p0 well below 1/2, and the (x,eps,eps) family.
   CONCRETE FORCING TOOL (round 5, unchecked sketch): at the corner the Step 1 request on (E_1,E_3) (avoid I = E_1∩E_3 and halves U_1, U_3 of
   size p0-1/3) is TIGHT. So the reply E_4 is either light with both (contradiction), or meets E_1 (or E_3) in EXACTLY p0 points, and then
   contains all of E_1 \ (I ∪ U_1). The player chooses U_1. With U_1 = E_1 \ (I ∪ P) (sizes match exactly: p0-1/3), the alternative is E_4 ∩ E_1 = P.
   So corner configurations are rigid: the replies contain prescribed sets. Near the corner (y = d0-delta) the same holds up to delta/2.
   Push this into a stability argument: a rigid chain E_1,E_2,E_3,E_4,... should give a light triple or a Step-2 type contradiction.
2. Write up research's Step 2 alternative (13/24) plus a non-Hall closing proof. Closing has slack (0.58 at 13/24), so this should work.
   The proof needs a uniform cover rule. The candidate from the LP: A∩T_j in all rows, other A-points in 1-2 rows, V-points need-based. Gain: window top 13/24.
3. Full game search with eps slack (t = 0.68-0.70) and 2-3 adaptive rows, with requests not limited to static-solution rows. Needed for any
   bound below 33/46. Rigorous version: fixed-mask covers are linear in the reply, so cover the reply polytope by mask regions.
## Old Next (round 5)
1. DONE in round 5 (Theorem G). Was: transitivity of closeness for beta in [5k/9, 7k/12) (partial.md Theorem F, remark (i)). The bad configuration is
   X~Y~Z with X,Z distant, |X∩Z| <= d (d in (k/6, 2k/9]), |X∩Y∩Z| > 2beta-k. An unbalanced request avoiding X∩Z gives D close to
   exactly one of X, Z (the traces are disjoint). Then look for a light triple or a 3-distant set built from D, Y and the classes. Success gives
   window (k/3, 5k/9]. Then attack the window by a lexicographic choice of pair (research round-4 idea 5).
2. Game searches with slack: repeat adv1/map1 at t = 0.68 (not 2/3) to see which profiles one adaptive row wins with margin.
   Static rows stall near 0.72 (region.py), so any proof of c_9 < 0.717 must use adaptivity or the global window structure.
   Round-4 attempts at item 1 (all failed):
   (a) a D distant from both X and Z costs 2k-2beta-c > t unless c >= d;
   (b) the balanced D is close to exactly one of X, Z, which gives no contradiction by itself;
   (c) USEFUL FACT: since no 3 members are pairwise distant, the set C_A of members distant from A is pairwise close for EVERY A,
       with or without transitivity. So the closing step works as soon as some A has tau(C_A) > ceil(k/3). But tau(N[A]) <= k-beta
       only, and that gives tau <= k-beta+k/3 = 7k/9 at beta = 5k/9. A better bound on tau(members close to A) would replace transitivity.
   (d) Three pairwise close members always share a point (2beta > k), so 4 B's are necessary in the closing step.
## Old Next (round 4)
1. DONE in round 4 (partly; see above). Was: an EXACT one-adaptive-step evaluator for r=9 at t = 2k/3. Use exact_static.py's CP-SAT model with s = 5 rows
   and atom classes refined by the reply F (in F or not in F). Remaining bad pairs are those with an endpoint in F. The adversary
   places F's k points on non-requested atoms. Run it on the disjoint opening (1/2,1/2,0) and on window pairs (x,0,0) with
   x in (5/12, 2/3]. If one adaptive step plus 5 static rows wins there, Theorem D plus a case split on whether window pairs
   exist could give c_9 = 2/3. The adversary's choice set is a polytope and L is not concave in it, so grid the reply (not only
   its vertices) before believing a win.
2. The disjoint board game at 7 moves, continuous value: is it <= 2/3? Discrete: (k,t) = (6,4) lost, (7,5) won (board.py).
   Try (9,6) and (12,8) with board.py plus symmetry reduction. If it is lost in the limit, c_9 = 2/3 needs edges outside E_1 ∪ E_2,
   or it suggests (it does not imply: the replies must also satisfy (9,2) among themselves) a family on 2k points with (9,2)
   and tau > (2/3+eps)k. Theorem B allows up to 0.8k on 2k points, so families on 2k points are a genuine disproof test of the
   conjectured formula at r=9 (not of 644 itself).

## Round 2 (focus): r = 12 = q^2+q via AG(2,3), and the online game. Done; see "Round 2 details" at the bottom.
No new proved result in round 2. partial.md is unchanged. The main output is a computed signal, shown below:
the random-replier barrier seems to occur exactly at r = 7 and r = 12, not at r = 6, 8, 9.

## Main finding
nu_r := max fractional matching number of an INTERSECTING family of nonempty subsets of [r].
- Proved: f(k,r) >= ceil(k/(nu_r-1)) for all k,r. Exactly the 1992 values for r=3..6; ceil(3k/4) at r=7; 5k/7 at r=8.
- Proved: tau(F) <= n/nu_r + r for families on n vertices, so the formula is tight when n <= nu_r k/(nu_r-1).
- nu_3..nu_9 = 3/2, 5/3, 9/5, 2, 7/3, 12/5, 5/2, certified exactly (nucert.py, check_wit.py). So f(k,9) >= 2k/3.
  nu_r <= max_s min(s, r/s). nu_12 <= 3, nu_13 <= 13/4.
- CONJECTURE: c_r = 1/(nu_r-1) for all r. It would settle both questions. All that is missing is the upper bound for large n.

## Structural lemma (proved, not used)
tau(F) >= t+1 implies tau*(F) >= 1 + t/k. Proof: w an optimal fractional cover, S its top t vertices, theta = min w on S.
An edge E avoiding S has 1 <= w(E) <= k*theta, so w(S) >= t/k, and w(X) >= w(S)+w(E) >= 1+t/k.
Dually, F lies in {E : w(E)>=1} and there is a distribution on F with every vertex density <= 1/(1+c).

## Attacks and where each stopped
1. Existence of c_r by blow-up. Layered product: an edge must contain F-edges in >(1-1/r) of the layers for (r,2) to survive.
   Then either S kills 1/r of the layers cheaply, or (using random layerings) the edge grows, because lines through one
   point disagree on whether to use it. No layering works for all S at once.
2. Existence by games. With a fixed number N of test edges the scaled value converges as k->inf (heuristic, not written up).
   Passing N->inf needs atoms smaller than 2^N/k; sampling needs a union bound over 2^{O(k)} sets S against exp(-eps^2 k).
3. Minimax/fixed point for the upper bound. If all test edges lay in a set of <= nu*c*k vertices, a partition weighted
   by the optimal H wins at once (that is Theorem B). Points outside the partition are uncontrolled. Averages over many
   edges are fine, but r=7 edges are too few to realise an average (a discrepancy problem). This is the real obstacle.
4. Non-threshold block-symmetric families (profiles P on d equal blocks, r=7, exact MILP: prof.py, search.py).
   d = 2,3,4, about 30 families: best c about 0.6. Constant 7-tuples + Fano already force n_v <= 7/4 * p_v in some block.
   Only small, symmetric, sampled P were tried, so this is evidence only. BUG WARNING: scan.py and prof.py's own cost()
   give false values c = x when n = x (a block swallowed whole costs 0 to kill); search.py has the corrected cost().
5. Perturbation around the single-block 3/4 family, any d. Write n_v = n0_v + eta*m_v, sum m_v = 1, profiles b0 + eta*u, sum u = 0.
   Near the Fano centre a 7-tuple is bad iff sum_i u^i <= 4m coordinatewise. To have c = 3/4 + eta(1-sigma), P must meet
   every {u <= y} with sum y = sigma. But 7P contains the translate P+6p, so 7P meets those too, forcing sigma >= 4.
   So c <= 3/4 - 3*eta: 3/4 is a strict LOCAL maximum among block-symmetric families (sketch, first order only).
   A counterexample must be far from the single block.
6. Upper bounds for larger r by hand: E1,E2 plus an a x b grid of edges avoiding (E1 n E2), row i of E1, column j of E2 gives
   about k/(2-1/a-1/b), with a few extra edges so that no point is in all grid edges. Never below k/2.

## Best next ideas
- TOP (round 2). Make r = 9 the main target for an upper-bound proof, not r = 12. Against the proportional random
  replier, the r = 9 value RISES above the conjectured k/t = 3/2 for small rho; this is certified by explicit H. r = 12 DIPS
  below 2, which is heuristic. So an adaptive-query proof of f(k,9) <= 2k/3 + O(1) is not excluded by the
  BARRIER.md-type obstruction. Concretely: run the r = 9 light-triple scheme (research.md idea 1) and handle heavy triples
  with an adaptive stage. Before that, map the static b_6(G) region with the LP (research technique 'Hall or LP covers').
- Prove the dip claim: for r = 7 (Fano) and r = 12 (AG(2,3)), d k*/d rho at rho = 0 is negative for EVERY optimal H.
  For r = 6, 8, 9 it is positive. Guess: a barrier exists iff the optimal fractional matchings are tight designs
  (all histories of size s with s*nu = r, the equality case of (*)). Then r = 13 (PG(2,3)) would also have a barrier,
  and r = 10, 11 would not. Check r = 10, 11, 13 with randadv.py, but seeds are needed (random starts are too weak).
- Prove the upper bound for block-symmetric families globally: the "6 equal edges + 1 chosen by density" trick from attack 5
  is the only step found that uses arbitrary (non-convex) P.
- Test the conjectured formula at r = 8 (5/7) and r = 9 (2/3) with multi-block families; beating it would be informative.
- Get Kostochka 2002 and check whether nu_r or Theorem A is already there.

## Round 2 details (2026-12-23)
Extends: BARRIER.md random replier (cartiyoungercousin), research round-2 ideas 2, 8 and 9, and the light-triple/board-game picture.

A. RANDOM REPLIER AS AN LP (randadv.py, randrun.py). Universe of mass U. Each step the player names mass 1, and the reply
   removes the named mass plus a fraction rho of every other history atom. Final histories must lie in an intersecting
   up-set H on [r]. For fixed H and rho, max U is an LP. Local search runs over maximal H by flipping minimal members.
   k*(rho) = (V-1)(1-rho) is the largest edge/query ratio at which the player beats this replier. At rho = 0, k* = nu_r - 1.
   Results (best H found, ratio k/t):
     r=6 : k*(.01,.02,.05) = 1.0034, 1.0068, 1.0173 > 1.      RISES (r=6 is solved; consistent).
     r=7 : k*(.02,.05,.1) = 1.3314, 1.3297, 1.3300 < 4/3.     DIPS. t/k = 0.752 reproduces BARRIER.md exactly. Sanity check passed.
     r=8 : k*(.01,.03) = 1.40043, 1.40145 > 7/5 (seeded with the r=8 witness).   RISES.
     r=9 : k*(.005,.01,.02,.03,.1) = 1.5006, 1.5013, 1.5027, 1.5088, 1.532 > 3/2.  RISES (certified: an LP value with an explicit H).
     r=12: k*(.01,.02,.05) = 1.9951, 1.9903, 1.9889 < 2; 2.002 at rho = .2.  DIPS. This is only what local search found, so it is
           not a proof that the barrier exists. Slope about -0.49, against -0.1 for r=7.
   Meaning: at r = 9 (and 8) adaptive-query proofs reaching the conjectured constant are NOT ruled out by this barrier.
   At r = 12 the same online obstruction as at r = 7 apparently returns, although research guessed nu'_12 = nu_12 would prevent it.
   The two-edge restricted number nu' is not the relevant invariant. The leak behaviour of the optimal H (whether leaked
   rows can replace named mass) is.
B. DISJOINT-START BOARD GAME, exact and discrete (board.py, a faster version of bip.py; board n x n, request |P|+|Q|=T,
   reply |P'|+|Q'|=K=n). Moves needed:
     n=3,T=2:7 | n=4,T=2:11 | n=4,T=3:7 | n=5,T=3:>9 | n=5,T=4:6 | n=6,T=3:12 | n=6,T=4:8 | n=6,T=5:6 | n=7,T=5:7 | n=8,T=5:>7 | n=8,T=6:7.
   r=9 needs 7 moves at T/K = 2/3: it is lost at (6,4) and won at (7,5) and (8,6). r=12 needs 10 at T/K = 1/2: lost at (4,2) [11] and
   (6,3) [12]. (8,4) timed out at 280 s. Discrete granularity makes these losses inconclusive: they are at the exact ratio
   with no O(1) slack. research.md's strip estimate (8 moves for r=12) is wrong against two-sided padding: the exact count is 11-12 at small n.
   Not pursued further. Even a won board game covers only the disjoint opening.
C. BOX FAMILIES FOR r >= 8 (boxfam_core.py, boxcegar.py): d blocks with profile box a <= e <= b, exact (r,2) test by MILP
   over intersecting H. Too slow: one infeasibility proof takes 52 s at r=8 and times out (60 s) at r=9, even for the complete
   family. The CEGAR hill-climb at r=7, d=2 reached only 2/3 in 4 min. DEAD for now unless the MILP gets symmetry breaking
   (for example fix edge 1's history pattern) or the H are restricted to known optimal fractional matchings.
D. Hand attempt (not written up): f(k,12) <= 2k/3 + O(1) by E1 = S1+S2+S3, then F_ij avoiding S_i+S_j, then requests S_i + (parts of
   Y_i = F_ij n F_il). It works unless all |Y_i| > 2k/3. That forces Z = F12 n F13 n F23 with |Z| > k/3, and squares then need 9 > 8.
   Stuck there. It would give only 2/3 < 0.68 (Crick's r=10 claim), so it has low value.
