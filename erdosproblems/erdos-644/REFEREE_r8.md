# Referee report on Theorem L (round 8), written between rounds 8 and 9

**Verdict: the hand argument (Steps 1-4, lemmas adB/adC/adBx/adCx) checks out line by line, and the linear tests and root
regions in verify8.py match it. But the CERTIFICATE HAS A GAP, so Theorem L (0.71k) is NOT yet proved.**

## The gap
`verify8.py: pattern_ok` builds the load LP only over `act` = atoms with positive mass AT THAT VERTEX that also have a bad-pair
partner with positive mass AT THAT VERTEX. Atoms whose partners vanish at the vertex are skipped. Step 4 then says "every test is
convex in z, so holding at the vertices it holds on the leaf". That is false for this per-vertex test: at an interior point of the
leaf all those atoms are nonempty and must be covered, and the LP value is continuous, so a vertex that fails once they are
included means nearby interior points fail too.

Example: piece LL, vertex (p,q,r) = (0.355, 0.355, 0). At r = 0, P1 is empty, so Q1 (mass 0.29), whose only partner is P1, was
left out. Just inside the leaf (r = eps > 0), P1 x Q1 pairs exist, Q1 must be in rows, and the best split of the certificate's
own pattern has max load 0.71375 > 0.71.

The correct (convex) test: fix the leaf; let NEED = atoms that have positive mass at some vertex of the leaf AND a bad-pair
partner with positive mass at some vertex of the leaf; at EVERY vertex, split every NEED atom (with its mass at that vertex) and
require all loads <= t. That set of z is convex, so vertex checks then cover the leaf.

`python verify8_strict.py . cert8_prof_B.pkl cert8_prof_LL.pkl cert8_prof_LH.pkl cert8_prof_HH.pkl cert8_rep0.pkl cert8_rep1.pkl cert8_rep2.pkl cert8_rep3.pkl cert8_rep4.pkl`
does exactly this (it also checks masses >= 0, that each linear test is used only in a piece where its lemma applies, and
dedupes vertices exactly). Result: **9 vertex failures**:
- prof_B: (0.43, 0.355, 0) load 0.7231; (0.4675, 0.355, 0) 0.7278; (0.5097, 0.2706, 0) 0.7225
- prof_LL: (0.355, 0.355, 0) 0.7138; (0.43, 0, 0) 0.715; (0.43, 0.355, 0) 0.7231
- rep2: (0.4771, 0.5029, 0, 0.4771, 0.5229) 0.7114; (0.5, 0.48, 0, 0.5, 0.5) 0.7114
- rep3: (0.355, 0.5, 0, 0.355, 0.645) 0.729
Everything else passes (worst load 0.70975). All failures sit on faces where an atom vanishes (r = 0, or w = 0).

## How to repair (suggestions)
1. The engine has the same bug in `eng8.py: lp()` (per-vertex `act`); `find()` already uses a leaf-wide `act`. Make `lp()` use
   the leaf-wide NEED set and re-run the search: the failing leaves must split further or take another pattern/test.
2. Small atoms near r = 0 may need their own argument (e.g. a pattern in which P1 lies in every row costs r per row,
   but Q1 then still needs a row), or a K1/K2/adB-type test; check K2 numerically there: at (0.43, 0.355, 0), K2 fails on 2x+3s.
3. Any new certificate (including the 141/200 files) must pass verify8_strict.py, not only verify8.py.
4. Fix the sentence "every test is convex in z" in Step 4 to describe the leaf-wide NEED rule.
