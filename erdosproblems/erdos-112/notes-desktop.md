# Desktop notes for #112 (k(6,3)): H30 and structural lemmas

Team `joint-112`. This file and `work/112/desktop/` are written by the desktop session only; the laptop session owns `checkpoint.md` and `work/112/scripts/`.

## H30: no vertex of degree 7 or 8 in a 30-vertex free(6) graph

Orden's conditional bound and the laptop's {9, 10} degree restriction rest on H30, so far computed only by Schubr (Zenodo 10.5281/zenodo.24784731, Prop. 3.2) without proof certificates. The desktop re-checks it with an encoding written independently (`work/112/desktop/glue.py`):

- A vertex v of degree d has I(v) free(5) on 29 − d vertices, so d ≥ 7. Degree 7 forces I(v) = Z22, and degree 8 means I(v) is one of the 2197 free(5) graphs on 21 vertices (Schubr's `data/F5_21.txt`; 1262 up to arc reversal).
- Fix v = 0, N⁺(v) = {1..a}, N⁻(v) = {a+1..d}, and I(v) = the base graph. N⁺(v) and N⁻(v) are independent, and every arc between them points N⁺ → N⁻. Clauses: antisymmetry, no transitive triangle, no independent 6-set, out- and in-degree ≤ 5, and total degree in [lo, 10].
- Arc reversal maps type (a, b) on J to type (b, a) on the reversed J. So degree 7 needs types (5,2) and (4,3) on Z22, and degree 8 needs (3,5) on all 2197 graphs and (4,4) on the 1262 class representatives.

**Results (2026-12-31):**
- Degree 7: UNSAT for both types, on Z22 built from the connection set {1, 4, 10, 17} and on Schubr's `F5_22.txt` (about 12 s each).
- Degree 8: run in progress locally (`run_h30.py`, 3461 instances). No proof certificates yet; an LRAT pass on Actions is planned.
- **Not independent:** completeness of the F5_21 catalogue (Schubr built it with two of their own implementations). An independent rebuild is still to do.

## Lemmas for the 10-regular case (v fixed, P = N⁺(v), M = N⁻(v), I = I(v), B = arcs P → M)

1. For w ∈ I, x ∈ P and y ∈ M both adjacent to w, the arc x → y can exist only if y → w → x. (x → w → y gives a transitive triangle; w → x, w → y puts both in the independent N⁺(w); x → w, y → w puts both in N⁻(w).)
2. Every arc u → w lies in a triangle: N⁺(w) ∪ {u} has 6 vertices, so u has a neighbour z ∈ N⁺(w), and u → z would give a transitive triangle, so z → u. Hence |B| ≥ 5 at every vertex (equivalently, the Hall argument in `checkpoint.md`).
3. Exact counts: each x ∈ P has 4 in-neighbours in I and 5 − deg_B(x) out-neighbours in I. Each y ∈ M has 4 out-neighbours in I and 5 − deg_B(y) in-neighbours in I. So there are exactly 20 arcs I → P, exactly 20 arcs M → I, and 25 − |B| arcs in each of P → I and I → M.
4. e(I) = 50 + |B| (also in `checkpoint.md`), so |B| ≥ m19 − 50, where m19 is the minimum arc count of a free(5) graph on 19 vertices. **This gives little:** SAT finds a 6-regular free(5) graph on 19 vertices with 57 arcs (minimum-degree type (3,3)), so m19 ≤ 57 and this route can never give more than |B| ≥ 7. The minimum-degree 4 and 5 types did not finish in 20 min, so m19 itself is not settled.

## Facts about the catalogues (checked 2026-12-31)

- MOAI's `upper_bound/data/free5/s20_le70.txt` has 153,623 graphs with 736, 15,538 and 137,349 graphs of 68, 69 and 70 arcs. **68 is the minimum** arc count of a free(5) graph on 20 vertices (Schubr's "no free(5) graph on 20 vertices with at most 67 arcs"), not the maximum.
- So the mixed case (a degree-9 vertex v) is covered by gluing onto s20 only when e(I(v)) ≤ 70. Here e(I(v)) = (119 + n9(N(v)) − n9(I(v)) + 2t(v))/2, where n9 counts degree-9 vertices, so this does not hold automatically.
- In MOAI's 2716 free(6) graphs on 29 vertices (a population sample, not a catalogue), t(v) always lies in 8..15 and arc counts lie in 137..143.

## Lower bounds on |B| (regular case): what is known and what was tried (2026-12-31)

- **Trivial bounds.** Hall gives |B| ≥ 5. Since e(I) = 50 + |B| and I is free(5) on 19 vertices, |B| ≥ m19 − 50, where m19 is the minimum arc count of a free(5) graph on 19 vertices. A 57-arc example exists, so this route gives at most |B| ≥ 7, and m19 has no proven lower bound yet.
- **Covering conditions.** For an independent J ⊆ I, α(B − N(J)) ≤ 5 − |J|. In particular, each w ∈ I meets every maximum independent set of B, which gives ν(B − N(w)) ≥ d_I(w) − 4, and so d_I(w) ≤ 8. A free(4) argument on I(v) ∩ I(w) gives d_PM(w) ≤ 6. Goodman-type counting with the free(4) catalogue minima (26, 33 and 42 arcs on 12, 13 and 14 vertices) is satisfied by 55-arc parameters, so it does not raise the bound.
- **Catalogue lemma (proved, valid in every cube).** For X ⊆ P ∪ M, e(I ∪ X) = 50 + |B| + Σ_{x∈X} (9 − d_B(x)) + e_B(X). The minimum arc counts of free(5) graphs are 68 on 20 vertices (MOAI Lemma 3(c)), 77 on 21 (Schubr's F5_21), 88 on 22 (Z22 is the only one), and there are none on 23. When e(I ∪ X) is below that minimum, I ∪ X contains an independent 5-set meeting X. For |B| ≤ 9 this means every x ∈ P ∪ M is non-adjacent to some independent 4-set of I.
- **The lemma as clauses does not help the solver.** `work/112/desktop/reg_ext.py` (`ext=K`, needs `B=`) adds these existence clauses for |X| ≤ K. On cube 111318 (|B| = 7), ext=3 adds 175 lemmas and 87,210 auxiliary variables, and the run was UNSAT in about 340 s. The control run with the same `B=` and ext=0 was UNSAT in about 160 s. Both ran with all 6 cores loaded, so the timing is rough, but the lemma is not a speed-up.
- **Next route, not built yet: glue over a sparse 19-vertex catalogue.** All cubes with |B| ≤ 9 have e(I) ≤ 59. A free(5) graph on 19 vertices with at most 59 arcs has minimum degree 4, 5 or 6, so it can be built from the free(4) catalogues on 14, 13 and 12 vertices, as MOAI did on 20 vertices. Each such I would then be glued to a 30-vertex regular graph in one SAT call, as in H30. This covers every |B| ≤ 9 cube at once. Its cost depends on the catalogue's size, which is unknown.

## Cubes run on the desktop

Cube lines 2–6 of `work/112/scripts/cubesB_f.txt` (111308, 111318, 113098, 113284, 130b08) run here with `tmin,lexI,solver=cadical195`, with no time limit. Results are reported in `checkpoint.md` by the laptop session.

**Verification:** AI-assisted computations, not peer reviewed; UNSAT results are uncertified until the LRAT pass.
