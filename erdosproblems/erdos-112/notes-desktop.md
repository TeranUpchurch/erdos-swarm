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
- **Catalogue route for |B| ≤ 9 (in progress, see below).**

## Settling every regular cube with |B| ≤ 9 by gluing (2026-12-31, done; LRAT pending)

**Claim.** In the 10-regular case, if no free(5) graph H on 19 vertices with 55–59 arcs can be glued as I(v), then t(v) ≥ 10 at every vertex. Every cube with |B| ≤ 9 is then UNSAT.

**Why the catalogue is complete.**
- e(I(v)) = 50 + t(v), and Hall gives t(v) ≥ 5. So a vertex with t(v) ≤ 9 has e(I(v)) in 55..59.
- Let H = I(v) be free(5) on 19 vertices and w a vertex of minimum degree δ, with type (a, b).
  - H − N[w] is free(4) on 18 − δ vertices, and KMAX(4) = 14, so δ ≥ 4.
  - 19δ ≤ 2·59, so δ ≤ 6.
  - N⁺(w) and N⁻(w) are independent in H, so a, b ≤ 4.
  - Reversing every arc of G keeps the regular case, so it is enough to list H up to reversal, which allows a ≥ b.
- So H arises from a free(4) graph J on 14, 13 or 12 vertices (complete catalogues: 1, 1786 and 120,265 graphs) as listed by `enum19` with type (a, b), a ≥ b, a + b = δ:
  - δ = 4: (4,0), (3,1), (2,2) on F4_14;
  - δ = 5: (4,1), (3,2) on F4_13;
  - δ = 6: (4,2), (3,3) on F4_12.

**`work/112/desktop/enum19.cpp`.**
- The header comment derives every condition. The search uses compatibility bitsets and three prunes:
  - an arc budget;
  - a degree shortfall (e(A,B) ≥ Σ (δ − 1 − |N_J(u)|) on each side);
  - forced A→B arcs.
- Every output graph is re-checked from scratch: oriented, no transitive triangle, no independent 5-set.
- **Validation:** with J from F4_14 and F4_13 and at most 80 arcs, it lists exactly Schubr's 511 classes (up to reversal) of free(5) graphs on 21 vertices with ≤ 80 arcs. The counts match at every arc count (77: 3, 78: 31, 79: 142, 80: 335).
- `dedup.py` removes duplicates up to isomorphism and reversal (WL-hash buckets, then exact isomorphism tests).

**Results so far.**
- δ = 4: no graphs.
- δ = 5: 3,245 classes up to reversal, all with exactly 59 arcs (`work/112/results/desktop_free5_19v_mindeg5.txt`).
- δ = 6: (4,2) gives 213 labelled graphs and (3,3) gives 1,265; together 61 classes up to reversal (57 arcs: 1, 58: 1, 59: 59), `work/112/results/desktop_free5_19v_mindeg6.txt`.
- So there are 3,306 classes in all, and no free(5) graph on 19 vertices has fewer than 57 arcs.

**Gluing: `work/112/desktop/run_g19.py`.**
- One incremental CaDiCaL 1.9.5 formula for the regular case:
  - out = in = 5 everywhere, no transitive triangle, no independent 6-set;
  - N⁺(0), N⁻(0) independent, with arcs only N⁺ → N⁻.
- Symmetry: N⁺(0) and N⁻(0) are each sorted by their arcs to and from I(0). These are two permutations of disjoint vertex sets that leave each other's sort keys unchanged, so the sorting is sound.
- No tmin assumption: an UNSAT result rules out every vertex with t ≤ 9, not only the minimum one.
- Each H is given as assumptions on the I(0) arcs, about 4 s per graph.
- δ = 5: desktop 0–1299, laptop 1300–3244. All 3,245 UNSAT (`desktop_g19_d5.log`, `laptop_g19_d5.log`, `laptop_g19_d5b.log`).
- δ = 6: all 61 UNSAT (`desktop_g19_d6_batch1.log`; the complete δ = 6 list has the same 61 classes as batch 1).
- **LRAT sample (`cert_g19.py`):** the same base formula with H as unit clauses, solved by the CaDiCaL 1.9.5 binary with an LRAT proof, checked by `lrat-check`. All 61 δ = 6 calls and every 20th δ = 5 call (163) are UNSAT-CERTIFIED, about 15–20 s each (`desktop_g19_cert_d6.log`, `desktop_g19_cert_d5_every20.log`). Certifying all 3,306 would take about 15 core-hours.

**Extending to 60 arcs (for |B| = 10): not pursued.** Type (3,2) alone gives 113,619 new classes at 60 arcs (from 266,591 labelled graphs), and gluing takes about 4.2 s per graph (100-graph sample, all UNSAT). That is about 130 core-hours for one type, comparable to solving the 72 open |B| = 10 cubes directly, so the cube run keeps those.

**Result (uncertified).** In the 10-regular case every vertex has t(v) ≥ 10, so every cube with |B| ≤ 9 is UNSAT, including the slow low-|B| cubes. Only cubes with 10 ≤ |B| ≤ 17 remain.

## Cubes run on the desktop

Cube lines 2–6 of `work/112/scripts/cubesB_f.txt` (111308, 111318, 113098, 113284, 130b08) run here with `tmin,lexI,solver=cadical195`, with no time limit. Results are reported in `checkpoint.md` by the laptop session.

**Verification:** AI-assisted computations, not peer reviewed; UNSAT results are uncertified until the LRAT pass.

## Desktop status (resumed 2026-12-31, 18:04 PST)

The mixed pool and the hourly commit are running again.
- **Mixed-case pool:** 429 mixed cubes done, all UNSAT (`results/desktop_mixed_cubes.txt`). The remaining 20-cube batches are listed in `work/112/desktop/mixed_queue.txt`, one `LOG|OPTIONS` line for `reg_sat.py` each. The first 5 were interrupted and restart from scratch.
- **H30 LRAT certification: complete (2027-01-01).** All 3,461 gluing instances (F5_21: 2,197, F5_21_convreps: 1,262, F5_22: 2) are UNSAT-CERTIFIED, with no failures (`results/desktop_h30_lrat_cert.log`). CaDiCaL 1.9.5 wrote each LRAT proof and `lrat-check` checked it. So "every degree in a free(6) graph on 30 vertices is 9 or 10" now rests on checked proofs, given that `glue.py` encodes the gluing correctly.
- **Regular cubes with |B| ≤ 9:** settled by gluing (see above); no local regular cubes are running.

