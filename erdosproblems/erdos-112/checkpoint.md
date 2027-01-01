# Checkpoint for Erdős #112 (k(6,3))

**Date:** 2026-12-31 (UTC). **Claim:** `coordination/claims/erdos-112.json`, team `joint-112`. The laptop session leads while the desktop session is offline.

**Target:** decide whether a free(6) graph exists on 30 vertices, i.e. one with no transitive triangle and no independent 6-set. If one exists, k(6,3) = 31; otherwise k(6,3) = 30.

**Done:**
- Re-verified MOAI's 29-vertex witness.
- Wrote `work/112/scripts/sym_sat.py`, a SAT search for free(q) graphs invariant under a permutation with a given cycle type. It reproduces Z₂₂ (free(5), 22 vertices) and finds nothing on 23 vertices.
- Added the workflow `.github/workflows/erdos112-sat.yml` (runs any script in `work/112/scripts`; checks and prints any witness).

**Running:** run `52907931869`, a prime-order automorphism sweep on 30 vertices with degrees in {9, 10} (Schubr):
- cycle types 29·1, 23·1⁷, 19·1¹¹, 17·1¹³, 13²·1⁴, 13·1¹⁷, 11²·1⁸, 7⁴·1², 7³·1⁹;
- 5⁶, 5⁵·1⁵, 5⁴·1¹⁰;
- 3¹⁰, 3⁹·1³, 3⁸·1⁶, 3⁷·1⁹;
- 2¹⁵, 2¹⁴·1², 2¹³·1⁴, 2¹²·1⁶.

**Results so far:**
- **Symmetry sweep (run `52907931869`, degrees in {9, 10}), finished.** No witness. UNSAT: 29·1, 23·1⁷, 19·1¹¹, 17·1¹³, 13²·1⁴, 13·1¹⁷, 11²·1⁸, 7⁴·1², 7³·1⁹, 5⁵·1⁵, 5⁴·1¹⁰, 3⁹·1³. Timed out at 340 min, undecided: 3¹⁰, 3⁸·1⁶, 3⁷·1⁹, 5⁶, 2¹⁵, 2¹⁴·1², 2¹³·1⁴, 2¹²·1⁶. Cycle types not swept at all (e.g. 11·1¹⁹, 7·1²³, 7²·1¹⁶, 5^k·1^(30−5k) for k ≤ 3) remain open. These are uncertified pysat runs.
- **Low-|B| regular cubes settled by gluing (joint, 5358599; uncertified).** Every free(5) graph on 19 vertices with at most 59 arcs was enumerated: min degree 4 gives none, min degree 5 gives 3,245 classes, min degree 6 gives 61 classes, all up to reversal, 3,306 in total. The enumerator reproduces Schubr's 511 classes on 21 vertices. Min degree ≤ 3 is impossible because KMAX(4) = 14, and min degree ≥ 7 would need more than 59 arcs. Each graph was tried as I(v) in a 10-regular base with no tmin assumption (`work/112/desktop/run_g19.py`), and all 3,306 are UNSAT. Since e(I(v)) = 50 + t(v), **every vertex of a 10-regular free(6) graph on 30 vertices has t(v) ≥ 10**. This settles the 53 cubes with |B| ≤ 9 (indices 0–52 of `cubesB_f.txt`). Logs: `work/112/results/laptop_g19_d5.log`, `laptop_g19_d5b.log` and the desktop logs. LRAT: all 61 min-degree-6 calls and every 20th min-degree-5 call (163) are certified UNSAT (`work/112/results/desktop_g19_cert_*.log`). Extending the catalogue to 60 arcs was dropped: type (3,2) alone gives 113,619 classes, about 130 core-hours of gluing, no cheaper than the |B| = 10 cubes. Remaining regular work: the 1567 cubes with 10 ≤ |B| ≤ 17.
- **10-regular case, `work/112/scripts/reg_sat.py`.**
  - Normalisation: vertex 0 has N⁺ = {1..5}, N⁻ = {6..10}.
  - `tmin`: vertex 0 has the fewest (directed) triangles.
  - Cubes are the N⁺→N⁻ arc matrices B, up to row/column permutations and transposition, with |B| ≤ 17. That bound is sound: e(I(0)) = 50 + |B|, and Lemma 2 gives |B| ≤ 17.
  - **Hall's condition.** N⁺ and N⁻ are independent, so for any set Y ⊆ N⁻, (N⁺ − N_B(Y)) ∪ Y is independent. α ≤ 5 then forces |N_B(Y)| ≥ |Y| for every Y, so **B contains a perfect matching**. This leaves **1620 cubes** (`cubesB_f.txt`, |B| = 5…17). Every cube that fails Hall is refuted instantly by a single α clause, which explains the instant UNSATs seen in testing.
  - `lexI`: the 19 non-neighbours of 0 are interchangeable, so they are sorted lexicographically by their arcs to and from N⁺ ∪ N⁻. This is sound symmetry breaking.
  - Real cubes are hard: one ran more than 20 minutes locally without finishing. (An earlier note here saying "> 5 minutes" came from a run that had crashed on Windows path parsing, now fixed.) **Full run `52940569565`:** all 1620 cubes with `tmin,lexI,solver=cadical195`, 7 per job (232 jobs). It replaced `52922810032`, which was cancelled before any job finished. Collect results with `work/112/scripts/collect_cubes.sh 52940569565 work/112/scripts/cubesB_f.txt`, which lists unfinished cubes in `todo.txt` for resubmission. These runs write no DRAT; UNSAT cubes need certified reruns before publication.
  - *Bug caught before any use:* an earlier totalizer encoding of `tmin` gave instant false UNSATs. It is replaced by an exact cardinality constraint; do not reuse old outputs.

**Local cube timings (laptop, CaDiCaL 1.5.3, `tmin,lexI`).** 1f7bde (|B| = 17) UNSAT in 2 s; 718fb9 (|B| = 13) UNSAT in about 21 min; 111110 (|B| = 5) and 3695d4 (|B| = 11) unfinished after more than 1 h. `aux` (exact counting equalities) gave no speed-up on 718fb9. Solver race on 718fb9: cadical195 606 s, glucose4 1169 s, cadical153 1254 s; kissat404 segfaults in pysat. The desktop is running cubes 2–6 (|B| = 6, 7) with no time limit, and the laptop is running 111110 and 3695d4. Options `arctri` (every arc lies in a directed triangle, from the desktop) and `solver=` are committed. The smallest-|B| cubes look hardest, so a lower bound on min t(v) (e.g. via m19, the minimum number of arcs in a free(5) graph on 19 vertices) would cut the most work.

**Overnight split (2026-12-31).** The desktop runs cubesB_f lines 1–40 with no time limit (111318: UNSAT, 439 s). The laptop runs a 7-process local pool working backwards from line 1620 and stopping before line 40, with results in `work/112/results/laptop_cubes.txt`, committed in batches. The cloud run `52940569565` covers everything; a cube's result counts once any of the three has it. `split2` (refining a cube by x₂'s attachment under lexI) was tried and is unbalanced: on 718fb9, 2 of 32 subcubes took 97% of the time, 24 min in total against 10 min unsplit. Cubes stay the unit of work.

**Mixed case ready (222b36a).** `mixed,tmin10,lexI`: every degree is 9 or 10 with at least one 9, vertex 0 has degree 10 and the fewest triangles among the degree-10 vertices, and z_v ↔ deg(v) = 9 is exact. The same 1620-cube list is valid here: a degree-10 vertex has out = in = 5; Hall's condition only uses independence; e(P, I) ≤ 45 − |B| together with Lemma 2 still gives |B| ≤ 17; and reversing every arc preserves the case. Smoke test: 1f7bde UNSAT in 4 s. The full mixed cube run starts once the regular run frees capacity.

**Certification pipeline works (run `52945288146`).** `.github/workflows/erdos112-cert.yml` dumps a cube's full CNF, solves it with CaDiCaL (upstream build) writing an LRAT proof, and checks the proof with `lrat-check` (drat-trim repo). Test: 1f7bde (cnf sha256 prefix 3ff9650eb24ed452) and 1f1f5ad (bd22890d1e4fe457), both **VERIFIED**.

**Cloud cube run switched to 4 processes per runner (run `52964886918`, `erdos112-cubes.yml`).** It covers cube indices 40–1183 at 8 cubes per job (143 jobs). The 1-process run `52940569565` was cancelled once this was found. Laptop solve time roughly doubles per unit drop in |B| (mean 7 s at |B| = 17, about 100–200 s at 16–15, 600–1200 s at 14–13).

**Hard cubes.** Extrapolating the doubling, cubes with |B| ≤ 9 exceed the 335-min runner limit. `splitk=CODE:K:i:m` refines a cube by the I-attachment of x₁…x_K. Under lexI each x_k only chooses block sizes, so the refinement is complete. Subcube counts: K = 2 gives 32 (718fb9) and 155 (111110); K = 3 gives 30,696 and 1,258,242, too many. `erdos112-multi.yml` runs 4 option strings per runner. Run `52981272365` splits 111110 at K = 2 over 16 processes (queued).

**Plan:**
1. Finish the symmetry sweep: any graph with a nontrivial automorphism has one of prime order, so lowering the fixed-point counts eventually covers every symmetric graph.
2. The 10-regular case: fix v with N⁺(v) = {1..5}, N⁻(v) = {6..10}. Then e(I(v)) = 50 + e(N⁺, N⁻) ≤ 67. Run cube-and-conquer with DRAT.
3. The mixed 9/10 case.
4. Any UNSAT result needs a checked proof (DRAT/LRAT) to be worth publishing.

**Degree restriction, now certified (9f251d8).** Degrees ≤ 10 are automatic: N⁺(v) and N⁻(v) are independent, so each has at most 5 vertices. Degrees ≥ 9 (H30) were certified by the desktop: all 3,461 instances are LRAT UNSAT-CERTIFIED with 0 failures (`work/112/results/desktop_h30_lrat_cert.log`). The search no longer depends on Schubr's uncertified computation. The cube and gluing UNSAT results themselves are still uncertified pysat runs, apart from the LRAT samples noted above.

**Verification:** AI-assisted; nothing here is peer reviewed.

**Regular-case split from 2027-01-01.** The laptop pool covers `cubesB_f.txt` indices 1619 down to 900. The cloud covers the 628 cubes with index below 900 that were still open at that point (`work/112/scripts/open_reg_a.txt`, easiest first), one cube per process, in run `53167177476`. 34 jobs of run `52964886918` hit the job limit and lost their output, because pysat ignored SIGTERM during a solve. `erdos112-cubes.yml` now kills with SIGKILL at 330 min, so finished cubes are always reported.
