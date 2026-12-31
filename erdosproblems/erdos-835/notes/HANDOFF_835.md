# Erdős #835 — handoff (keep current; newest first)

## NOW 2026-12-30 07:20 UTC: cyclic LSQS(14) nonexistence CERTIFIED (drat-trim). cyc20 depth-2 cubes all UNKNOWN at 30 min (run cancelled). Cyclic LSTS(19) exists. No CI runs active. CircleCI: TeranUpchurch org only; builds get cancelled on push and stopped starting (unresolved). Next: new ideas for cyc20 or the general proof; see resume log.
## (earlier) RESUMED 2026-12-29 late (no cyclic LSQS(14) found: UNSAT; cyc 16/20/22/26 pending): CI runs 52654451808 (16 LSQS jobs) and 52657667902 (cyclic LSQS 14/16/20) running; see ERDOS_TRIAGE_2026-12-29_resume.md.
## (earlier) PAUSED 2026-12-29 by user. Nothing running (local jobs stopped, CI runs 52570528728 / 52576432848 cancelled, no results yet).
To resume: re-dispatch on <separate-compute-repo> `par.yml` (bench-d) with jobs like "lsq 20 3 base", "lsq 20 4 base", "lsq 20 4 m16",
"lsq 14 4 m10", "lsq 16 4 m12", and the gluing tests "lsq 20 0 g2" (variant gM is committed locally in
C:/Users/teran/<separate-compute-repo>/scripts/genlsq.py but NOT pushed yet). Local equivalents: erdos835_scripts/lball.py, lglue.py.
Facts so far: lq 8 SAT on CI; D(10)=5 reproduced by `lsq 10 4 m5/m6`; v=10 two-point gluing UNSAT (240 s).

**Problem.** χ(J(2k,k)) ≥ k+2. Open only for k even with k+1 prime; smallest open case k=16 (J(32,16)).
A (k+1)-colouring ⇔ a large set of S(k−1,k,2k) (k+1 disjoint designs partitioning all k-sets).
Compute repo (public, neutral names): <separate-compute-repo> — `scripts/genpar.py` modes two/one/edge/lsq/lq, workflow `par.yml` (bench-d).
Local scratch: see `erdos835_scripts/` here. Main log: `ERDOS_TRIAGE_2026-12-28.md`.

## Current leading lead (2026-12-29 evening): reduction to large sets of SQS
- Derive a (k+1)-colouring of J(2k,k) at any j-set J: colour of J∪Y for Y a (k−j)-subset of [2k]−J ⇒ a large set of
  S(k−1−j, k−j, 2k−j) with k+1 classes. j=k−3: large set of STS(k+3) (these EXIST, Lu/Teirlinck) — no obstruction.
  **j=k−4: a large set of SQS(k+4), i.e. LSQS(v) with v=k+4 (v−3 = k+1 disjoint SQS(v)).**
- Literature: LSQS(v) are known only for the trivial v=4 (Etzion 2020, arXiv:2007.09608 "most intriguing question");
  D(8)=2, D(10)=5 (we re-derived 5 by SAT), so no LSQS(8), LSQS(10) (⇒ k=4, 6 again).
- ⇒ **No LSQS(20) would settle k=16.**  "No LSQS(v) for all v≥8" would settle #835 for every even k≥4.
- Etzion 2020 (arXiv:2007.09608, intro): "A construction of large set of SQS(n) is known only for the trivial case n = 4";
  Keevash (arXiv:1802.05900) proves large sets of S(t,k,n) exist for n huge, nonconstructive. Best disjoint-SQS bounds:
  Etzion–Hartman SIAM J. Discrete Math 4 (1991) 182–195; Etzion–Zhou J. Combin. Des. 28 (2020) 551–567.
  => LSQS route can settle k=16 (and maybe 18, 22) but NOT all k (LSQS(v) exist for huge v).
- v=10 two-point gluing (4-sets meeting {0,1}) already UNSAT (80 s). Running v=14,16,20 gluing (local glue_*_2.txt).
- Tests: local ball r=3 inside LSQS(10) is UNSAT (156 s cadical). Running: v=14,16,20 at r=3 and full r=4 (local + CI run 52570528728).

## Parity route (structural; both lemmas still unproved for k≥10)
- At a (k−1)-set T of a colouring: signs s(u,v) (u≠v in T^c) of the row maps of the 1-factorizations F^u.
  L1 ⇔ every F^u "parity-uniform" (all two-vertex permutations odd) ⇔ s(u,v)=γ(u)(−1)^{v+[u<v]};
  E ⇔ s(u,v)=s(v,u). Then δ(u)=γ(u)(−1)^u has δ(u)δ(v)=−1 for all pairs: impossible for 3 points. (3-line proof.)
- For one design: every (k−1)-set T gives a 1-factorization F_T of K_k (vertices T^c−b_T, colours T, edge vw colour a iff T−a+v+w ∈ C).
  L1 ⇔ all F_T parity-uniform. Automatic for k=4,6 (all 1F(K_4), 1F(K_6) are PU); ~1% of 1F(K_10) are PU.
- Radius-1 structure at T in a colouring = a large set of p−2 idempotent SYMMETRIC Latin squares of order p=k+1
  (commutative LIQ). k=4: none (= Petersen graph not 3-edge-colourable). k=6: exists (not cyclic). Cyclic ones exist
  for k=8, 12, 16 (verified), so this level gives no obstruction at k=16.
- CI: all k=10 radius-3 local tests of L1′/L2 timed out at 5.5 h (runs 52445602228, 52475183728). Edge-lemma run 52479299768 pending.

## Dead ends (don't redo)
Hoffman/Johnson ratio bounds (exactly k+1), linear/F_p shadow conditions, block intersection numbers, slice-only tests,
Latin-square row/col/symbol parity identity (gives only ∏_{B∈class} S(L_B)=1), single-slice radius-2 k=10 tests.

## Others' work to reuse
Forum thread erdosproblems.com/forum/thread/835: edkirkby (complement closure), KentaKitamura (Hoffman), athvedt
(derived designs kill k=10 via S(4,5,15), k=12 via S(4,5,17)), veljjanoski (Kramer–Mesner searches for S(15,16,32), no
colouring invariant under elements of prime order 19–31; github veljjanoski/erdos835), Bloom (monotonicity).

## Big picture for a FULL proof (2026-12-30, honest assessment)
- #835(k) <=> the odd graph O_k is not a cover of K_{k+1} (partition into k+1 perfect 1-codes; Hammond–Smith: a perfect
  1-code in O_k is exactly an S(k-2,k-1,2k-1)). Spectral/Lloyd/LP/divisibility/intersection-number conditions all pass
  for prime k+1 (checked to p<400), so no "standard" obstruction exists.
- First-moment heuristic: E[#S(t-1,t,2t+1)] ~ exp( n/(t+2) * (log(t+2) + 1 - t) ), n = C(2t+1,t): -> 0 super fast for t>=3.
  So these designs (and a fortiori large sets) should exist only for algebraic reasons (t=1,3,5 do). Proving nonexistence
  for all large t is Delsarte-conjecture-type (perfect codes in Johnson graphs): no known technique.
- Known per-k tools: divisibility (composite k+1), derived-design nonexistence (k=10: S(4,5,15); k=12: S(4,5,17)),
  recursive Johnson bound (fails for most prime k+1; Jordan 2025 shows it is optimal for that method).
- Realistic deliverables: (1) k=16 under symmetry assumptions (our order-17 work; veljjanoski has orders 19-31);
  (2) certified nonexistence of cyclic large sets (done for LSQS(14)); (3) any genuinely new idea for the general case.
