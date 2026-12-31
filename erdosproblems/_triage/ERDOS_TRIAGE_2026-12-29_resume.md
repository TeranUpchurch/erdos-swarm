# 835 resumed 2026-12-29 (after pause)
- k=10 T-ball radius 2 with F_T free: 4/4 TIMEOUT (1500 s) — inconclusive; fixed random F_T: all UNSAT (uninformative).
- CI relaunched: run 52654451808 (16 jobs: lsq 14/16/20 at r=3, r=4 full, partial mK, gluing g2/g3).
- v=10 gluing analysis: for a fixed 1-factor F_c of 8 points there are 8 STS(9) completions with 12 triple-disjoint pairs,
  so the v=10 obstruction is global (partition), likely a small-case effect.
- NEW: cyclic LSQS search (cyclsq.py): points Z_p+{A,B,C}, p=v-3; one SQS(v) meeting every orbit of x->x+1 once.
  v=8: none, v=10: none (both instant, consistent with D(8)=2, D(10)=5). v=14,16,20 running (+ multiplier symmetry).
  Significance: a hit = first nontrivial LSQS ever (design-theory first) and kills the LSQS obstruction for k=16;
  "none" at v=20 => no 17-colouring of J(32,16) invariant under an order-17 element cycling the classes
  (complements veljjanoski's prime orders 19-31).
- Extra symmetries on cyclic LSQS (multiplier x->mx, swaps/rotations of the 3 fixed points) are trivially impossible
  (e.g. m=-1 forces {0,A,x,-x} and {A,B,x,-x} into S, sharing a triple; commuting swaps force an 18-point sub-SQS). Uninformative.
- Plain cyclic search: v=14 > 15 min locally; moved to CI run 52657667902 (cyc 14/16/20, cadical+kissat, 5.5 h).
- LEMMA (easy): an order-17 automorphism of a 17-colouring of J(32,16) is a 17-cycle + 15 fixed points and must CYCLE the
  17 classes (if it fixed a class, deriving at 12 fixed points gives an SQS(20) with an order-17 automorphism fixing exactly
  3 points; the block through those 3 points would be invariant, contradiction). Deriving at 12 fixed points gives a CYCLIC
  LSQS(20). So "no cyclic LSQS(20)" => no 17-colouring of J(32,16) with an automorphism of order 17 (fills in below
  veljjanoski's prime orders 19-31). Same for k=18 with cyclic LSQS(22).
- Forum thread 835 re-read 2026-12-29: unchanged (comments closed). eigensolver notes constant-weight-code bounds
  A(2k,4,k) fail for prime k+1 ([Jor25] shows recursive Johnson bound is best possible there).
- RESULT: NO cyclic LSQS(14) (Z_11 + 3 fixed points). CI run 52657667902: cadical and kissat both UNSAT in ~4 s
  (unit {0,A,B,C} in S is WLOG); local pysat UNSAT 45 s; controls (orbit-only, SQS-only) SAT. Not yet DRAT-certified.
- Queued: cyc 16/20 (run 52657667902), cyc 22/26 (run 52659448749, for k=18, 22), plus local cyc 16/20 (cyc_local_*.txt).
  If cyc 20 is UNSAT: produce a DRAT/LRAT certificate (cadical --lrat / drat-trim) before claiming
  "no 17-colouring of J(32,16) with an order-17 automorphism".

### 2026-12-30 03:10 UTC: compute reshuffle (cloud-first)
- Stopped the local pysat cyc16/cyc20 job (same instances run on CI with newer CaDiCaL + Kissat).
- Cancelled LSQS batch 52654451808 after 1.7 h with no answers (v=14/16 are solved-k test beds; v=20 balls look hopeless).
- New: scripts/runcubes.py + workflow bench-e (cube.yml). Splits cyc v by the blocks of {0,1,A} and {0,1,B}
  (x,y in Z_p-{0,1}, x!=y; complete after the {0,A,B,C} unit). v=20: 210 cubes, 30 slices, 1800 s/cube. Run 52668493239.
  Local check: v=14 cubes UNSAT in 3-6 s each.
- CircleCI is linked only to erdos-swarm (public), not <separate-compute-repo>. Config .circleci/config.yml + branch `cubes` are ready
  in <separate-compute-repo> (8 slices, 420 s/cube) and run as soon as the user follows the project in CircleCI.
- Still running: cyc 16 / cyc 20 whole (52657667902), cyc 22 / cyc 26 whole (52659448749).
- 03:25 UTC: user followed <separate-compute-repo> in CircleCI. Config retargeted to v=22 (k=18 order-19 case) slices 0-7 of 40,
  420 s/cube, so it does not duplicate the GitHub v=20 cubes. First CircleCI pipeline (commit 2286a56) reported
  status "error" at once; cause unknown (CircleCI login in the browser pane expired, public API says project not found).
  GitHub v=22 slices 8-39 are not launched yet.
- CircleCI findings (read in the browser pane after the user signed in):
  * Build 1 (commit ec6268b, v=20 depth-2 slices 0-7 of 30, 420 s/cube) ran 33 min: 32 cubes, ALL UNKNOWN at 421 s.
    So depth-2 cubes need far more than 7 min each. GitHub run 52668493239 gives them 1800 s.
  * Builds 1 and 2 were both cancelled within 5 s of each other (canceler null), and later pushes (pipelines 4, 5) were
    created with no workflows ("Not Run"), even though the config compiles with no errors. Most likely the free
    credits ran out; the org settings page would not load for me. The user can check under Plan > Usage.
- runcubes.py now has DEPTH=3 (also fixes the block {0,1,C,z}; B<->C swap gives y<z): 1365 cubes for v=20.
  v=14 depth-3 cubes: UNSAT in 0-1 s. CircleCI config is set to calibrate 8 depth-3 v=20 cubes at 1200 s when it runs again.
- CircleCI moved: user set up <separate-compute-repo> under the TeranUpchurch org (30,000 free credits, 0 used). Do NOT use the other
  org (circleci/S2gX...). Config guard: workflow runs only when pipeline.project.slug is gh|github/<separate-compute-repo>.
  Trigger = push to branch `cubes`. First run: commit b1e80b7, 8 depth-3 v=20 cubes at 1200 s.

### 2026-12-30 ~06:30 UTC: theory — equivalent forms (all-k route)
- Mendelsohn 1970 (Can. J. Math. 22, 1010-1015): S(t,t+1,2t+2) is complement-closed and exists iff S(t-1,t,2t+1) exists;
  in S(t-1,t,2t+1) every two blocks intersect, and t must be odd.
- Consequence: chi(J(2k,k)) = k+1  <=>  chi(J(2k-1,k-1)) = k+1 (derive at a point; lift by complements).
- In the odd graph O_k ((k-1)-subsets of [2k-1], adjacent iff disjoint) each class is independent (intersecting) and each
  closed neighbourhood {v} u (k-1)-subsets of v^c is a (k+1)-clique of J(2k-1,k-1)... so it is rainbow.
  => #835 for k  <=>  O_k has NO partition into k+1 perfect 1-codes  <=>  O_k is not a covering graph of K_{k+1}.
  (Hammond–Smith: perfect 1-code in O_k <=> S(k-2,k-1,2k-1); this is the large-set version.)
  Eigenvalue check: O_k has eigenvalue -1 only for k even (k odd = composite k+1 case dies here at once).
- Spectral/LP: every relation of the Johnson scheme sees the colouring as perfect (all u_a in E_{k-1}); divisibility
  passes for prime k+1, Schur-closure is automatic. So no scheme-theoretic obstruction: a proof must be combinatorial.
- Cyclic LSTS(w) (Z_{w-2} + 2 fixed), necessary for cyclic LSQS(w+1): w=9 SAT, 11 UNSAT (p=9 composite), 13 SAT, 15 SAT,
  19 (p=17): no answer in 10 min unbroken. Now gencl.py (unit {0,B,C}, cubes by the B-partner Y of 1, Y ~ 1/Y:
  Y in {2,3,4,5,8,10,11,16}) running locally (9 jobs, 90 min). If all UNSAT => no cyclic LSQS(20) => no 17-colouring
  of J(32,16) with an order-17 automorphism.
- CircleCI: every running job was cancelled whenever a new commit was pushed (even to another branch), and the last push
  (branch run, 0714aa7) produced no build at all. Depth-3 cube results were lost (cancelled ~1 min before 1200 s).
  CircleCI login via GitHub fails in the browser pane (reCAPTCHA-protected); waiting for the user to log in once.
- Forum re-read 06:45 UTC: eigensolver's "k<=500 except 16,112,256,268" was RETRACTED by its author (float precision);
  the recursive Johnson bound fails for most prime k+1 and [Jor25] shows it is the best that bound gives. So k=16,18,22,...
  are all open (the gameruchral71 repo's correction note repeats the retracted claim).
- Bloom (forum, 31 Dec 2025): monotonicity chi(J(2k,k)) >= chi(J(2k-1,k-1)) = chi(J(2k-1,k)) >= chi(J(2k-2,k-1)).
  So chi(J(2m,m)) >= m+3 for all m with m+1 composite would finish #835. Restricting our colouring: a #835 colouring for k
  gives an optimal (m+2)-colouring of J(2m,m), m=k-1, whose classes are residual designs (k-3)-(2k-2,k-1,k/2) of distance 4.
- Other active repos (do not duplicate): EuclidProofs/euclid-erdos-835 (Lean, k=16 via S(4,5,21) Kramer–Mesner search),
  stokes/erdos835-palomar (Lean, composite case), conjectures.io bounty (1337isnot1337/solved-conjectures#236).
- 06:10 UTC Actions audit (user: don't clog Actions): cancelled 52657667902 (cyc 16 = solved k=12 test bed; cyc 20 whole is
  covered by the cube split) and 52659448749 (cyc 22/26 whole, ~4 h, no answer, hopeless vs cubes). Launched 52691968679:
  cl 19 / cl 21 / cl 25 whole (cyclic LSTS, tiny; k=16/18/22 necessary conditions; CaDiCaL+Kissat).
  Still running: 52668493239 depth-2 cyc20 cubes (16 running, 14 queued; first results ~06:40). If those time out at 30 min,
  cancel the rest of that run.
- 06:30 UTC: cyclic LSTS(19) (Z_17+2) EXISTS: all 8 cubes SAT locally (29-478 s). So the derived necessary condition does
  not kill cyclic LSQS(20). Cancelled 52691968679 (cl 19/21/25 on CI: low value now).
- New workflow bench-f (cert.yml): CaDiCaL --no-binary proof + drat-trim; run 52692110392 certifies cyc 14 (no cyclic LSQS(14)).
- Intersection numbers (block and non-block) of every derived design S(t,t+1,t+p), t=2..p-2, p prime < 80: all
  nonnegative integers. This classical test kills nothing.
- J(6,3) 5-col UNSAT / 6-col SAT (sanity). J(10,5) 7-col: no answer in 20 min (Bloom's chi(J(2m,m)) >= m+3 route untested at m=5).
- Jacobian/cover check (theory): a cover O_k -> K_{k+1} needs (Z/p)^{k-1} as a direct summand of Jac(O_k)_p (fibre size
  C(2k-1,k-1)/p is prime to p by Kummer). Laplacian eigenvalue p has huge multiplicity, so this is almost surely satisfied.
- 06:55 UTC: depth-2 cyc20 cubes on GitHub: 112/112 UNKNOWN at 1800 s each (16 slices x 7). Cancelled the rest of run
  52668493239 (same outcome expected). The 210-cube split is not enough; cyclic LSQS(20) needs a new idea (or is SAT and
  hard to find). Depth-3 calibration never completed (CircleCI cancellations).
- CERTIFIED (bench-f run 52697391723): no cyclic LSQS(14) (Z_11 + 3 fixed): CaDiCaL UNSAT, drat-trim "s VERIFIED",
  proof 25 MB, CNF sha256 prefix ea7dad42a3d3a98d (gencyc.py 'cyc 14 x'). Not a #835 case (k=10 is settled), but it is a
  clean design-theory fact and the method/certificate pipeline is ready for v=20.
- Brouwer's table (aeb.win.tue.nl/graphs/Johnson.html): chi(J(10,5))=8, chi(J(12,6)) in 8..9, chi(J(14,7)) >= 10,
  chi(J(9,4))=8. So Bloom's chi(J(2m,m)) >= m+3 holds for m=3,5,7; the bounds come from unbalanced subgraphs
  (e.g. J(12,5): 792/A(12,4,5)=792/80 -> 10). Jordan 2025: recursive Johnson bounds cannot do prime k+1 in general.
- Extension test (scratchpad ext.py): fixing the A-derived cyclic LSTS(19) and solving cyclic LSQS(20) takes > 10 min,
  so enumerate-and-extend is not obviously cheaper.
- gencg.py (cyclic LS of S(t,t+1,p+t), Z_p + t fixed; what an order-p automorphism gives after deriving at p-2-t fixed
  points): sanity p=5 t=2 UNSAT, p=7 t=2 SAT, p=7 t=3 UNSAT, p=7 t=4 UNSAT, p=11 t=3 UNSAT (9 s), p=11 t=4 UNSAT (8 s);
  p=13 t=4 (no S(4,5,17) exists at all) no answer in 400 s; so p=17 t=4 will be hard too.
- ext.py enumerate-and-extend: no extension finished in 25 min. Dead.
- BreakID runs (bench-g 52698965788): cyc 16 (control), cyc 20, cyc 22, 300 min.
- Image test (scratchpad imtest.py): is 1 in Im(I+A) over F_l, A = odd graph O_k (necessary for one perfect code)?
  k=4 (l=2,3,5,7), k=6 (l=2..11): yes; k=8 (l=2,3): yes, although no S(6,7,15) exists (divisibility). So it is weaker
  than divisibility: useless. Dropped.
- BreakID control cyc 16: no answer after 1 h, so symmetry breaking is not a quick win.
- 08:30 UTC launched 'cg 17 4' (cyclic LS of S(4,5,21), the stronger order-17 instance) plain (par.yml) + BreakID (sym.yml).
- LEMMA_order17.md written (reduction: an order-17 colour-permuting automorphism => cyclic LSQS(20) and cyclic LS S(4,5,21)).
