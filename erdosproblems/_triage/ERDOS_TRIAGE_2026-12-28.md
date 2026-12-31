# Erdős untouched-problem triage — 2026-12-28

Scope: targets from `ERDOS_35_HANDOFF.md` (Erdős 114 untouched; Section 1 skip list respected).
Nothing was submitted, claimed, or pushed. No Lean builds were run.

## Ranked picks — all closed off

| Problem | Verdict | Reason |
|---|---|---|
| 680.parts.ii | Research wall | A bad n would have no prime in (n, n + (log n)²/(1+ε)²·(1−o(1))), since prime n+k forces n+k ≤ e^{(1+ε)√k}+C. So it implies prime gaps ≫ (log p)² infinitely often (Cramér-type, open). The CRT route needs Jacobsthal j(y#) ≳ y², far beyond Iwaniec's upper bound or any known lower bound. |
| 680.parts.i | Research wall | Taking k with n+k prime needs a prime within √n of every n (Legendre-strength). The almost-prime route needs n+k with no factor ≤ k², which is the sieve-level-equals-interval barrier. |
| 611.parts.i | ALREADY SOLVED (answer NO) | Davis/Codex, Henriksson, and a Lean proof by Hong Haomiao (PALOMAR-2026-12-19-000234). Already merged here: `proofs/Erdos611.erdos_611.parts.i.lean` is in HEAD. |
| 813.variants.upper | ALREADY SOLVED | Kalaiyarasan, Dec 2026 (c₂ = 1e-14). Merged here: `proofs/Erdos813.erdos_813.variants.upper.lean` is in HEAD. |
| 463 | Research wall | Needs composite m ∈ (n+K, n+y] with every prime factor > y. That is a parity / short-interval barrier (Matomäki–Teräväinen: nothing below x^0.525 even for E₂ numbers). |
| 688.parts.ii | Research wall | Needs a lower bound on survivors of an adversarial one-class-per-prime sieve. Counting only rules out ε > ~1/e. NOTE: lefttosolve2 batch PR #262952 holds an unmerged parts.i file. |

The handoff's "0 posts / 0 claims" data (teorth yaml, last_update 2025-08-31) is stale. Always check
`git ls-tree HEAD proofs/<id>.lean` and Palomar before investing.

## Table scan (24 problems): nothing elementary
- Implies or is equivalent to a famous open problem: 812, 714 (Zarankiewicz), 576 (ex(n;Q₃)), 562 (stepping-up), 495 (Littlewood),
  507 (Heilbronn), 200, 531 (Folkman), 560/558, 102 (↔ #101), 626, 579, 87, 568, 70, 62, 340 (growth).
- `answer(sorry)` estimates: 766.i, 576, 560, 558, 531, 507, 340.isTheta, 201.i, 187.
- Misformalizations, already claimed elsewhere: 766.parts.ii (formal-conjectures issue #8201 / PR #8484) and 70.variants.omega_one (#6550 / PR #7296).
- 222: everything is tagged solved. 177: no Lean file.
- 340._33_mem_sub: greedy Sidon computed to 1e8 (2025 terms); 33 is never a difference. A long shot.

## Chosen next target: Erdős 195 (answer is 3 or 4)
Statement (formal-conjectures): sSup {k | ∀ f : ℕ ≃ ℤ, HasMonotoneAP f k}. Geneson gives ≤5 and Adenwalla ≤4,
both with Lean proofs. There is no `proofs/Erdos195.erdos_195.lean` in HEAD.
- Answer 4 ⇔ every listing a₀,a₁,… of ℤ contains a monotone 4-AP in position order.
- Answer 3 ⇔ some listing avoids monotone 4-APs. That would also give a ℕ-permutation avoiding 4-APs, by restricting to the values ≥ 0.

### Key reformulation (verified reasoning)
Build the listing step by step. Appending y is legal iff for every earlier pair p ≺ q (p placed before q) with
2q − p = y, the value 3q − 2p is already placed. By induction, no 3-AP in position order ever has an unplaced
continuation, so the rule is exactly "no monotone 4-AP". Demands only accumulate, because pairs are never removed.
So if unplaced values form a demand cycle, or an infinite demand chain, the listing cannot be completed.
- Answer 4 means: every legal infinite schedule eventually strands some value.
- Answer 3 means: there is a schedule in which every demand chain is finite.

### Experiments (scripts in the session scratchpad: e195_sched.py, e195_beam.py)
- Demand-driven greedy (smallest |v| first, prerequisites recursively): it fails to place 5, because the prerequisite chain runs off to |v| > 13,000.
- Randomized legal search in windows B = 30, 100, 300 (40 restarts each): the best full coverage of [−m, m] is m = 4, 5, 5.
  It does not improve with B, because every remaining small value becomes illegal.
- Evidence (not proof) leans toward answer 4.

### Session 2 findings (2026-12-28, continued)
**Literature (decisive context):**
- Boon Suan Ho, arXiv 2609.12780 (11 Sep 2026), "A 4AP-free permutation of the positive integers". It SOLVES the ℕ case (answer 3 for ℕ),
  with a Lean 4 formalization at github.com/boonsuan/4ap (no sorry). It does not treat ℤ.
- Geneson, arXiv 2608.12604 (Aug 2026): 4AP-free ω-listable subsets of ℤ can have density → 1. He says explicitly that this gives no
  4AP-free ω-permutation of all of ℤ. So #195 is still OPEN, and the evidence now leans toward answer 3 (a construction).
- My earlier "stalls at m≈5, leans 4" evidence is VOID. The same search stalls on ℕ, where a construction is now known.

**Ho's method** (reimplemented in scratchpad e195_ho.py; it reproduces 0,1,3,2,11,7,15,9,5,6,4,2063,…, and every prefix is safe):
- ◁ = reverse colex on binary (lowest differing bit; the number with bit 1 there comes first).
- Safe(P) ⇔ P followed by the rest in ◁ order is 4AP-free.
- Extend(P,T) recursion: halve the even/odd parts, then splice P·O·E, with O ⊇ the odds < 2·max E.

**Exact safety on ℤ** (proved via 3AP-freeness of ◁ and Ho's property (1)): P is safe iff there is
(i) no 4AP inside P, (ii) no 3AP a≺b≺c in P whose 4th term is unused, and (iii) no pair a≺b in P with c=2b−a, d=3b−2a both unused and c ◁ d.

**Proved obstructions on ℤ:**
1. Constraint chain. For the twisted digit order ◁_s (compare bit k xor s_k), take a pair (p, y) with k = v₂(y−p). It is
   constrained iff p_k ≠ s_k. Fixing it via c = 2y−p moves to v₂ = k+1, so the chain ends iff p's run of bits disagreeing with s is finite.
2. **No-go for Ho's order (s=0) on ℤ.** −1 (indeed every negative) has an infinite disagreement run. After −1 is placed, every
   later y needs 2y+1 or 3y+2 (in u=y+1 terms: 2u or 3u) in the word. Apply this to the later y of largest |u|: the needed values
   must come before −1. That is impossible at all stages. So no all-stages-safe ◁-construction can ever place −1. (Confirmed by
   exhaustive search: there is no safe word [−1, …] containing 1 in window ±12, length ≤ 6, ~4M nodes.)
3. In a splice Q = P·O·E (odds first at bit 0), the circular pattern is a ∈ O, b ∈ E, c = 2b−a and d = 3b−2a both unused.
   - Lemma 2: if O ≠ ∅, the largest |value| of Q is not in E.
   - Lemma 3: if the largest-|value| element a* of Q is odd, every nonzero new even has the same sign as a*.
   - So a ℤ construction must alternate the sign of its record element between stages.
   - Reflections x ↦ 2b−x through two or more points of E generate translations, so closure is infinite unless d = 3b−2a lands in E.
     Any fix must use that route, or a finer than two-block splice.

**Candidate direction:** use a twisted order ◁_s with s a non-eventually-constant 2-adic integer (e.g. s = 1/3 = …0101011).
Then every integer has finite disagreement runs, which removes obstruction 2. The open part is to design the base case
(P ⊆ {0,−1} is no longer at the top of the order) and a splice that defeats pattern 3.

### Session 3 findings: "design twisted Extend" (negative result plus a reduction)
1. **Twisting does not help.** The circular pattern (a in the new first class, b in the new later class, c = 2b−a and d = 3b−2a unused)
   depends only on bit-0 classes. So for every s, c ◁_s d holds (checked on 200k random (s,a,b): 0 counterexamples).
2. **General splice analysis.** New first-class (F) and later-class (L) elements may be shuffled freely without breaking the
   parity recursion. The exact mixed-parity conditions are X1 (2 terms in P), X2 (1 in P) and X3 (0 in P).
   - Ho's merge F-then-L leaves exactly the circular pattern.
   - L-then-F kills X3, but needs closure of L_new under b ↦ 3b−2a (a in P_F), which is infinite.
   - So L-then-F is safe iff P contains no first-class elements.
3. **Universe shifting fails.** Ho is valid in each U_j = [−2^j, ∞). Ho-safe words in U_1 are already unsafe in U_2: the pair (−1,1) brings back
   the −1 obstruction. A word safe in U_j for all large j would be ◁-safe on ℤ, which contradicts the no-go lemma.
4. **Shell reduction** (inspired by Adenwalla's ℤ construction). List ℤ shell by shell, S_i = {L_i ≤ |x| < qL_i}.
   - Each shell is finite, so the ω-order problem disappears. If shells are internally 3AP-free and q ≥ 6, the only cross-shell 4APs are
     near-doubling pairs, which must be listed larger first:
     - (C1) bottom band: |2c−d|, |3c−2d| < L ⇒ d before c (needed only when the lower pair a ≺ b);
     - (C2) top band: |2b−c| < L ≤ Q ≤ |2c−b| ⇒ c before b.
     No chain of forced relations is a 3AP.
   - The strengthened version (C1 unconditional, shell 3AP-free) is INFEASIBLE for shell [2,16): exhaustive, about 4M nodes.
   - The exact version: placing y is legal iff 3q−2p is placed for every earlier 3AP p≺q≺y. y is dead if its required 4th term lies
     outside its shell, and future-dead if p≺q leaves y and w unplaced with shell(w) > shell(y).
     - Without the future-dead check, shell [2,16) is solvable (word in e195_shell2.py output).
     - With it, results are undecided (timeouts) for (L1,q) = (2,8), (2,16), (3,8), (4,4).
5. **Self-similar residue blocks** (X_{k+1} = ∥_{a∈π} (mX_k + a), listing 0, X_1, −1, X_2, …, as in Adenwalla):
   - m = 4: no level-2 survivor over all 720 base blocks × 24 residue orders (exhaustive).
   - m = 8: across 60 twisted 3AP-free base blocks, at most 6 of 8 residue sub-blocks can be placed at level 2.
     X_2 is internally fine (bit-reversal residue orders kill cyclic odd-difference 4APs), so the failures are cross terms with the
     prefix, again through near-doubling pairs.
   - So this family is dead for 4APs, consistent with Adenwalla stopping at 5.

6. **SAT results** (python-sat installed with the user's OK; e195_sat.py, e195_sat2.py, e195_sat3.py):
   - Joint base+shell, Glucose: q = 4 is UNSAT for L1 = 1, 2, 3, 4 (one and two shells). q = 3 has a constant conflict.
   - q = 8, L1 = 2, shell [2,16): SAT. Brute-force check confirms the listing is 4AP-free:
     1,−1,0,15,14,9,12,13,11,5,−9,−11,−15,−5,−3,−10,−13,−14,−7,6,−12,−6,−8,3,8,10,4,7,−4,2,−2.
   - So wide shells are necessary; the bands overlap at q = 4.
   - Shell [16,128) (224 elements) is running with lazy transitivity (e195_sat3.py).

   - Joint two-shell runs (e195_joint2.py, CaDiCaL, lazy transitivity):
     - L1=1, q=8 (|x|<64): SAT, brute-force 4AP-free. Listing saved as e195_joint_L1_q8_k2.txt in the scratchpad.
     - L1=2, q=6 (|x|<72): UNSAT.
     - L1=2, q=8, k=2: timeout.
   - Next for 195: three shells at L1=1, q=8 (|x|<512), and look for scaling structure between the shell orders.
   - Parked 2026-12-28 when the user redirected to #848/#810.

**Unifying picture:** every ℤ obstruction found so far is the near-doubling configuration: a 3AP whose 4th term lies "further out"
than the scale at which the 3AP was completed. ℕ escapes because c = 2b−a < 0 is simply absent. Any ℤ construction must
handle this with larger-first placement in both magnitude bands of every scale, across both signs.

### Next steps
0. (Session 3) Decide the exact per-shell problem with a real SAT/CP solver. Encode position variables plus legality and the
   future-dead clauses; pure-Python search times out at 24–60 elements. Installing pysat or OR-tools needs the user's OK (a download).
   If some (L1, q) shell family is satisfiable with a self-similar pattern, it gives a construction (answer 3). If shells
   are UNSAT for every (L1, q), that is evidence for 4. Then turn the near-doubling band obstruction into a descending-chain proof.
1. Analyse the dead-end states. Are the stranded small values stuck in demand *cycles* (a finite certificate for a given prefix)
   or in chains escaping to infinity?
2. Test the strongest start: a 3-AP-free 2-adic ordering of [−m, m] as the prefix, then try to extend.
3. If stranding is robust, look for a descending-chain proof of answer 4, in the style of the classical 3-AP argument
   (positions of a + 2^k d cannot decrease forever). Use both signs of ℤ, which the ℕ case lacks.
4. Only after a clean human proof: formalize, then verify on `ci-verify-erdos195` (public fork; tarball-fetch + retry pattern).

---
## Erdős 848 — assessed 2026-12-28, dropped
- Sawhney's proof (Problem_848.pdf) is elementary: split by residue mod 25 into the 7, 18 and other classes, apply Lemmas 2.1/2.2, four cases at densities 0.0377 / 0.0358 / 0.0336 / 0.0294, all below 0.04.
- The bottleneck is the error terms. The "+1 per prime ≤ N" term in Lemma 2.2 sums to about π(N), against a slack of only about 0.0013·N, so N0 is around e^1000. Optimistic improvements still leave N0 ≳ 1e12.
- The FC PR proves N ≤ 307 only, so the finite gap is hopeless. Finishing it would also complete a known proof rather than solve the problem for the first time.

## Erdős 810 — started 2026-12-28
- FC statement: ∃ε>0, for all large n, there is a graph on Fin n with ≥ εn² edges and a colouring with n colours in which every C4 is rainbow. Data: teorth issue #499 (exact e(n) for n ≤ 13; circulants reach about 0.26 at n = 21).
- Circulant reduction: Cayley graph Z_n with symmetric S, colour of {x, x+s} is x + h(s), where h(-s) = h(s) - s. With n odd, h(s) = s/2 + e(s), e even.
  - Bad C4 (opposite edges) ⇔ t, u ∈ S with Δ = (t-u)/2, E = e(t) - e(u), and Δ+E, Δ-E both in S (nondegenerate). Adjacent ⇔ k(s) = h(s) - s is not injective.
  - Linear h, i.e. the sum colouring (a+b)/2, needs S free of 3-term APs, so Roth kills it.
- Annealing (scratchpad e810/circ.c), best e/n²: 0.226 (n=31), 0.220 (41), 0.216 (51), 0.197 (61), 0.185 (81). Slowly falling; this does not tell the two answers apart.
- Multiplicative family (e810/mult.c, scan.c): p prime, H of index 6 (p ≡ 7 mod 12), S = H ∪ -H, h = λs on H and (1-λ)s on -H. Density 1/6, and it works for many λ at p ≤ 631.
  - Number of good λ: 28-34 (p ≈ 100), 8 (307), 2 (631), 0 at 439, 727, 859, 1039. It DIES.
  - Reason (Weil): adjacent conditions only force a fixed ratio, (λ-1)/λ ∉ H, but each opposite condition is three coset conditions on affine forms in one variable. That gives about p/6³ + O(√p) solutions, which is positive for large p.
  - So any fixed-index piecewise-linear-on-cosets family over F_p fails. A YES construction needs structure that is not Weil-equidistributed (e.g. F_q^d, or index growing with p). A NO proof would need a removal/counting argument; none found yet.
- F_p² attempts (e810/fq2.c, e810/fieldfam.py). Both families are worse than circulants and get worse as p grows:
  (a) Cayley graph on F_p², colouring x + s/2 + e(s) with e a random quadratic map F_p² → F_p², S a union of level sets of a binary quadratic form Q0. Best e/n²: 0.12 (p=7), 0.08 (p=11). Only |R| = 2 levels survive, because the four labels (Q0(t), Q0(u), Q0(w), Q0(s2)) are not tied together, so the label hypergraph covers almost all 4-tuples. Every found example passed brute-force verification, so the pair reduction is sound.
  (b) F_{p²} with field colouring x + s/2 + c·s², S a union of cosets of the index-m subgroup (m = 8, 12): best 0.125 (p=7), 0.04–0.08 (p=11, 13), and m=8 gives 0 for p ≥ 11. Equidistribution again.
- Lesson: for a YES you need the four labels of each bad pair to satisfy a forced algebraic relation. I showed that linear choices (Δ+E = A t, Δ−E = −B u) force E = σ, which is impossible. So no simple algebraic family over F_q or F_q² is known to escape. Status: research wall; the problem is still open.
- Circulant annealing: e/n² · ln n stays at about 0.70–0.86 for n = 31..127 (0.226 → 0.165). This hints that density decays like 1/log n for circulants, which weakly suggests NO, or at least that circulants are not enough.
- Circulant NO attempt (2026-12-28). Exact reformulation, valid for every n:
  - With colour(x, x+s) = x + h(s), a bad C4 exists iff (adjacent case) h is not injective, or (opposite case) there are s ≠ ±s' in S with h(s) − h(s') ∈ S and k(s) − k(s') ∈ S, where k(s) = h(−s) = h(s) − s.
  - Equivalently: A = h(S), and τ(h(s)) = h(−s) is a fixed-point-free involution of A whose differences x − τx are distinct and form exactly D = S. Validity says τ sends the edges of the Cayley graph C_D[A] to non-edges, apart from the matching pairs {x, τx}.
  - Equivalently: Γ = {(x, τx)} ⊂ Z_n² has all three projections x, y, x−y injective (a partial orthomorphism), and Γ − Γ avoids D×D apart from the trivial pairs.
- Why removal lemmas don't apply directly: Γ has only δn points in Z_n², so Green's arithmetic removal lemma (scale n²) says nothing. Translating by c makes it dense but forgets h. Hypergraph removal fails because colour classes are sparse (δn² triples out of n³). The trivial configurations (degenerate C4s, about δn² of them) are edge-disjoint, but they don't fit a pairwise graph pattern, because the condition c − v1 = k(v1 − v2) is not pairwise.
- For a linear τ (Γ on a line) the bad pattern is a 2-parameter linear configuration, so Szemerédi/Roth gives NO. A general τ needs a "Roth theorem for orthomorphism graphs", which I believe is new research. Parked as a research wall.
- Circulant annealing extended: n=151 gives 0.159, n=201 gives 0.149 (6030 edges). d·ln n ≈ 0.80, 0.79, consistent with the ~0.8/ln n decay.

## Erdős 195, session 5 (2026-12-28)
- Two-shell SAT listing of |x| < 64 (L1=1, q=8), saved in e195_joint_L1_q8_k2.txt. Structure: shell 2 is NOT a scaled copy of shell 1, and residue classes mod 8 are not scaled copies either. Coarse pattern: big magnitudes first, then 16..31, then −8..−15 last.
- Substitution tests (scratchpad/e195sub), all with the SAT base order of |x| < 8:
  - Contiguous blocks block(x) = ±(8|x| + π±(r)): none of the 22266² pairs of 4AP-free permutations is 4AP-free even at depth 2 (|x| < 64).
  - Residue-major (for r in π: list 8x + r over the shell, forward or reversed per r): none of 8!·2⁸ = 10.3M is 4AP-free at depth 2.
  - So rigid substitution rules fail. Any self-similar rule must interleave more finely (the SAT order does).
- Third shell [64,512) with the prefix fixed: SAT running (e195_ext3.py).

---
## Session 6 (2026-12-28 evening): fresh internet survey and ranked shortlist
Sources: the teorth/erdosproblems problems.yaml (live, updated 2026-12-27); erdosproblems.com pages and forum threads;
lefttosolve catalog cross-check (850 open Erdős statements, 239 proved here, 611 still unproved).
Of the 47 problems tagged falsifiable/decidable/verifiable, most now carry 2026 proof claims (AI projects, arXiv).
Unclaimed, concrete targets, ranked:
1. #835 `johnson_chromaticNumber` (∀k≥3, χ(J(2k,k)) ≥ k+2). Ma–Tang settles every k with k+1 composite (Lucas). Open: k+1=p prime.
   Known: a colouring ⇔ LS(k−1,k,2k), a large set of complement-closed S(p−2,p−1,2p−2) (Hoffman equality; KentaKitamura's eigen proof).
   k=10 is dead via S(4,5,15) (Mendelsohn–Hung) and k=12 via S(4,5,17) (Östergård–Pottonen). A forum comment says AgVaZe00 Thm 9 bounds exclude k≤500
   except 16, 112, 256, 268. The smallest open case is k=16. veljjanoski: no S(15,16,32) invariant under AGL(5,2) or PGL(2,31); no colouring is invariant under any 2-transitive group.
   Reformulation (mine): f=ω^c ∈ V_k with values in μ_p ⇔ proper colouring (vanishing sums of p p-th roots). All eigenvalue/counting
   constraints are automatically satisfied when k+1 is prime, so a "nonlinear" obstruction is needed. Each block B gives a Latin square L_B[x][y]=c(B−x+y)
   of order k on the colours ≠ c(B), and L_{B^c}=L_B^T. Equivalent: χ(folded J(2k,k)) = k+1 (a Hoffman colouring).
2. #195 ℤ case (our SAT shell work above).
3. #151 K4-free variant (true for n≤39 by veljjanoski; general open), #677 (counterexample search; Erdős expects none),
   #340 _33_mem_sub (greedy Sidon compute), #1082/#982 (small-n configurations). All low odds.

## Erdős 835: session 6 work (2026-12-28 evening). User-directed: best unworked 700–999 pick from research/erdos-open.md
- Local check: no earlier work on 835 (notes, the swarm folders, git history and transcripts were searched). lefttosolve has the reduction
  `Erdos835.johnson_chromaticNumber.R1` (by @ihateSAS): H1 is the composite case (proved in HEAD), H2 is the k+1 prime case (open; proving H2 closes the problem).
  The pending items for 835 sub-goals belong to other users, not us.
- 700–999 triage: all others are hard. 734 (PBD) is open, but it is not easy: the forum (MalekZ) catalogues 13 failure modes. My variance identity:
  any S ⊂ PG(2,q) has Var|ℓ∩S| = σ(1−σ)q, so plane deletion can't give uniform block sizes. 749: the lower-density version needs new ideas (Tao), and a disproof would imply #28.
- **Radius-2 local obstruction (new, computational)**: SAT on the ball of radius 2 around a vertex B of J(2k,k)
  (scratchpad e835/ball.py, loc.py). UNSAT for k=3,4,5,6,7 (k=6 in about 2 s; odd k is trivial via a parity argument: colour 0 needs a perfect matching on k points).
  Radius 1 is SAT. k=8 ran 45+ min without finishing; k=10 (loc.py) is running with a 6 h cap.
- Clean reformulation of radius 2: L[x][y]=c(B−x+y) is a Latin square on F_p∖{c(B)}; rectangles R={x,x'}×{y,y'} get colour Z(R)=c(B−x−x'+y+y').
  For each colour s, \hat Q_s = Q_s ∪ G(π_s) is a "DF-system" (each row-edge has a perfect matching of columns and vice versa). Each cell (x,y)
  carries a Latin square of order k (the colours of rectangles cornered there) with a prescribed last row/column.
  For k=4 the obstruction is: row-pair perms are forced to be 4-cycles, and sign(σ12)sign(σ23)sign(σ13)=+1 is impossible for 3 odd cycles.
  For k=6, 4 rows force semiregular row differences ((2,2,2),(3,3),(6)) and 5 rows are UNSAT. For k=8, 4 rows allow non-semiregular types.
  Needed: only (b) full plus (c) at-most-one. c0only is SAT for k=6.
- Heuristic: the expected number of radius-2 structures is exp(C(k,2)²·(log(k+1)−~4)), so it is probably UNSAT up to k≈50 (covering k=16, 112?) but likely SAT for large k.
  A full proof for all primes needs a global ingredient. A k=16 SAT proof would be a new partial result (smallest open case).
- Compute policy: TeranUpchurch/erdos-swarm is PUBLIC, so 835 scripts are not pushed there (scoop risk; veljjanoski is active). Use a private repo or CircleCI if the user agrees.

### 835 update (evening)
- Private compute repo TeranUpchurch/<separate-compute-repo> (scripts/gen835.py radius-2 abstraction, scripts/genball.py ball CNF).
  CI run 52432454974: radius-2 k=8,10,12,16. CI run 52442386469: radius-3 balls k=10,12.
- Radius-3 ball, k=8: UNSAT (15.5 s ball.py; 31.9 s genball.py). Radius 2 for k=8 did not finish in 50 min. Radius 3 is the easy certificate.
- Only 3 tracked colour classes: k=4 r=2 UNSAT; k=6 r=2 SAT; k=6 r=3 UNSAT (4.4 s). So 3 colours of the radius-3 ball already clash for k=6.
- Cyclic Latin square fixed: k=4,6 UNSAT instantly; k=8,10 no answer in 10 min.
- Latin-square sign product (rows*cols*symbols) = -1 for n ≡ 2,3 mod 4 and +1 for n ≡ 0,1 mod 4 (empirical, n ≤ 9); a known identity, gives the k=4 style argument a mod-4 flavour.
- k=10 r=3 CNF: 16.5k verts, 7.7M clauses (148 MB). k=16 r=3 would be ~300M clauses: too big; needs a partial third shell or symmetry reduction.
- Partial third shell (rows=3, cols=3) for k=8 was HARDER (>10 min) than the full radius-3 ball.

- Compute repo renamed to <separate-compute-repo> (public, neutral name); local clone C:/Users/teran/<separate-compute-repo>. Workflows bench-a (radius-2 abstraction), bench-b (ball radius r).

### 835: correction and new facts (late evening)
- CORRECTION: k=3,5,7,8 have k+1 composite (already solved by Ma–Tang divisibility). Of our local UNSAT results, only k=4 and k=6 are prime cases, and both are already known. The open cases are k=16 (smallest), then 112, 256, 268 below 500; k=10, 12 are dead by single-class derived designs S(4,5,15), S(4,5,17).
- Two colour classes suffice at k=8 r=3 (UNSAT 0.4 s), consistent with divisibility failure of S(7,8,16) (derived S(4,5,13) has non-integer λ2).
- k=6 r=3/r=4 with 2 classes: SAT (Kramer–Mesner: two disjoint S(5,6,12) exist); 3 classes r=3 UNSAT.
- Sign identity (proved): order [2k] and F_p; σ_T(z)=c(T+z), τ_U(z)=c(U−z). Each edge {v,w} (T=v∩w, U=v∪w) is an inversion in exactly one of σ_T, τ_U, so Πsgnσ_T·Πsgnτ_U = (−1)^{#edges}. Complement closure gives τ_{T^c}=σ_T, so the product is +1, and #edges = C(2k,k)k²/2 is even for even k: no contradiction from this alone.
- So for prime k+1 the problem is: no large set LS(p−2,p−1,2p−2) of complement-closed Steiner systems. k=16 needs either nonexistence of S(15,16,32) (open; derived S(4,5,21) passes divisibility) or of the large set.

### 835 proof roadmap (big picture, keep updated)
Goal: for every prime p=k+1, no partition of C([2k],k) into p complement-closed S(k−1,k,2k).
Facts that shape the plan:
1. Radius k/2 plus complement closure = the WHOLE graph. So k=4 r=2 and k=6 r=3 results are global and reprove known facts
   (at most 2 disjoint S(3,4,8) / S(5,6,12)). The only genuinely local prime-case datum: k=6, radius 2, all 7 colours UNSAT.
2. Single classes exist (k=4,6), and two disjoint classes exist (k=6). So any general proof must use ≥3 colour classes essentially.
3. Divisibility (Lucas) passes for every prime, so counting a single class never works; that is why composite k is easy.
4. k=10,12 are already dead via single-class derived designs (S(4,5,15), S(4,5,17) nonexistence: computer-found, radius ≥5).
Decision tree:
- CI: radius-2 for k=10 (bench-a abstraction run 52442901290, bench-b full ball run 52445602228). This is THE test of scaling.
  * UNSAT at k=10 → radius-2 local obstruction is real for primes; push k=16 radius-2 (in the same runs). k=16 UNSAT = first settlement
    of the smallest open case (citable partial result, not the full problem).
  * SAT at k=10 → local radius-2 dies; k=16 needs radius ≥3 (300M-clause scale) or a design-theoretic method. Re-plan.
- General proof: heuristic count says radius-2 is SAT for k ≳ 50, so a radius-2 hand proof cannot cover all primes. A complete proof
  needs a global ingredient using ≥3 classes (e.g. Krein/Hadamard-product conditions on u_s=1_{C_s}−1/p in V_k, or a sign/parity
  invariant over the large set). The k=4/6 3-class global failures are the test bed for such an argument.

### 835 status at pause (2026-12-28 late) — PAUSED by user, switched to a finite problem
- Scripts saved durably: C:/Users/teran/erdos_research_notes/erdos835_scripts/ (ball.py, ballc.py, loc.py, probe.py, parity.py)
  and in GitHub <separate-compute-repo> (genloc.py, genball.py, workflows bench-a/bench-b).
- Local k=10 results: radius-2 abstraction with m rows: m=4 SAT (0.1 s), m=5 SAT (66 s); m≥6 not finished.
  Single class k=10 r=3: no answer in 20 min. Local jobs stopped to free CPU.
- CI still running (free, public repo), record when done:
  * 52442901290 "Erdos 835 radius-2 SAT" (bench-a abstraction) k=8,10,12,16
  * 52442905236 "Erdos 835 ball SAT" (bench-b) radius 3, k=10,12
  * 52445602228 bench-b radius 2 full ball, k=10,12,16
  Read: gh run view <id> -R <separate-compute-repo> --log | grep '^s ' ; then delete old "Erdos 835"-named runs.
- Interpretation key: k=8 results irrelevant (composite). k=10 radius 2 UNSAT → local approach scales → k=16 radius 2 is the
  candidate first result. k=10 radius 2 SAT → local route dead for k=16.

## 700s triage for a full main-question proof (2026-12-29)
Untouched and unclaimed 700s entries in erdos-open.md, checked for a full proof (not compute-to-infinity):
- 704 χ(Rⁿ) growth, 712 hypergraph Turán ($500), 723 projective planes, 743 tree packing, 749, 787/789/792 (estimates): famous or "estimate" questions.
- 711, 709: Erdős–Pomerance bounds; 711 part 2 already done by van Doorn; part 1 (n^{1+o(1)}) is hard.
- 726 (EGRS ½ log log n): true for almost all n (Steve Fan). Tao/Sawhney: the range exp((log n)^{o(1)}) needs zeta zero-free-region-type input. Out of reach.
- 700 f(n)=min gcd(n,C(n,k)): part ii claimed by a paper; part i judged hopeless on the forum; part iii "likely very hard".
- 770 h(n): parts need gcd(2ⁿ−1,3ⁿ−1)=1 infinitely often type results (Ailon–Rudnick, open).
- 778 clique games: Malekshahian–Spiro density 3/4; full answer needs a new strategy idea.
- 779: prime heuristics; hopeless to prove.
Conclusion: no 700s main question is realistically doable; experts on the forum say so for 700 and 726.
Also checked: 1186 main = growth of δ_k ⇔ van der Waerden growth (infeasible); 1049 (partial results known, deep); 273/203 (crowded constructions).

### Full 383-problem triage (2026-12-29)
Written to C:\Users\teran\lefttosolve\research\erdos-triage-writeup.md (all open sections, one-line reasons, promising tiers).
Key new facts: erdosproblems.com treats abc/RH/GRH/Schanuel/weak Bombieri-Lang as resolved (Dec 2026); OpenAI abc Lean proof in openai/math;
Alpöge effective abc constant is tower-sized (useless for searches). #445 GRH route gives only 3/4 near 0 (Foo + Linnik L=2), not c>1/2.
#938: 521 consecutive-powerful AP triples < 1e23 (IulianRobert94 repo); seryn33 proved a Pell family never consecutive. Recommendation: resume 835.
Scratch data: scratchpad/survey/open383.json, rows1-4.py, build.py.

### 835 resumed (2026-12-29): radius-2 reformulation
Ball around B, c(B)=0. L(x,y)=c(B-x+y) is a Latin square on symbols 1..k. M(X,Y)=c(B-X+Y) for pairs X⊂B, Y⊂B̄.
Constraints at radius 2:
 (a) [(k-1)-set B-X+y, full clique] for fixed X={x1,x2}, y: z -> M(X,{y,z}) is a bijection onto {0..k} - {L(x1,y),L(x2,y)}.
     So for each X: K_k on B̄ splits into a perfect matching F_0 (colour 0) plus, for each symbol s, a perfect matching of
     B̄ - {a_s, π_X(a_s)}, where a_s/b_s are the columns of s in rows x1/x2 and π_X is the derangement a_s -> b_s.
 (b) the same with B and B̄ swapped (columns, pairs X for fixed Y).
 (c) [(k-1)-set B-X3+Y, partial] the 3 values M(sub-pairs of X3, Y) are distinct; (d) the same for triples Y3.
Counting (each colour s≥1 appears C(k,2)(k-2)/2 times at distance 2) gives no contradiction. Core extraction is in scratchpad e835/core.py.

### 835 (2026-12-29 cont.): derived large-set route — NEW PLAN FOR k=16
- CORRECTION: the "open k = 16, 112, 256, 268" list is UNVERIFIED (arXiv 1410.5855 is just S(5,6,12)/S(3,4,8) constructions; Ma–Tang only does
  composite k+1; rpinho repo is J(14,7)/J(16,8) upper bounds). Solid facts: k=10 dead (no S(4,5,15)), k=12 dead (no S(4,5,17), Östergård–Pottonen);
  nothing known kills k=16, so k=16 is the smallest open case. Status of k=18,22,28,... unverified (probably open too).
- Derivation: a (k+1)-colouring of J(2k,k), restricted to k-sets containing a fixed j-set, is a LARGE SET of S(k-1-j,k-j,2k-j)
  (partition of all (k-j)-subsets of 2k-j points into k+1 disjoint Steiner systems). j=k-4: LSQS(k+4); j=k-5: large set of S(4,5,k+5).
- SAT (scratchpad e835/derived.py): LS of S(3,4,8) none (0 s); LSQS(10) none (123 s); LS of S(4,5,11) none (146 s).
  So for k=6 the obstruction already lives in LSQS(10) (210 4-sets).
- k=16 ⇐ nonexistence of LSQS(20) (4845 4-sets, 17 colours, S_20 symmetry) — smaller than the radius-2 ball (14657 verts). Literature: NO nontrivial
  large set of SQS(v) is known for any v (Keevash only asymptotic; Etzion–Hartman D(v) ≤ v−3). So LSQS(20) nonexistence would be a new
  design-theory result AND settle Erdős 835 at k=16. Testing LSQS(14), LSQS(16) locally for scaling (25 min caps).
- Symmetry-breaking cubes (genls.py; {0,1,2}-star fixed, {0,1,3}-star = derangement of {4..v-1}, cube = cycle type): LSQS(10) 4 cubes all UNSAT in ~1 s each
  (vs 123 s unsplit). LSQS(14) 12 cubes: 7 tried locally, all TIMEOUT at 50 min (CaDiCaL 1.5.3 via pysat). Steep scaling.
- Cyclic-symmetric existence probe (lsym.py; points F_p ∪ 3 fixed, colour(Q+g)=colour(Q)+g): Z_5 LSQS(8) none, Z_7 LSQS(10) none, Z_11 LSQS(14) NONE (465 s,
  91 orbits — new small fact), Z_13 LSQS(16) timeout 15 min.
- CI (<separate-compute-repo>, bench-c): run 52458816449 = v=14 cubes 0-11; run 52458825922 = v=20 cubes 0-7; 330 min caps, CaDiCaL+Kissat.
  Cancelled bench-a 52442901290 and the r=3 run 52442905236 (secondary). bench-b 52445602228 (r=2, k=10,12,16) still running.
- Feasibility verdict: LSQS(20) by brute-force SAT is very unlikely on free CI (v=14 already hours per cube). k=16 via this route needs either a much
  smarter search (isomorph rejection, as Östergård–Pottonen did for S(4,5,17)) or a theoretical argument. Full 835 needs a global argument for all primes.

### 835 creative pass (2026-12-29 ~07:00 UTC)
- Forum thread re-read (erdosproblems.com/forum/thread/835). Already public: complement-closure (edkirkby, KentaKitamura Hoffman proof), derived-design
  obstruction for k=10/12 via S(4,5,15)/S(4,5,17) (athvedt), Kramer–Mesner single S(15,16,32) with groups AGL(5,2)/PGL(2,31) none, others undecided,
  and no colouring invariant under an element of prime order 19..31 (veljjanoski, github veljjanoski/erdos835). Bloom suggested a monotonicity trick.
- Monotonicity via induced sub-Johnson graphs J(2k-i-j,k-j) with the Johnson bound: best ratio is exactly k+1 for k=4..22, so it gives nothing.
- Block intersection numbers of S(k-1,k,2k): nonnegative integers for every prime k+1 < 300 (no Delsarte obstruction, as veljjanoski found).
- Reformulation: a (k+1)-colouring is a mu_p-valued g in V_k (Σ_{x∉T} g(T+x)=0 for all (k-1)-sets T; vanishing sums of p p-th roots force rainbow).
  Over F_p the shadow map has full rank (Wilson), so linear conditions give nothing; the obstruction must be nonlinear.
- Max pairwise-disjoint counts (SAT, mdisj.py): S(3,4,8): 2. S(3,4,10): 5 (6 none, 71.6 s). S(4,5,11): 2 (3 none). S(5,6,12): 2 (3 none;
  matches Kramer–Mesner 1974, JCTA 16:273). A colouring of J(2k,k) needs k+1 disjoint S(k-1,k,2k).
  ==> CONJECTURE A: no three pairwise disjoint S(k-1,k,2k) exist (k>=3). It would settle #835 for all k. True for k=4,6.
- Local balls inside LSQS(v) (lball.py): v=10 r=3 UNSAT 28.9 s; r=2 SAT for v=10,14,16,20.
- Running: ballc 3-class r=3 for k=10,12 (does Conjecture A already fail within distance 3 of one set?).

### 835 PARITY ROUTE (2026-12-29 ~08:00 UTC) — most promising idea so far
Setup: design C = S(k-1,k,2k); for a k-set B not in C, phi_C: B -> B^c with B-x+phi_C(x) in C is a bijection (cliques T=B-x and U=B+y).
For designs C,C' not containing B: s_B(C,C') = sgn(phi_{C'}^{-1} phi_C) (a permutation of B). Cocycle: s(0,1)s(1,2)=s(0,2) automatically.
LEMMA L2 (conjectured): if C,C' are DISJOINT and B is in neither, then phi_{C'}^{-1} phi_C is an ODD permutation of B.
THEOREM (given L2): for k>=3, J(2k,k) has no (k+1)-colouring. Proof: take three classes C0,C1,C2 and B in a fourth class (k+1>=4).
  s01 s12 = s02 gives (-1)(-1) = -1, a contradiction. (k=2 escapes: 3 classes cover everything, so no such B exists.)
Evidence:
- parity2.py: for k=4 and 6, disjoint copies of S(k-1,k,2k) always differ by an ODD permutation (k=4: 5272/5272; k=6: 5773/5773).
  The disjointness graph is bipartite by parity, so at most 2 pairwise disjoint (k=4: PG(3,2) points/planes; k=6: Kramer–Mesner).
- lpar.py: for k=4,6, s_B(C,C') = the global relative parity for every B tested (100k+ samples), so the local sign is intrinsic.
- l2test.py (LOCAL version, radius-3 ball around B, two classes, phi_C=id, phi_C'=pi): even pi UNSAT, odd pi SAT, for k=4 (r=2) and k=6 (r=3).
  k=8: all UNSAT (k+1=9 composite; two classes already die locally, as found before; uninformative).
  k=10 running (l2_k10.txt).
If L2 has a hand proof (local, radius <=3), #835 is fully solved. Next: test k=10/12, then find the parity-counting proof.
- Sign is GLOBAL for k=6 (eta.py): o_B(C)*(-1)^{sum B} is constant over all B not in C, for 100/100 random copies.
  Cleanest form: M_B(C) = {{x,y}: B-x+y in C} is a perfect matching of [2k]. Its Pfaffian sign (-1)^{#crossings} = eps(C) is independent of B.
  Consequence of L1: eps(sigma C) = sgn(sigma) eps(C), so every S(k-1,k,2k) would have Aut <= A_{2k} (true: AGL(3,2) < A8, M12 < A12).
- L1 reduced to a radius-2 statement L1': for adjacent non-blocks B, B'=B-x0+y0 (x1=phi^{-1}(y0)), the transition rho(x)=phi^{-1}(m_{x0,x}(y0))
  on B-{x0,x1} is ODD (proof: the union of the two matchings is one 4-cycle plus the cycles of rho).
- Local truth of L1' (l1test.py): k=6 r=2: even rho UNSAT. k=8 r=2 and k=10 r=2: even rho SAT (radius 2 is NOT enough).
  k=8 r=3: one class UNSAT outright (k+1=9 composite). So for k>=8 the lemma needs radius >=3 or global structure.
- Real designs: k=6 disjoint-pair pi types (6) and (2,2,2), both odd; rho always a 4-cycle. k=4: pi a 4-cycle, rho a transposition.
- CI bench-d run 52475183728: k=10 r=3, 'two' for all 12 pi types and 'one' for all 7 rho types (330 min each).
  Interpretation: odd types SAT and even types UNSAT means the local lemma holds at k=10, which is strong evidence for a uniform proof.
- Literature check: no prior mention of the parity/Pfaffian idea for #835 found (forum thread, web).
- CORRECTION: the invariant is the ORIENTED sign. omega(B,phi) = sgn of the word (b1 phi(b1) b2 phi(b2) ...), edges oriented B -> B^c.
  It is well defined for any order of B. L1: omega(B, phi_C^B) is the same for all B not in C. L1' (transition rho odd) is unchanged.
- EDGE LEMMA E: X in C, Y = X-a+b in C' (C, C' disjoint), T = X-a, W = U^c with U = X+b. Here psi_X: T -> W (C'-nbrs of X) and
  phi_Y: T -> W (C-nbrs of Y). sigma = phi_Y^{-1} psi_X on T (k-1 points) is EVEN. (etest.py / genpar edge: k=4,6 r=3: odd UNSAT, even SAT.)
- LOCAL TRIANGLE THEOREM: take a (k-1)-set T and its rainbow clique X=T+a (C0), Y=T+b (C1), Z=T+c (C2).
  Then E on (X,Y),(Y,Z),(Z,X) together with L1' for C0 on (Y,Z), C1 on (X,Z) and C2 on (X,Y) give product -1 = +1.
  So L1' + E imply NO (k+1)-colouring for every k>=3 (k=2 escapes: there rho acts on an empty set, so L1' fails).
  The whole argument lives in a radius ~3 neighbourhood of a single (k-1)-set.
- CI 52479299768: k=10 r=3 edge mode, all 30 sigma types. bench-c v=20 cancelled (brute-force LSQS(20) cubes are low value).
- Slice structure: k-sets containing B-R0 (|R0|=3) form an STS(k+3) slice (k=6: STS(9), k=10: STS(13), k=16: STS(19)).
  k=6 L2 (3,3) minimal core = 128 sets: 18 at distance 1, 90 at distance 2, 20 at distance 3. The distance-3 ones lie in one R-slice
  (R0 = a 3-cycle of pi) and one A-slice. For k=8, one slice already kills everything (no STS(11)).
- k=10 with radius 2 plus ONE slice: SAT for both an even and an odd rho (12 runs). One slice is not enough; a single slice sees only
  two values of rho, so the parity must come from many slices together.
- Local k=10 radius-3 runs with 1, 2 or 3 classes (ballc) all hit the 90-minute timeout. k=10 radius 3 is a hard SAT regime.
- CI runs still going (results via: gh run view <id> -R <separate-compute-repo> --log | grep RESULT):
  52475183728 (two/one modes, k=10 r=3), 52479299768 (edge mode, k=10 r=3), 52445602228 (bench-b r=2 k=10,12,16).
- Open: a hand proof of L1' (rho odd) and E (sigma even) for general k. L1' must use k>=4 (it fails at k=2), so it is not a mod-4 effect.
  Idea to pursue: link rho to "cycle graphs" of the STS(k+3) slices (classical STS cycle-structure theory).

## SWITCH 2026-12-29: user asked (via side chat) to move to Erdős #938; #835 CI keeps running in background
- Still running on <separate-compute-repo>: bench-b 52445602228 (r=2 k=10,12,16), bench-d 52475183728 (k=10 two/one), bench-d 52479299768 (k=10 edge).
- bench-c 52458816449 (v=14) and 52458825922 (v=20) had ALREADY been cancelled earlier today (low value), before the switch request.
- Read results later: gh run view <id> -R <separate-compute-repo> --log | grep RESULT

## 938 (started 2026-12-29)
Statement (formal-conjectures): is {3-term APs of consecutive powerful numbers} finite? lefttosolve: open, no proof file.
Activity, more crowded than 835:
- van Doorn arXiv:2605.06697. A2 Pell families x^2-2=m^3y^2 give (x-2)^2,(x-1)^2,x^2-2. The m=7 family ALWAYS has the algebraic
  intruder (8t^4-16t^2+1)^2(t^2-1)^3 (ChatGPT, forum 23 Nov 2026; Lean P3.vd7_never_consecutive by seryn33).
  m=23: one claimed consecutive example x=15191131279719638885.
- Arevalo census to 1e19 (346). Andrei exhaustive to 1e23 (521 triples, 24 families, Lean cert for the first A0 triple).
  seryn33 exhaustive to 1e24 (554, no new) plus a Lean Chan Thm 2 using OpenAI's Lean abc.
- Eibl (friedrich-eibl/math): R(X)<<X^(2/5), A(X)<<X^(9/20) in Lean, abc => A(X)<<X^eps. Casper: theta_k for k>=4 under abc.
  OpenAI preprint: d > n^(1-3/sqrt10)/52.
Assessment: each scaling family lambda*(a,a+e,a+2e) has finitely many consecutive members (lambda e^2 >= 9(a+2e) kills it), so
"infinitely many" needs infinitely many primitive families, each certified intruder-free on intervals of length ~eps*sqrt(N).
abc (now a Lean theorem) gives d >> N^(1/2-eps), so d is unbounded and congruence tricks cannot certify the gaps.
Certifying that no u^2 v^3 (v squarefree up to N^(1/3)) lies in a window is a Diophantine-approximation statement with no known method.
Finiteness contradicts all heuristics and data. Verdict: the main question has no visible attack. The only concrete footholds are negative results
on specific Pell families (like the 7^3 intruder identity), which are sub-results, not the main question.
- (835) Last two k=10 one-slice runs (rho=8 with A:0, A:36) are also SAT: 14/14 SAT. A single slice never decides L1' at k=10.

### 835 parity route, 2026-12-29 afternoon: 1-FACTORIZATION REFORMULATION (key structural step)
CI: bench-b 52445602228 (r=2 balls k=10,12,16) and bench-d 52475183728 (k=10 r=3 "one"/"two", 19 jobs) all hit 5.5 h, no answer.
bench-d 52479299768 (edge, 30 jobs) still running at 15:45 UTC.
- For a (k-1)-set T in an S(k-1,k,2k) with T+b_T in C, put V_T = T^c - b_T (k points; v <-> non-block T+v).
  F_T: edge {v,w} of K_{V_T} gets colour a in T iff T-a+v+w in C.  THEOREM (easy): F_T is a 1-factorization of K_k
  (colour a = m_{T-a} minus edge {a,b_T}; edge-disjoint because two blocks in one (k+1)-set share k-1 points; counting gives cover).
- Row v of the symmetric unipotent Latin square of F_T is phi_{T+v}. Two-vertex permutation sigma_{pq}(u)=v iff col(pu)=col(qv)
  is exactly rho for the adjacent non-blocks T+p, T+q.  Empirically sgn sigma_pq = -g(p)g(q) for a vertex sign g (= row parity);
  g(v) is omega(T+v) up to a T-constant.
- So L1 (omega constant on non-blocks) <=> EVERY F_T is "parity-uniform" (PU: all sigma_pq odd, g constant).
- All 1-factorizations of K_4, K_6 are PU  => L1 is automatic for k=4,6 (explains the data).  K_8: 11/200 random labelled PU;
  K_10: ~1/100; K_12: 0/400.  So for k>=10, L1 must come from interplay between neighbouring F_T's.
- k=6 L1' radius-2 minimal core = 13 sets = two (k-1)-set cliques B-{0,2}+phi4, B-{0,3}+phi4 (proof: both forced onto phi5, two blocks in one (k+1)-set).
- Colouring version: at each T the k+1 classes give k+1 1-factorizations F^u (u in T^c) of K on T^c-u, colours T, with each edge
  {v,w} getting k-1 distinct colours across u (a bijection T^c-{v,w} -> T).  E and L1' are statements about this family.
- New test tball.py: T-centred ball (all k-sets meeting T in >= k-3 points = all STS(k+3) slices through T), F_T fixed to a random
  1-factorization.  k=8: UNSAT always (STS(11) inadmissible, uninformative).  k=10 running (tball10.txt).
