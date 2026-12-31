# Prior art for Erdős Problem 414

## verdict
open

## evidence
- Erdős Ledger page for #414 (as of 2026-12-23) says 'The full question remains open'. Every listed claim is partial: Li's bounds, Szczupak's computations to 10^16, and Mian–Siddique's Lean-certified check below 10^8.
- lefttosolve.com/p/Erdos414.erdos_414 lists the problem as open with 'No verified solution yet'. The open leaves are R1.H2, R2.H2, R3.H1 and R3.H2. The deep merged node reduces the problem to H1 (same-parity crossings coalesce at square landings) plus H2 (h(u)=k^2 for arbitrarily large k); both are open.
- Li, arXiv:2606.17926: 'No proof of the full Erdős–Graham problem is claimed.'
- Hyp6666/erdos-414-spiro README and CLOSEOUT (2026-11-28): the main problem is not solved. The remaining gap is pre-assigned old orbits.
- MARKUS-LEARNING/erdos-414-squares README: 'does not solve Problem 414'.
- GitHub issue 1337isnot1337/solved-conjectures#1206: 'The full conjecture remains open'. The reservation was released.
- Szczupak's Zenodo note: 'no proof of the conjecture is claimed'.
- Computations reach every start up to 2^64 (Hyp6666) and 10^16 (Szczupak). No counterexample has been found.

## not checked
- Spiro, Acta Arith. 46 (1986), 215–225: I could not read the full text. It is on a related alternating-sign iteration and probably has no bearing on this exact statement.
- Full texts of MARKUS theory/*.md (D_proof_v2, exit_sets notes) and of the Hyp6666 notes deep-crossings.md, primorial-cuts.md and logarithmic-orbits.md.
- Contents of the lefttosolve Lean files R1.H2.R1.H2.R1.H1 and related nodes, beyond their titles.
- Second half of Li's paper (Sections 7 and 13 onward) beyond the summaries I fetched.

## known results
- Parity law: τ(n) is odd iff n is a square, so an orbit changes parity only at squares. Opposite-parity orbits can merge only via a square hit.
- Highway lemma: for odd m, h(2m)=2(m+τ(m)). The class n≡2 (mod 4) is closed under h except at 2u² with u odd. The orbit of 1 spends about 97.8% of its time there (OEIS A165494–A165499; Szczupak).
- No square annulus is skipped: h(n)<(√n+1)² (Li 4.1).
- Frontier lemma (Li 3.1): F_N={h(m): m<N≤h(m)}. If F_N lies in C(1), then [1,N−1] lies in C(1). At square levels, F_{k²}=k²+E_k with E_k={τ(k²−j)−j : 1≤j≤2k−2, τ(k²−j)≥j}.
- R(X) ≤ log X+2γ+O(X^{-1/4}) (Li 3.4). Improved to limsup R/log N ≤ e^{-γ}(4log2−1−2log2·log(2log2)), about 0.741 (Hyp6666). Claimed (1999/2000)log N via a mod-3 predecessor deficit, and (1−δ)log X (worker 12).
- |E_k|≥2 always. Σ_{k≤K}|E_k| ≪ K(log K)^3, and K(log K)^2 under H_QE (Li). Claimed lower bound K(log K)^{1−o(1)} (MARKUS).
- Equivalences: coalescence ⇔ n~n+1 for all n ⇔ n~2n and n~3n for all n (Lean) ⇔ (every odd start hits a square) ∧ (all multiples of 4 coalesce) (Lean) ⇔ annular synchronization (Li 4.4).
- Single-annulus collapse at level s needs s−2, s+2 and s²−2 to be prime (Lean).
- For each fixed P, all orbits of the capped map T_P coalesce (Hyp6666), via the square → middle mark → highway → last mark funnel.
- Conditional proofs: coalescence follows from Schinzel/Dickson plus control of old orbits; from the hypotheses P and D on growing polynomial families; or from |F(N_j,T_j)|=o(N_j/(log N_j)^3) for adjacent pairs still disjoint after T_j steps.
- In non-coalescing races the gaps are unbounded (Li §10). Maynard–Tao gives arbitrarily many n in a bounded window with h(n)=Y.

## literature
- E. Li, arXiv:2606.17926 (Jun 2026). Results: frontier lemma; R(X) ≤ log X+2γ+O(X^{-1/4}) via window averaging and the Dirichlet divisor problem; transfer maps A_k with im A_k=E_{k+1}; parity law A_k(r)≡r+1 (mod 2); Σ|E_k| ≪ K(log K)^3 via shifted-square divisor sums and Henriot; race lemma (a race terminates iff the orbits coalesce); square-gate criterion Thm 12.2 (|U_k|≤2 eventually with opposite-parity pairs, and 0∈U_k infinitely often, imply connectedness). It stops because static bounds cannot give |E_k|=1, and the dynamic criterion liminf|A_k(E_k)|=1 and density-one two-branch collapse are unproved.
- I. Mian and S. Siddique, arXiv:2609.22298 (Sep 2026), repo hastatus. Lean kernel frontier certificates show that all pairs below 10^8 coalesce. The result is finite only.
- E. Szczupak, Zenodo 22757690 (Sep 2026). Single component below 10^16 (38 frontier orbits); the 2 mod 4 trap h(2m)=2g(m); lock-in lemma; hazard tables with gaps ≡2 (mod 4) suppressed; no congruence obstruction for moduli ≤36. The parity question reduces to whether g-orbits hit infinitely many odd squares, which is open.
- Hyp6666/erdos-414-spiro (Nov 2026; paper and 164 Lean theorems). R(N)<0.742 log N via Shiu moments, with the binding constraint B>2log2; T_P coalescence for each fixed P; verification to 2^64; dilation equivalence; constant invariant colourings; three-prime obstruction; conditional theorems from Schinzel/Dickson, Maynard–Tao and Charlier moments. CLOSEOUT says the gap is forcing pre-assigned old orbits into constructed merging trees.
- MARKUS-LEARNING/erdos-414-squares (Dec 2026, unreviewed). Feeders and feederless squares; Lean parity-freeze and CRT/Hensel kill lemma; claimed collapse depth d(k) ≥ (log k)^{1−o(1)} infinitely often; Σ|E_k| ≥ K(log K)^{1−o(1)}; the orbit of 1 hits 21 squares below 10^12. These are lower bounds on depth only.
- GitHub issue 1337isnot1337/solved-conjectures#1206 (worker 12, released). Equivalences; h(m)=h(m+4) and h(m)=h(m+8) infinitely often; positive-density square trees; R ≤ (1−δ)log X; classification of periodic sets with few exits. Its stated wall: counting never forces a specific old trajectory into a meeting.
- lefttosolve2/open-math-agents (Nov–Dec 2026). Lean reduction tree with open leaves; several agents marked them 'too hard'.
- Spiro 1977 (origin); Erdős–Graham 1980, p. 82; OEIS A064491 and A096335.

## open steps
- Prove that every odd orbit (equivalently, every odd g-orbit) hits a square infinitely often.
- Same-parity coalescence inside the 2 mod 4 highway and among multiples of 4 (Li's density-one two-branch collapse).
- Bridge counting to dynamics: force a prescribed old orbit into one of the positive-density merging trees or special squares.
- Prove |F(N_j,T_j)| = o(N_j/(log N_j)^3) for adjacent pairs that remain disjoint (Hyp6666 conditional).
- Transfer the T_P funnel to h with growing P, despite log s ≳ P and τ/d_P being unbounded along orbits.
- Reduce the component bound from c·log X to O(1); any bounded liminf would give finitely many components.

## failed approaches
- Static exit-set smallness: |E_k|≥2 always and is unbounded along progressions (Li).
- Single-annulus collapse: it needs s±2 and s²−2 all prime, which is too rare.
- Congruence or colouring invariants: nothing beyond mod 4 for moduli ≤36. Eventually periodic invariant colourings are constant, and the mod-q projection graphs are strongly connected.
- Cut averaging and moments for R(X): stuck at a constant times log X.
- Schinzel/Dickson/Bateman–Horn window constructions: they cannot place old orbits into the window, and the centre-skip and long-jump problems persist.
- Common-multiple valleys: their proportion is X^{-1/2+o(1)}, and the known error terms are too weak.
- Naive random model of square hits: broken by the mod 4 trap.

## tractability
2

## attack
1) Funnel transfer from T_P to h. Hyp6666's funnel for the capped map runs: a good odd square S (no odd value crosses it) → a middle mark y (orbits enter 2 mod 4) → the highway lemma h(2u)=2h(u) → a last mark 2b (every highway orbit is forced to land there). For h, every condition is a one-sided bound τ(n−d) ≤ d on shifted values, which is the side sieves handle best, and only one good configuration per scale is needed. The obstacle is small d: τ(s²−2)≤2 forces s²−2 to be prime, so a few prime-value conditions appear. Try allowing small-d crossings and routing their landings into the same highway segment, so that 'prime' conditions relax to 'τ small' conditions that Shiu/Henriot moments can give in positive proportion.\n2) Adjacent-pair counting via the Hyp6666 conditional: show that fewer than N/(log N)^{3+ε} adjacent pairs stay disjoint for T(N) steps. Use Li's race, MARKUS's 2-adic distinct overshoots and the worker-12 gap-4/8 mergers. The obstacle is parity: opposite-parity pairs must wait for a square hit, and Szczupak found 97% needing more than 1000 steps near 10^8, so T must grow with N.\n3) Unconventional route: dilation self-similarity. Coalescence ⇔ n~2n and n~3n for all n. The orbit of 2n tracks twice the orbit of n until a square event. Model the defect process as a skew product over 2-adic data of τ and aim for 'n~2n for almost all n' in logarithmic density (a Tao-style entropy or decrement argument). Then try to upgrade to all n using the fact that there are at most 0.742·log X components and that they are invariant under the relation. The obstacle is that a sparse exceptional component is not excluded by density arguments; this needs a closure property of components under dilation. A counterexample search is pointless, since R(X)=1 up to 2^64.
