# Prior art for Erdős Problem 410

## verdict
open

## evidence
- The google-deepmind/formal-conjectures file ErdosProblems/410.lean, fetched Dec 2026, states Tendsto (σ^[k] n)^(1/k) atTop atTop for n>1. It is tagged `research open` and cites Erdős–Granville–Pomerance–Spiro 1990, problem (iii), p.169. Issue #2079 was closed because the formalization was added, not because the problem was solved.
- formal-conjectures PR #2911 ('formally solved erdos_410.variants.known_result') was closed unmerged. Its author says it uses a 'loophole' pattern with sorryAx. The current file has no variants, so this does not resolve the problem.
- Yi Yu's Zenodo preprints 24721349, 24763140 and 24763149 (Dec 2026, AI pipeline, no peer review) prove only block statements about Ω or odd-square divisors, or a reduction to a finite check. Each says explicitly that the full problem remains open.
- The jarredbarber/erdos-410-v2 HANDOFF.md says the main theorem still has a `sorry` (ratio_divergence). What is proved there is only polynomial growth a_k ≥ (k/180)^8.
- lefttosolve.com/p/Erdos410.erdos_410 says 'No verified solution yet'. All three reductions (R1, R2, R3) still have an open hypothesis.
- The mirror primereboot.pages.dev labels #410 'SOLVED', but its only justification is 'discussed in Guy B9'. That is a cataloguing error, not a solution.
- A search-engine snippet said '#410 solved in the affirmative by ebarschkis in the comments'. I traced it to Erdős #347: Barschkis's site features #347 and #1197. The same snippet also said #410 is 'OPEN… cannot be resolved with a finite computation'.

## not checked
- The GitHub repo lean4human/L4H-20261213-085841-6763-ErdosIteratedDivisorSumSuperexponentialGrowth, whose title names the full statement. My fetch was interrupted, so it is unread. One search snippet said it only restates the problem. The solver should treat it as an unverified possible claim.
- The full texts of EGPS 1990 and Cohen–te Riele 1996 (Exp. Math. 5). The PDFs downloaded as images or compressed data and I could not extract the text, so I have not read their exact remarks on (σ_m)^{1/m}.
- The erdosproblems.com forum thread for #410, which I could not open because of robots.txt.
- The Lean contents of the lefttosolve2/open-math-agents PRs. I saw the node statements only through lefttosolve.com.

## known results
- Equivalent form: σ_k(n)^{1/k}→∞ holds iff (1/k)Σ_{j<k} log(σ(a_j)/a_j) → ∞, where a_j=σ_j(n). Since log(σ(m)/m) ≍ Σ_{p|m} 1/p up to bounded factors, this means the time-averaged reciprocal-prime mass Σ_{p|a_j}1/p must diverge.
- σ(m) is odd iff m is a square or twice a square. If an odd part is squarefree and >1, the next term is even, and even terms have abundancy ≥3/2. So any orbit whose odd parts are squarefree grows at least exponentially, (3/2)^{k/2}. Even exponential growth c^k is not proved unconditionally; the best unconditional bound in the AI-agent work is polynomial.
- Reduction R3 (lefttosolve, proved half): for every M there is m with m|a ⇒ σ(a) ≥ Ma, e.g. m a primorial. So it is enough to show that every fixed m eventually divides σ_k(n) for all large k. That statement is open and much stronger than the related conjecture (Cohen–te Riele, OEIS A019294) that every n divides some iterate σ^k(n).
- Related open questions from the same EGPS list: σ_{k+1}(n)/σ_k(n) → ∞ is the stronger statement (erdosproblems #411/#412 neighbourhood). Schinzel's conjecture that liminf_n σ_k(n)/n < ∞ is known for k ≤ 3 (Mąkowski, Maier 1984).
- EGPS 1990 proved normal-order (almost all n) results for iterates of φ and σ. They do not give per-orbit results.

## literature
- Erdős, Granville, Pomerance, Spiro, 'On the normal behavior of the iterates of some arithmetic functions', Analytic Number Theory (Birkhäuser 1990), pp.165–204. This is the source of the problem: question (iii), p.169. The results are about almost all n, proved by sieve and normal-order methods. They say nothing about individual orbits, which is exactly what #410 needs.
- Erdős, 'Some remarks on the iterates of the φ and σ functions', Colloq. Math. 17 (1967) 195–202. Counts n with φ_k(n) > αn. A σ analogue is stated without proof. Normal-order only.
- Cohen & te Riele, 'Iterating the sum-of-divisors function', Experimental Math. 5 (1996). Defines (m,k)-perfect numbers (σ^m(n)=kn) and computes orbits. Discusses the limits of σ^{m+1}/σ^m and (σ^m)^{1/m} heuristically and with data, without a proof. Conjectures every n divides some iterate (A019294/A019295).
- Maier 1984 and Mąkowski: liminf σ_k(n)/n < ∞ for k ≤ 3 (Schinzel's conjecture). Elsholtz–Technau–Technau, arXiv:1709.04799: maximal order of log f(f(n)). Both are related but about the n-direction, not the k-direction.
- Yi Yu, Zenodo 24721349 (Dec 1 2026; AI pipeline; not peer reviewed). Every 28 consecutive iterates above 131071^17 contain a term with Ω ≥ 18 or an odd prime square divisor.
- Yi Yu, Zenodo 24763140 (Dec 2 2026). Improves this to Ω ≥ 23. Assuming odd parts are squarefree, it uses y_{i+1} = (2^{a_i+1}−1)·∏(p+1). Valuations a_i are excluded via 9|2^6−1, 9|M_5, M_11, M_17 and the Mersenne primes 2^17−1, 2^19−1. A tracked divisor D_i=2^{a_i}U_i satisfies D_{j+1} ≥ 2σ(D_j), which clashes with D_25 < 2^{45.7}. The general version uses blocks of length 2⌊log_{3/2}2^{r(r+1)}⌋+3. Where it stops: the odd-square alternative is never controlled. The density corollary assumes odd-square indices have density 0, which the author calls 'heuristically doubtful'. The reviewer flagged the step a_j ≥ 3 as under-justified.
- Yi Yu, Zenodo 24763149 (Dec 2 2026). Reduces '28-block contains a multiple of 2^26 or of an odd prime square (iterates > 2^200)' to a finite layer computation. The program was not run, so the result is uncertified.
- jarredbarber/erdos-410-v2 (GitHub, Lean plus natural-language proofs), proofs/octic-growth.md: σ^[4](m) ≥ m + m^{7/8}/5, hence a_k ≥ (k/180)^8. Method: within 4 steps every orbit reaches a 'useful' state (divisible by 2, 3 or 5, or an odd square t² with Ω(t) ≥ 4). This needs the facts that σ(p²) is never a square, σ(p⁴) is a square only for p=3, σ(p⁶) is never a square, plus the Φ5/Φ3 shared-kernel lemma (r ≡ 1 mod 15). It stops because the drift is additive, x^{7/8}, rather than multiplicative, so it cannot give a divergent Cesàro mean.
- jarredbarber/erdos-410-v2, proofs/smooth-mass-dissipation.md: for a fixed finite prime set S, only finitely many n have both n and σ(n) S-smooth. Along every orbit, the limsup of the average log S-mass fraction is ≤ 1/2. Does not imply divergent Σ1/p mass.
- jarredbarber/erdos-410-v2, proofs/collision-free-storage.md: assumes a tail with squarefree odd parts. Odd primes have unique parents (a lineage tree), so the initial odd part is gone within log₂ a_0 steps. Shows x_N ≤ B_N² + 2B_N with B_N = max v_2, hence max v_2(a_j) ≫ √N and Σv_j² ≫ N². Also v_j+1 is not divisible by 6, 8 or 11. Fails because the 2-part contributes abundancy < 2, and no equidistribution result turns Mersenne sources into a divergent odd-prime contribution.
- jarredbarber/erdos-410-v2: an attempted degree-10 extension failed on the unexcluded pattern of alternating squarefree roots with p²q² roots. A proposed square-to-square shortcut is false (t=623615: σ(t²)=696787²). The main theorem still has `sorry` at ratio_divergence.
- lefttosolve.com reduction tree (@Oceanswave R1, @dogaozden R2, @malexbrunken R3). R1 and R2 reduce to 'σ_k(n) ≥ M^k eventually', which is just a restatement. R3 reduces to 'every m eventually always divides σ_k(n)'. All are open.

## open steps
- Prove that the Cesàro mean of h(a_j) = Σ_{p|a_j} 1/p along any σ-orbit diverges. Equivalently: for every finite prime set the orbit cannot avoid it, and it must carry divergent reciprocal-prime mass on average.
- Even weaker and still open unconditionally: exponential growth σ_k(n) ≥ c^k for some c>1. This only fails if odd-square states are extremely frequent. Bound how often a_j is odd: a_j odd needs a_{j-1} = square or twice a square. Show that square or twice-square states have upper density < 1 along any orbit. This would already beat the polynomial bound.
- Control odd-prime-square divisors in the iterates. Every structural argument so far (the Yu blocks, the jarredbarber lineage) assumes squarefree odd parts and breaks exactly here.
- Persistence of small primes: show that 3 (or any fixed q) divides a_j for a positive proportion of j. Then extend to the primes up to y, with the mass Σ_{p≤y} 1/p growing.
- Certify Yu's finite layer computation (Zenodo 24763149), and fix the a_j ≥ 3 step in 24763140. These are cheap, but they are only partial results.

## failed approaches
- Additive drift bounds (σ(x) − x ≥ c·x^{θ} at 'useful' states): these give only polynomial growth (k/180)^8 and cannot reach a divergent Cesàro mean (jarredbarber v2).
- Assuming squarefree odd parts and tracking a Mersenne lineage tree: this gives Ω-or-odd-square block alternatives (Yu) and √N valuation records (jarredbarber), but it gives no contradiction. 2-adic growth alone caps abundancy at 2.
- Finite-state residue/valuation abstractions: jarredbarber's averaged-prime-occupation shows that such abstractions admit obstructing models.
- Square-to-square shortcuts: false (t=623615).
- Lean 'known_result' loophole PR in formal-conjectures: closed, uses sorryAx.

## tractability
2

## attack
(1) Multiplicative 'prime injection' via Zsigmondy and orders. Each step a_{j+1} = ∏ σ(p^e) brings in primes from Φ_d(p) and from 2^{v+1}−1. The aim is to show that a growing set of small primes divides a_j for a positive proportion of j. Use the order condition r | σ(q^e) ⇒ r | Φ_d(q) with d | e+1, together with the fact that iterates are huge with many prime factors (Ω ≥ 23 in blocks, per Yu). That should force q+1 ≡ 0 mod 3, 4 and so on often enough. Obstacle: you need equidistribution of the large primes p | a_j modulo small moduli along a deterministic orbit. Every attempt so far has stopped at exactly this point, and odd-square states can break the parent→child structure. (2) Go after the cleaner intermediate goal: an exponential lower bound σ_k(n) ≥ c^k. This needs only an upper density < 1 for 'a_j odd' states, i.e. a_{j−1} a square or twice a square. Such states need σ(p^{2e}) values whose product is a square. That is a Diophantine near-impossibility, Nagell–Ljunggren type (σ(p^{2e}) = y² has only finitely many solutions; Ljunggren's 3^5/7 cases), with shared-kernel constraints. A Θ(1)-density result would be new, though it is still short of #410. Obstacle: chains of the form 'square → square·2 → …' with many factors. You need to show that repeated square-classes cannot recur, perhaps through an S-unit / abc-free counting argument on squarefree kernels. (3) Unconventional idea: search for a counterexample-shaped structure. Compute long orbits for all n ≤ 10^6 (σ_k grows fast, so use partial factorization of a_j; only the small-prime structure matters). Measure the running Cesàro mean of log(σ(a)/a), and look for orbits where it stalls, e.g. odd parts locking into squares or a_j repeatedly divisible by large Mersenne-type primes. In parallel, treat the R3 reduction ('m eventually always divides a_j') as a dynamical problem on Z/mZ. Note that the multiplicative-function map modulo m is not well defined, so the right object is a skew product over the 'large prime' coordinate. A dynamical or ergodic-theory reformulation with a Furstenberg-type correspondence for this skew product has apparently not been tried.
