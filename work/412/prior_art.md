# Prior art for Erdős Problem 412

## verdict
open

## evidence
- Formal Conjectures (google-deepmind) Erdos412 file: erdos_412 tagged `research open`; statement ∀ m≥2 ∀ n≥2 ∃ i j, σ^[i] m = σ^[j] n (fetched 2026-12-23). Closed PR #2912 only concerned a `variants.known_result` via a 'formally solved elsewhere' sorry loophole — not a solution.
- erdosproblemaday.com/412: status OPEN; notes 'No proof or disproof is known, and it isn't known whether a finite computation could settle it'. Its own Jul-2026 working report: orbits of 2 and 5 share no value ≤ 10^342 (claims to extend a 'published 10^200 separation' — source of the 10^200 not located).
- Mirror of erdosproblems text (primereboot.pages.dev) gives the notes: conjecture due to van Wijngaarden (told Erdős in the 1950s), reference Er79d; Selfridge reports numerical evidence suggesting the answer is NO; Erdős–Graham: 'unlikely that anything can be proved about this in the near future'. (That mirror's 'SOLVED' label is inconsistent with every other source and appears to be a mislabel.)
- Yi Yu Zenodo preprints 24705873 / 24721351 / 24721355 (Dec 2026, AI pipeline, AI-reviewed only): all explicitly say 'the full problem remains open'; they prove local step-2 collisions for density-one primes only.
- 1337isnot1337/solved-conjectures issue #1197 (Erdős worker 7): claim on #412 released 2026-12-02/14; many partial results, explicitly 'Whether two prescribed orbits meet remains unresolved'.
- lefttosolve/open-math-agents: R1 reduction (proved H1: all n meet orbit of 2 ⇒ full statement); H2 (every n≥2 meets orbit of 2) is open — trivial reduction, no progress on content.
- Mirzavaziri–Yaqubi code archive (Zenodo 24389489, GitHub erdos412-sigma): computations of conjectural classes up to bound 10^22/10^30; README makes no proof/counterexample claim; accompanying paper 'Funnels, descent and mixing' not found online.

## not checked
- Text of Cohen & te Riele, 'Iterating the sum-of-divisors function', Exp. Math. 5 (1996) 91–100 (PDF downloaded but could not be rendered/OCR'd) — contains the orbit-merging trees (e.g. merge tree near 60) and possibly the Selfridge-type computations.
- Mirzavaziri–Yaqubi paper 'Funnels, descent and mixing' (not located on arXiv or web).
- Source of the 'published 10^200 separation' of the orbits of 2 and 5.
- Erdős Ledger discussion page for #412 beyond the listed Zenodo reports; open-math-agents H2 descendants.

## known results
- Trivial: σ(n)>n for n>1, so orbits are strictly increasing; any common value is a 'first meeting' after which orbits coincide. Problem ⇔ every n≥2 eventually meets the orbit of 2 (lefttosolve R1/H1).
- Small merges are abundant: e.g. 73, 94, 217 all first meet at 1920 after five steps (issue #1197); σ-trees merge frequently at small values (Cohen–te Riele tree, OEIS A257348 describes σ partitioning N into disjoint trees — conjecturally).
- Orbits of 2 (OEIS A007497) and 5 (A051572) do not meet below 10^342 (erdosproblemaday computation, unrefereed); earlier claimed 10^200. Selfridge's numerics suggest NO.
- Orbit of 2 terms beyond n>99 are divisible by 2^22·3^5·5·7 (Greathouse, OEIS A007497, checked to n=1000): orbits become highly divisible by small primes — a 'funnel' toward shared structure.
- Related open problems: #410 (σ_k(n)^{1/k}→∞?), #413, #414 (h(n)=n+τ(n) orbit coalescence, also open; arXiv 2606.17926, 2609.22298 partial).

## literature
- Erdős, Er79d (1979) and Erdős–Graham, Old and new problems and results in combinatorial number theory (1980): poses the van Wijngaarden question; Selfridge numerics suggest no; no results.
- G. L. Cohen & H. J. J. te Riele, Iterating the sum-of-divisors function, Exp. Math. 5 (1996) 91–100 (+errata vol 6): lists this among six Erdős statements they could neither prove nor disprove; computations of (m,k)-perfect numbers and merge trees. No theoretical progress on merging.
- Yi Yu (AI pipeline), Zenodo 24705873/24721351/24721355 (Dec 2026): for density-one primes p, ≥⌈H⌉ primes q within p/H have σ²(q)=σ²(p) as first common value, H=exp((L²/4)(log L−3/2)−L^{3/2}(log L)²), L=loglog p. Method: additive weight F(n)=Σ_{ℓ|n} b_ℓ over medium primes ℓ, σ(p+1) inherits weights via r|p+1 ⇒ r+1 | σ(p+1); Bombieri–Vinogradov second moment + Chebyshev for concentration; Rankin/Euler-product bound Σ_{n≤T} e^{F(n)} shows high-F values are sparse; pigeonhole in short intervals. Stops: purely local/statistical — says nothing about a prescribed pair (m,n).
- Erdős worker 7, GitHub 1337isnot1337/solved-conjectures #1197 (Nov–Dec 2026, unrefereed): (a) congruence-continuous, multiplicative (cancellative monoid), prime-signature, compact-group-label invariants of components are all constant; finite-group-label obstructions reduced to cases needing ≥3 independent quadratic characters (partially open); (b) sum of reciprocals of one representative per component converges (Ford shifted-prime sieve); #components meeting [2,X] ≤ X·exp(−c(loglogX)²/logloglogX) (Luca–Pomerance); (c) every orbit visits integers with Ω≥8 with bounded gaps; σ_j(n) ≫ (j+1)^8; (d) for fixed k almost every start has nearby partners first meeting at step k (De Koninck–Kátai normal law); (e) among any 50 APs two contain starts with infinitely many common σ-values; a finite multiplicative separator of two orbits contradicts Dickson's conjecture. Stops: nothing forces two prescribed orbits (e.g. 2 and 5) to meet.
- Mirzavaziri & Yaqubi, erdos412-sigma (Zenodo 24389489, GitHub): union-find class computations up to 10^22–10^30, relabelling/random-map models, 'Mersenne funnel', analogous problems for σ*, ψ, p→p+1; 59 candidate invariants tested on orbit data >10^10. Heuristic/experimental only.
- E. Li, Square-Annular Dynamics and Coalescence Frontiers for n+τ(n), arXiv 2606.17926: analogous problem #414; reduces coalescence to connectivity of a divisor-successor graph; no full proof. Same conceptual barrier.

## open steps
- Show the orbit of any n≥2 meets the orbit of 2 (equivalent to the problem) — no mechanism known forcing a prescribed pair to collide.
- Conversely, to disprove: exhibit any provable invariant separating two orbits. Multiplicative, congruence-continuous, compact-group and most finite-monoid invariants are already ruled out (issue #1197); the remaining case is finite-group labels with ≥3 independent quadratic characters supported on primes ≡ −1 mod q.
- Prove orbits eventually have bounded 'shape' (e.g. v_2, v_3 of σ_k(n) → ∞ for all n) and use it to show a positive-probability merge per scale that is independent across scales — currently no independence/mixing statement along a single deterministic orbit.
- Close the gap between the reciprocal-sum convergence of component representatives and showing just 1 component (current counting only gives density-zero many components).

## failed approaches
- Invariant search for a separating quantity (multiplicative, congruence-continuous, prime-signature, compact group characters, 59 empirical invariants of Mirzavaziri–Yaqubi): all constant or ruled out.
- Statistical/sieve methods (Bombieri–Vinogradov, Luca–Pomerance, De Koninck–Kátai normal order): give almost-all/local collisions and component-count bounds, but never control a prescribed pair.
- Direct computation: orbits of 2 and 5 separated up to 10^342 — finite search cannot prove non-meeting nor (so far) find a meeting.
- lefttosolve reduction R1 only rephrases to 'every n meets orbit of 2'.

## tractability
1

## attack
1) Computational push for the 'yes' direction on the decisive pair (2,5): extend the orbit-of-2/orbit-of-5 comparison beyond 10^342 using fast factorization (ECM/SIQS; the terms are highly smooth times a few large cofactors, so factoring is the bottleneck). Obstacle: heuristic merging probability per dyadic scale decays (orbits have O(1) terms per scale, values ~X), so Selfridge-type evidence says a merge may never occur; even a found merge for 2,5 only settles one pair. Still, a merge would refute the 'no' heuristic and is cheap to attempt. Also compute the full class structure of starts ≤10^6 to locate the smallest 'persistent' separate classes. 2) Disproof via a non-classical invariant: issue #1197 reduces any finite-group-label obstruction to a group needing ≥3 independent quadratic characters supported on primes ≡ −1 (mod q); one could try SAT/linear algebra over F_2 searching for a function χ on primes with χ-weighted Ω(σ_k(n)) mod 2 invariant on a large finite σ-graph segment. Obstacle: #1197 indicates Dickson-type density arguments kill any genuinely finite multiplicative separator, so success would need non-multiplicative structure; a counterexample proof essentially requires a Collatz-level invariant. 3) Unconventional: prove the problem conditionally or probabilistically — e.g., a random-model theorem (randomized σ with the correct prime-power statistics, as in Mirzavaziri–Yaqubi relabelling models) showing whether infinitely many components exist almost surely; or prove 'yes' for the analogous completely-multiplicative map p→p+1 (or σ* / ψ) where the structure is simpler, as a transferable template. Obstacle: deterministic orbits of σ lack any known mixing; this is a Collatz-type barrier (Erdős–Graham: unlikely to be provable), hence tractability 1.
