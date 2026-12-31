# Prior art for Erdős Problem 452

## verdict
open

## evidence
- Erdős Ledger page for 452 (erdosledger.com/problems/452) lists the status as Open. It has one 'claimed, proved, partial' submission (White + Claude, a weighted-sieve upper bound) and two Yi Yu Zenodo reports, both upper bounds whose own text says 'The full problem remains open'.
- The plasma-ai wiki claim page for White (2026-07-26) states L(x) ≤ exp((1+o(1)) log x/log log x). It calls the gap to the CRT lower bound open, and the wiki says Bloom's catalogue still lists the problem as OPEN.
- Zenodo 24703514 (Yi Yu, 2026-12-01) claims: any H+1 consecutive integers in [x,2x] contain ≫H/(log H)^2 pairs n,n+1 with ω ≤ log log n, where H=⌈exp(log 2x/(B − C log B))⌉ and B=log log x. So L(x) ≤ x^{(1+o(1))/log log x}. The record says the full problem is open.
- Zenodo 24705979 (Yi Yu) is a k-run generalisation of the same upper bound and also says the problem is open.
- The lean4human repository only states the target ((log x)^k runs for every k) and shows no proof. The formal-conjectures Erdos452.lean has `answer := sorry` and is tagged research open.
- The goldbach-proofs issue #7707 conjectures L(x) ≍ log x without proof. OEIS A400378 (Oct 2026) gives only small values.
- As relayed by the Ledger/primereboot copies, Bloom's site records only Erdős 1937 (density 1/2) and the CRT lower bound (1+o(1)) log x/(log log x)^2. It suggests (log x)^k might be possible for every k.

## not checked
- erdosproblems.com/452 and its forum thread: not opened (robots.txt). The content of the 2026-07-04 and 2026-09-28 forum posts is known only through the plasma-ai summary.
- Full PDFs of the White report and the two Yi Yu Zenodo preprints. I saw only the abstracts and claim pages, so the correctness of the x^{(1+o(1))/log log x} upper bound is unverified.
- Lean sources in the lean4human repository and open-math-agents PR #261982. Their content is not shown, and they are probably statement-only.
- Opera de Cribro ch. 11, for the best known exponent θ_r such that every interval [x, x+x^θ] contains a P_r when r is large.

## known results
- Erdős 1937 (J. London Math. Soc.): {n: ω(n) > log log n} has density 1/2.
- Lower bound (folklore/Erdős, via CRT): L(x) ≥ (1+o(1)) log x/(log log x)^2. Give each of L positions B+1 distinct primes; the first LB primes have product e^{(1+o(1))LB log(LB)} ≤ x.
- Upper bound, claimed and unrefereed by two independent AI-assisted sources (White/Claude/GPT, Jul 2026; Yi Yu, Dec 2026; also a Sep 2026 forum post using a Brun sieve): L(x) ≤ x^{(1+o(1))/log log x}, via a Richert-weighted sieve / fundamental lemma in short intervals. An earlier forum post had x^{O(1/√(log log x))} via moments.
- Pure roughness alone already gives L(x) ≤ x^{O(1/log log x)}: a z-rough n with z = x^{1/B} has ω ≤ B.
- Heuristic (random model plus small-prime structure): L(x) ≍ log x up to loglog factors, so Erdős's hope of (log x)^k for every k is probably false. Proving an O((log x)^C) upper bound looks Cramér/squarefree-gap hard; squarefree gaps are only known ≤ x^{1/5}.

## literature
- Erdős, 'Note on the number of prime divisors of integers', J. London Math. Soc. 12 (1937) 308–314. Proves density 1/2 for ω(n) > log log n. This is the only reference listed on the problem page.
- P. White + Claude (Anthropic), erdosproblemaday ledger report, 2026-07-26 (plasma-ai wiki E0452 claim). Claims L(x) ≤ exp((1+o(1)) log x/log log x). Method: a Richert weight w(n) = η − Σ_{z≤p<y, p|n} a_p over an interval of length H, tuned so the total weight is positive, which forces some n with ω(n) ≤ B. It stops at the sieve limit: level of distribution is about H, and the number of prime factors above y is bounded only trivially, by about log x/log y.
- Yi Yu, Zenodo 10.5281/zenodo.24703514 (2026-12-01, AI pipeline, unrefereed). Every H+1 consecutive integers in [x,2x] contain ≫ H/(log H)^2 adjacent pairs with ω ≤ log log n, for H = exp(log 2x/(B − C log B)). Method: fundamental lemma with Richert logarithmic weights; it says roughness alone changes only the constant. Explicitly leaves the gap between (log x)^{O(1)} and x^{1/log log x} open.
- Yi Yu, Zenodo 10.5281/zenodo.24705979. Same H with B − CD, D = max(k, log B): every such interval contains ≫ H/(log H)^k starts of k-runs with ω ≤ log log n, where members avoid prime factors in (2k, H^{1/B^3}]. This is the upper-bound side only.
- Lau, arXiv 2604.15042 (v3 Oct 2026). Infinitely many n with ω(n+k) ≤ Ω(n+k) ≪ log k for all k. Method: random n drawn with a product of GPY/Maynard-type weights over K = (log x)^{1/1000} shifts at levels R_k = x^{c/k^{50}}, exponential-moment tail bounds, and a union bound over k. It formulates a Cramér-type conjecture on integers with many prime factors. This is the opposite direction (few factors), but it is the closest available toolkit for controlling (log x)^c shifts at once.
- Tao–Teräväinen, arXiv 2512.01739. Erdős–Straus: ω(n+k) ≪ k for all k, via the probabilistic method plus a high-dimensional Maynard sieve.
- Freiberg, arXiv 2609.15597 (Sep 2026). A weighted Erdős–Rankin construction in which an averaging argument lets some positions stay 'uncovered' by CRT and be handled on average. This is the same 'CRT + average over the remaining free variable' paradigm one would try for the 452 lower bound.
- Goudout, Acta Arith. 2018 (arXiv 1603.05809). Erdős–Kac holds in almost all intervals of length exp((log log x)^{1/2+ε}), via Matomäki–Radziwiłł. It covers almost all intervals only, so it says nothing about the worst interval, which is what L(x) measures.

## open steps
- Lower bound: get any improvement over (1+o(1)) log x/(log log x)^2, even a better constant. Every position needs about B 'paid' prime factors. A controlled prime p > L serves only one position and costs log p ≥ log L ≈ B, so L·B·B ≤ log x. Beating this needs natural contributions from primes > x^{1/L} jointly over all L shifts, which current sieves cannot see.
- Upper bound: improve x^{(1+o(1))/log log x} to x^{c/log log x} with c < 1, or to x^{o(1/log log x)}. This means beating the weighted-sieve limit for P_r-type numbers in all short intervals, with r ≈ log log x.
- Decide whether L(x) ≥ (log x)^k for every k, which is Erdős's question. The heuristic says no (L ≍ log x). A proof either way needs a joint large-deviation statement for about log x shifts, or Cramér-type gap control.
- Verify the claimed x^{(1+o(1))/log log x} upper bound rigorously; it is unrefereed, with two independent AI-assisted write-ups.

## failed approaches
- Pure CRT, giving each position B+1 distinct small primes. It gives exactly log x/(log log x)^2 and cannot do better, by the cost count above. Smarter use of primes p ≤ L does not help: their total coverage Σ L/p = L·log log L is fixed regardless of the shift.
- (My analysis) Smoothed CRT: weight n by ∏_k Σ_{d|n+k, d≤x^{1/L}, P^+(d)≤z} (t−1)^{ω(d)}, which is a positive tilt toward many small factors, and then union-bound the tails. The union bound needs mean ≈ 3.15B per position, and the budget log z·t·L ≤ log x gives L ≲ log x/(3.15e B^2), worse than CRT.
- (My analysis) CRT plus natural large primes of the cofactor, with a union bound. P(cofactor has ≤ 1 prime factor > x^{1/L}) ≈ 1/L, so the union bound already saturates at saving about 1 prime per position. There is no asymptotic gain without a joint lower-bound sieve, which is Hardy–Littlewood-type for about L shifts.
- Moment comparison (forum, Jul 2026) gave only x^{O(1/√(log log x))} upper.
- Pure roughness (n z-rough with z = x^{1/B}) gives only x^{O(1/B)}. Richert weights sharpen the constant to 1+o(1) but are stuck at the dimension-1 sieve limit, level ≈ interval length.
- Dirichlet-polynomial / Matomäki–Radziwiłł methods give 'all intervals' results only at length ≈ √x, which is useless here. 'Almost all intervals' results such as Goudout do not control the worst interval.

## tractability
2

## attack
Line 1 (upper bound, most concrete): push the sieve below x^{1/log log x}. The current Richert/fundamental-lemma argument uses level ≈ h and bounds the count of prime factors above y trivially by log x/log y. Try Greaves-type weights with ω instead of Ω, or a Chen-style switching that exploits n = p·m with p a medium prime and m in a short AP. The aim is P_r in all intervals [x, x+x^θ] with rθ ≤ c < 1 for large r, giving L ≤ x^{c/log log x}. Obstacle: sieve-limit/parity examples, i.e. measures supported on n with B+1 prime factors near x^{1/(B+1)} that mimic the distribution mod d ≤ h. First check whether such an adversarial measure really exists when K ≈ cB; if it fails for some c < 1, that failure tells you which weights beat the constant. Line 2 (lower bound): adapt the Tao–Teräväinen/Lau probabilistic multi-shift sieve, with weights over (log x)^c shifts, together with Freiberg's 'leave some positions uncovered and average' trick. Run it as CRT on most positions, then a random free variable m, and get a joint (not union-bound) count showing that a positive proportion of m make every leftover position have ≥ 2–3 extra prime factors. Obstacle: by the cost count, any method that only controls primes below x^{1/L} is capped at (1+o(1)) log x/B^2. Real gains need joint information about prime factors above x^{1/L} across L ≈ log x/B^2 shifts, beyond current sieve dimension. A realistic target is the second-order term only. Line 3 (unconventional/negative): aim to disprove Erdős's (log x)^k hope conditionally. Formalise the Cramér-type random model (as in Lau's Conjecture 5) with small-prime CRT structure and prove that in the model L(x) ≍ log x. Alternatively, prove a conditional upper bound L(x) ≪ (log x)^{C} under a Cramér/Hardy–Littlewood-type hypothesis on the joint distribution of ω over short intervals. Computationally, extend A400378 (for example to x ≈ 10^12 using a segmented ω sieve) and fit L(x) against log x versus log x/(log log x)^2 to see which scale the data supports. That would at least settle which conjecture to state.
