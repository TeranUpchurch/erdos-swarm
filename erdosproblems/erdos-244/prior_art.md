# Prior art for Erdős Problem 244

## verdict
open

## evidence
- The problem asks about every real C>1. No source found settles that. The Erdős Ledger page for 244 (fetched) says the full question remains open. It lists no claim covering all C>1.
- Romanoff (1934) proves positive lower density for every integer C≥2. This is a partial result.
- Ding, arXiv 2503.22700 (v6, 1 Dec 2026), proves positive lower density for almost every real a>1, with lower bound 1/(log a + 9C0/π²). The abstract says 'almost every'. It also proves that for every a>1 at least x^{1-η} integers n≤x are missed. This is a partial result.
- Ballot–Luca recurrence, via an unsigned Erdős Problem a Day report: positive lower density for Pisot and Salem bases only.
- Guirous (Zenodo 24861786, 5 Dec 2026) claims lower density ≥1/(log C+4) for almost every C. A conjectured exact density 1−exp(−1/log C) is conditional on a Hardy–Littlewood hypothesis. This is also 'almost every'.
- Salavatov's reports (16–17 Dec 2026) give constants for C=2 and specific integer bases. They are not about general real C.
- A web search turned up no 2026 paper claiming all real C>1. arXiv 2610.13691 and 2606.30188 are about other sums (powers of 2 and Fibonacci) and don't address real C.
- The Lean and formal-conjectures items (Palomar, lefttosolve, PR 9542) formalize only Romanoff's integer case.

## not checked
- I did not read Ding's v6 text in full. I relied on the abstract and the ledger summary, so I can't say how exactly the exceptional set of bases is described.
- I did not open the Guirous Zenodo preprint, the vibemathing repo, the plasma-ai claim pages, the Lean4Human repo or any GitHub PR contents.
- I did not open erdosproblems.com (excluded by the rules).
- I did not search for other papers on non-Pisot, non-integer algebraic bases such as 3/2 or sqrt2. These could be a gap in the literature.
- I did not look for someone currently working on the full problem, and found no reservation or announcement of one.

## known results
- Romanoff 1934: positive lower density for all integer C≥2.
- Ding 2025–26: positive lower density for almost every real C>1, with lower bound 1/(log a + 9C0/π²).
- Ding: for every C>1, at least x^{1-η} integers n≤x are not of the form p+floor(C^k). Complement density 0 is therefore not ruled out, but density 1 is not implied either.
- Ballot–Luca and the Problem a Day report: Pisot and Salem bases.
- Guirous: almost every C, with lower bound 1/(log C+4). Conditional version 1/(log C+1). Conjectured exact density 1−e^{-1/log C}.
- Salavatov: numerical constants for C=2 (lower density ≥0.1114 and C45<0.48925) and upper-density bounds for b=3,5,6,7,10.

## failed approaches
- The standard method is second moment (Cauchy–Schwarz) on the representation count r(n) = #{(p,k): p+floor(C^k)=n}. It needs ∑r(n)² ≪ x. For integer C and Pisot or Salem C, the sequence has structure (periodicity mod m, a linear recurrence) that gives control of the pair correlations. For generic C, the pair sum ∑_{k,l} #{p: p and p+floor(C^l)−floor(C^k) both prime} needs uniform Hardy–Littlewood-type upper bounds in the shift, and these are available only on average over C. That is why only 'almost every C' is known.
- Exceptional C are those where floor(C^k) has bad distribution mod small moduli or bad singular series. Metric (Lebesgue-a.e.) arguments cannot reach specific bases.
- Guirous needs a prime-pair Hardy–Littlewood hypothesis uniform for shifts 0<h≤x to improve its constant.

## tractability
2

## attack
["Remove the metric averaging. Sieve upper bounds (Selberg or Brun) give ∑_{p≤x} 1_{p+h prime} ≪ x/log²x · ∏_{q|h}(1+1/q), uniformly in h. Then ∑_{k<l} S(floor(C^l)−floor(C^k)) needs only a bound on the average of ∏_{q|h}(1+1/q) over differences h=⌊C^l⌋−⌊C^k⌋. That average holds if the differences avoid residue classes mod small q, so one could try to prove it for every C from the differences themselves. Obstacle: for some C the floor(C^k) could be concentrated mod many small q. The trace recurrence handles Pisot C, and a general C may need an equidistribution-mod-q argument for ⌊C^k⌋ (a Weyl or Koksma-type statement), which is only known almost everywhere.", "Split off bad moduli. Handle C where ⌊C^k⌋ mod q is biased by a covering argument or a restricted-sum lower bound, so only the k's in good classes are used. A positive proportion of k in an interval is enough, because the first-moment count is ∑_k π(x−C^k) ≈ x·(log_C x)/log x ≍ x/log C. Obstacle: the second moment must be rebuilt for the sub-collection of k, and the constant may be lost.", "Unconventional: look for a counterexample or a sharpness check by computer. For C close to 1, such as 1+1/N, ⌊C^k⌋ is dense with many repeats, which is the opposite regime. For C with C^k almost an integer (Pisot-like, e.g. C slightly off an integer) test numerically whether the density is well below 1−exp(−1/log C). The complement bound x^{1−η} says the missed set is large only in a weak sense. An explicit transcendental C built so ⌊C^k⌋ lies in a few residue classes mod a large primorial would test whether density > 0 can fail, because p+⌊C^k⌋ would then avoid classes mod the primorial. Obstacle: this needs infinite coverage of residue classes by a single sparse sequence, and the Romanoff-type lower bound probably can't fail because primes occupy all coprime classes. So expect a positive answer, but the numerical search is cheap."]
