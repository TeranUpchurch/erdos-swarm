# Notes on Erdős #414 (attempt 1, 2026-12-23, small budget of about $6)

Result: none. This was a short attempt with no computation beyond what prior_art records.

## Attacks considered, and where each stops
1. **Good odd squares (extends Li's frontier lemma and the Hyp6666 funnel).** Call an odd square k² *good* if no odd n<k² has h(n)>k². That means τ(k²−d) ≤ d for every even d ≤ 2k−2. If infinitely many odd squares are good, then every odd orbit hits a square, because Li 4.1 says no annulus is skipped. The condition at d=2 needs k²−2 prime. At d=4 it needs k±2 both prime, since k²−4=(k−2)(k+2) has τ ≥ 4 with equality iff both factors are prime. For general d it needs the shifted values k²−d to have few divisors, for all d up to about exp(c·log k/log log k). This is the known Schinzel-type wall, and no unconditional route was found. **Dead.**
2. **Relaxed funnel (prior_art attack 1).** Odd crossings of an odd square land at odd values and stay odd. Allowing crossings therefore never forces an odd orbit to change parity, so it does not help the "odd orbits hit squares" leaf. It could only help same-parity coalescence. Not pursued.
3. **Even squares are never good for odd orbits.** For even k, τ(k²−1)=τ((k−1)(k+1)) ≥ 4 > 1, so some odd n always crosses an even square. Only odd squares can act as gates. This is a trivial observation.
4. **Density-to-all upgrade via dilation (prior_art attack 3).** There is no closure property of components under n→2n, so a sparse exceptional component cannot be excluded. Not resolved.
5. **Counterexample search.** Pointless: the statement is verified to 2^64.

## Computation (land.py)
For each odd k<3000, L_k is the set of values h(n) ≥ k² for odd n in [(k−1)², k²). A single-element L_k means a forced landing. Counts of |L_k|: 1 for 8 values of k, 2 for 175, 3 for 545, 4 for 545, 5 for 202, 6 for 23, 7 for 1. The k with |L_k|=1 are 3, 5, 9, 11, 15, 51, 255 and 315. Single forced landings are very rare and seem to die out, so the "single landing point" idea also looks dead in its static form. A version that works would need a dynamic argument, such as showing that the 2–4 landing branches re-merge within a few annuli; that is Li's liminf|A_k(E_k)|=1 issue.

## Best next idea
Find a *non-prime* local gate: a pattern on a short window below k² that forces every odd orbit entering the window into one point of the window (not necessarily k²), and from there onto k². A single forced landing point, rather than an empty crossing set, may need only "τ small" conditions, which Shiu/Henriot moments give in positive proportion. The next attempt should compute, for odd k up to about 10^5, the set of odd landing points of orbits entering [k²−2k, k²], and look for k where it is a single point.
