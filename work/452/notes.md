# Notes on Erdős 452 (attempt 1, 2026-12-23)

Claim: L(x) = the longest run of consecutive n in [x,2x] with ω(n) > log log n. Known bounds:
(1+o(1)) log x/(log log x)^2 ≤ L(x) ≤ x^{(1+o(1))/log log x}. The upper bound is claimed, not refereed.
Result of this attempt: **none**. Below are the attacks I pushed and where each stopped. B = log log x throughout.

## Data (runs.py, ω sieve up to 1e8; about 16 s)
x=2^k, L(x): 2^20:17, 2^21:22, 2^22:25, 2^23:29, 2^24:29, 2^25:38.
L/log x is roughly 1.2 to 2.2. L·B²/log x grows: 8.5 at 2^20, 17.8 at 2^25.
The data fit the scale L ≍ log x, which is the random-model heuristic, and are nowhere near the CRT scale log x/B².
L jumps when ⌊log log x⌋ changes. For example, at x=2^10 L=29 because ω≥2 suffices there, and at 2^11 L=5.
So plots need to be read within ranges of x where ⌊log log x⌋ is constant.

## Attack A: CRT plus a random cofactor with a union bound (extends the CRT lower bound)
Fix n mod Q with Q = x^θ. Then n+k = a_k·c_k, where c_k runs through an arithmetic progression with T = x^{1-θ} terms.
P(ω(c) ≤ r-1) ≈ B^{r-2}/((r-2)!·(1-θ)log x). For a union bound over L ≈ log x/B² positions:
- r=2: need 1-θ ≫ 1/B². This saves 2 paid primes per position, a gain factor of about 1+2/B.
- r=3: need 1-θ ≫ 1/B. The loss in θ cancels the gain of 3/B.
- r=4: needs 1-θ ≥ const, so it loses a constant factor.
Conclusion: the gain is O(1/B) relative. That is smaller than the existing o(1) of the CRT bound (about 2·logloglog x/B), so it is NOT a publishable improvement.
Poisson large deviations make this a hard limit for any union bound. Saving cB paid primes needs P(Poisson(B) < cB) ≤ e^{-B}, i.e. 1-c+c·log c ≥ 1, which never holds for 0<c<1.
So any union-bound or first-moment method saves only O(1) primes per position. A constant-factor gain needs a JOINT lower-bound sieve over about log x/B² shifts.

## Attack B: the supply of small primes (lower bound)
A prime p<L costs log p per p-th position, which is very cheap, but the total supply is L·Σ_{p≤L} 1/p = L·logloglog x incidences, against the L·B needed.
Prime powers do not help ω. Structured n (n = N!·t and similar) just moves the problem into the cofactor N!t/k+1, which is coprime to the small primes. Dead.

## Attack C: upper bound from multiplicative sumsets and primes in almost all short intervals
Idea: write n = m·p_1·p_r and use the fact that A_r = {log p : p ~ y_r} meets all but a small measure of windows of width δ = H/X.
I made the sumset step rigorous: if no a∈A_1 works, then the exceptional set E_r(δ/2) has measure ≥ min(|A_1|δ,1)/2.
It needs |A_1| ≥ 1/δ and y_r^{1-θ} ≥ 1/δ, where θ is the almost-all exponent. That forces X ≥ δ^{-2} roughly, i.e. H ≥ X^{1/2+}.
Any "almost all intervals" input loses the worst-case interval at a polynomial cost. Dead for x^{c/B}.

## Attack D: Ω versus ω in the Richert weights
At best this changes lower-order terms. The constant 1 in x^{(1+o(1))/B} is the dimension-1 sieve limit, level ≈ H. Not pursued further.

## Attack E: decide (log x)^k
The data suggest L ≈ 2 log x up to 3e7. There is no rigorous route: the problem needs either a joint lower sieve over about log x shifts, or Cramér-type gap control.

## Best next ideas (untried)
- Adapt Lau's (arXiv 2604.15042) random multi-shift weights in the REVERSE direction (many factors), with a joint exponential-moment bound instead of the union bound. The obstruction from Attack A says the joint tilt must reach primes above x^{1/L}.
- Extend the numerics to 1e10 with a segmented sieve and fit within each range of constant ⌊log log x⌋.
