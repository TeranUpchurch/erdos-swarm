# Notes on Erdős 1107 (attempt 1, 2026-12-23)

Claim: for r>=2, every large n is a sum of at most r+1 r-powerful numbers.
r=2 is Heath-Brown's theorem. Open for r>=3. Data (prior_art.md) shows exceptions stop early, up to 4e10 for r<=10.

## Heuristic / direction
There are about c_r X^{1/r} r-powerful numbers up to X, so there are about X^{1+1/r} (r+1)-tuples and each n has about X^{1/r} expected representations. There is no local obstruction. A disproof looks hopeless, so the answer is almost surely yes.

## Attacks considered (and where each stops)
1. **Polynomial families.** Any polynomial P(t) whose values are all r-powerful is essentially c*Q(t)^r. So every summand family has degree >= r in each free variable. With r+1 summands the problem is at least as rigid as "diagonal forms c_1x_1^r+...+c_{r+1}x_{r+1}^r with r-powerful coefficients c_i". For a fixed choice of the c_i, even r=3 (four cubes) is a famous open problem. Freedom in the c_i is the only extra resource.
2. **Heath-Brown transfer (r=2 uses ternary QUADRATIC forms + Siegel/Duke-Iwaniec).** For r>=3 the analogous fixed-coefficient forms are diagonal forms of degree r in r+1 variables. No representation theorem exists for these (no analogue of the theory of ternary forms). Dead without new input.
3. **Circle method with two-parameter Weyl sums** f(a)=sum e(a x^r y^{r+1}). For fixed y this is a degree-r Weyl sum with coefficient a*y^{r+1}. Averaging over y gives a large-sieve-type gain, but it is nowhere near enough for an all-large-n result with only r+1 summands: even "almost all n" would need the mean value integral of |f|^{2(r+1)} at near-square-root size. Not available for r>=4.
4. **Almost-all version as a partial result.** For r=3 it is already known: Davenport (1939) shows almost all n are sums of 4 positive cubes, and cubes are 3-powerful. So nothing new there. For r>=4, "almost all n are sums of r+1 r-powerful numbers" is likely new but needs attack 3. Not achieved.
5. **Counterexample / local obstruction.** Ruled out by prior work: every residue class is covered, and computations reach 4e10.
6. **Weakening to r+2 or a constant C(r) summands.** C(r) ~ Waring G(r) ~ r log r follows trivially from Waring (r-th powers are r-powerful). Getting C(r)=O(1)*r or r+2 would still need substantially new circle-method input. Not new at the cheap level.
7. **Multiplicative closure / scaling.** The set is closed under multiplication, but scaling a representation of n/m only reaches multiples of m. It gives no covering argument.
8. **Greedy (largest r-powerful <= n, repeat).** Gaps between consecutive r-th powers near n are about n^{1-1/r}. Gaps between r-powerful numbers are also about n^{1-1/r} at best (density X^{1/r}). So after k greedy steps the remainder is about n^{(1-1/r)^k}, which never reaches O(1) in a bounded number of steps. Greedy gives O(log log n) summands, not a constant.

## Verdict
No result. A full proof for r>=3 would require a breakthrough beyond current Waring-type technology: it contains "4 cubes with flexible coefficients".
Best next idea: an "almost all n" theorem for r=4 or 5. Use the bilinear structure x^r y^{r+1} (variable coefficients y^{r+1}) and a large-sieve mean value over the coefficients, in the style of Brüdern / Kawada-Wooley.
