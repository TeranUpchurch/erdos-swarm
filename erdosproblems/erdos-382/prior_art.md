# Prior art for Erdős Problem 382

## verdict
open

## evidence
- Tao arXiv 2603.27990 (v2) gives asymptotic counts of integers in 'bad' intervals (product divisible by square of its largest prime). It has no general bound on v-u for bad intervals. Its v^{o(1)} length bounds, exp(log^{2/3+o(1)}), apply only to 'very bad' and F3 intervals. Page text was only partly read (first 100k of 173k characters).
- Yi Yu, Zenodo 24721148 (AI-generated, not peer-reviewed): the union of qualifying intervals has density zero, O(X/log X). Its abstract says neither question is answered and the full problem remains open.
- Ramachandra 1969 (J. London Math. Soc.): v-u <= v^(1/2-eps) for large v. This is a power bound, not v^{o(1)}. It is already marked solved as a variant in formal-conjectures and Left to Solve.
- Computations: maximal bad intervals of width up to 20 are known, e.g. [p^2-20, p^2] with p=3752843851, Lean-verified in rolottr's repo. Cababie's OEIS A388850 list, Jack's GitHub search and the Palomar width-17 check all show only finite widths. No construction gives unbounded width.
- Open lefttosolve2 PRs for Erdos382 parts.i and parts.ii are Lean-agent batches. They do not obviously contain a full resolution, and I did not open them.

## not checked
- Remaining 73k characters of Tao's paper, in case a remark on 382 sits there
- Contents of the lefttosolve2 PRs for parts.i and parts.ii
- vibemathing repo contents
- OEIS A388850 comments in full
- Whether anyone holds a reservation on this problem (erdosproblems.com forum not accessible)

## known results
- Ramachandra 1969: v-u <= v^(1/2-eps).
- Tao 2026: counting asymptotics for bad intervals. Integers up to x in bad intervals number x exp(-(sqrt2+o(1))sqrt(log x loglog x)).
- Yu 2026 (unreviewed): the union of qualifying intervals has density zero.
- Explicit witnesses of width up to 20 (A388850). Width 14 is absent below 2e14, but later lists show widths 16-20 exist.
- Very bad intervals: length at most 2 is Erdős–Selfridge and remains open. It would imply no three consecutive powerful numbers.

## failed approaches
- Sieve and density methods give only counting or density results. They do not bound v-u pointwise below v^{1/2-eps}.
- Ramachandra's method stops at a power saving. v^{o(1)} would need a much stronger result on smooth numbers in short intervals, or on prime gaps relative to the largest prime.
- Brute-force search finds only widths up to about 20, with endpoints around 1e19. It gives no pattern that extends to arbitrary width.

## tractability
2

## attack
["Construct arbitrarily wide intervals (the 'can v-u be arbitrarily large' part). Take p with p^2 in the interval, so that all other numbers in [p^2-H, p^2+K] are p-smooth. Impose congruence conditions via CRT and a sieve on p, so the neighbours p^2-j factor into primes below p. The witnesses [p^2-20,p^2] are of this form. The obstacle is showing that H consecutive values of a quadratic polynomial are all p-smooth for infinitely many p, which is a smooth-values-of-polynomials problem. Heuristically it is plausible, since p^2-j factors as (p-a)(p+a) when j=a^2, but it needs a smoothness-in-short-intervals result.", "Extend the search with a structured, sieve-based enumeration of p up to about 1e12, requiring p^2-j to be p-smooth for j=1..H. Look for width 21 or more and fit a growth law for the least p against the width. The obstacle is cost: the p^2 sizes make factoring expensive, but a sieve over p with a smoothness filter is cheap. A clear growth law would suggest a construction.", "Unconventional: treat it as a Pell or abc-style problem. Choose u as a product of high powers of small primes with several nearby shifts, so the interval is dominated by smooth numbers, and apply Størmer-type or ABC-conditional arguments. Conditional on ABC, a very long interval might be forced to contain a prime power of the largest prime, which could give v^{o(1)} conditionally. The obstacle is that this is conditional, not unconditional."]
