# Prior art for Erdős Problem 930

## verdict
open

## evidence
- formal-conjectures 930.lean (fetched) tags the main theorem erdos_930 as `research open`. Only the r=1 variants are marked solved: consecutive_strong is Erdős–Selfridge Thm 2, and consecutive_integers is Thm 1. The 'solved' flags from Left to Solve, the Palomar registry and the Lean PRs all concern r=1 (Erdős–Selfridge 1975), not general r.
- Koch's Zenodo preprint 25161432, read via its abstract only, says 'The unrestricted minimum-length question in Erdős problem #930 remains open.' Its claims are restricted: if the product is a perfect power, log L = O_r((log N)^(2/3)(log log N)^(1/3)). A fixed-binary-form radical argument also excludes exponents greater than r when the minimum length is large. Neither result settles the question.
- Svyable PR 215 (Lean) covers only direct polynomial identities for 2 or 3 affine blocks. That is not the integer statement.
- rolottr/erdos-930-interval-squares says the fixed-r conjecture 'remains open'. It gives Lean lower bounds on k: if π(2rd)≤r then k>d, so k≥9 for r=3 and k≥14 for r=11..16. A C++ search over pairs of intervals of length ≥5 with endpoint ≤8·10^6 found no square products.
- jaredwilder repo gives the two-block, length-4 square example {33..36}∪{1680..1683} (product 3361826160²). It also gives Pell families for lengths 2 and 3. These show the threshold k must be at least 5 for r=2; they do not settle the question.
- The lefttosolve2/open-math-agents PRs for Erdos930 are automated agent output. Titles such as 'large prime partners and endpoint bounds' and the variants all look like partial or r=1 work. I did not open them.
- Searches turned up no 2026 paper that proves or disproves the general statement. Pratt arXiv 2611.33008 is about arithmetic progressions with small exponents and does not mention disjoint intervals. arXiv 2610.01899 only cites Skałba in passing.

## not checked
- Full text of Koch's Zenodo preprint (only the abstract was read), so the exact thresholds in its theorems are unknown.
- The open-math-agents PRs (270640, 276521, 158353, 301113, 333063, 286012) and the Svyable PR; I did not check whether any contains a full-r proof.
- The plasma-ai claim page and the vibemathing repo.
- Skałba's 2003 and 2019 papers (Colloq. Math. 98; IJNT 15). They concern constructing disjoint blocks whose product is a high power, which probably gives lower bounds for k, but I did not read them.
- Whether the r=2 case with exponent 2 is proved for large k (e.g. via Bennett–Van Luijk or Bauer–Bennett).
- The tool results gave no arXiv listing for the last few weeks, so recent preprints could have been missed.

## known results
- Erdős–Selfridge 1975: for r=1, a product of ≥2 consecutive integers is never a perfect power.
- Koch 2026 (unreviewed, Zenodo): a perfect power forces log L ≪_r (log N)^(2/3)(log log N)^(1/3). Exponents greater than r are excluded for large minimum length.
- Lower bounds on k: for r=2 and squares, k≥5 (the length-4 example 33..36 with 1680..1683). The Lean/Pell constructions give k≥9 for r=3, k≥12 for r=5..7 and k≥14 for r=11..16.
- Erdős–Graham's question on squares from blocks of length ≥4 was answered negatively in some cases: Ulas for r=4 and r≥6 with k_i=4, Bauer–Bennett for r=3 and 5, and Bennett–van Luijk for r≥5 with length 5. The k in this problem must therefore grow with r.
- Skałba 2003 and 2019 construct products of disjoint blocks that are powers.

## failed approaches
- Direct Erdős–Selfridge generalisation: for one block, a prime p≥k with valuation not divisible by l comes from Sylvester–Schur-type arguments. With several disjoint blocks, a prime can divide two blocks and its valuations can add up to a multiple of l, so a 'private' prime is not guaranteed. Koch obtains such primes only in a restricted range, via the bound on log L in terms of N.
- The Svyable polynomial/affine approach only handles identities as polynomials, not integer values.
- Computational search for length ≥5 with r=2 (endpoint ≤8·10^6, squares only) finds nothing. This is evidence for the conjecture, not a proof, and it does not cover higher powers.

## tractability
2

## attack
1) Remove the log L restriction in Koch's bound. When the longest interval is huge relative to its endpoint (L close to N), use Sylvester–Schur / Erdős–Selfridge primes from the longest interval and show that some prime in (L, 2L) or just above the other intervals' lengths has valuation exactly 1 or a non-multiple of l. The obstacle is that the other r−1 intervals can contribute that same prime, and covering small L relative to N needs smooth-number or abc-type input. 2) Look for a counterexample in the fixed-r, high-exponent or odd-exponent regime, which the searches skipped. Use a sieve over squarefree 'signature' vectors: each interval of length ≥k gives a vector in F_2^π(·), and a square needs the r vectors to sum to zero. Search r=2 or 3 with k=5..8 using smooth-number enumeration (Størmer-style) and meet-in-the-middle on signatures, and also test cubes. A found example would refute the claim for that r with k, so the k-for-r relationship matters. 3) Unconventional idea: treat it as a linear-algebra/lattice problem over F_l. Show that for lengths ≥k the valuation vectors v_p(interval) over primes p∈(k/2, k) are linearly independent mod l for any r intervals. This turns the problem into a finite determinant-type statement independent of the position N, and a SAT/ILP check could settle small r to see the pattern for the true k(r)."]
