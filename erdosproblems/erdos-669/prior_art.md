# Prior art for Erdős Problem 669

## verdict
open

## evidence
- Only k=2 (limit 1/2, elementary) and k=3 (limit 1/6, Burr-Grünbaum-Sloane and Green-Tao) are settled. I found nothing determining lim F_k(n)/n² or lim f_k(n)/n² for any k≥4.
- Erdős Ledger page (https://erdosledger.com/problems/669) says the full question is open. Its accepted items (Green-Tao, BGS) are partial (k=3).
- Demin, Zenodo preprint of 2026-12-11 (https://zenodo.org/records/25081003): claims bounds only, with a window [1/28, 1/14] at k=4 and no exact limit for any k≥4. Unreviewed.
- Erdős Problem a Day report (https://erdosproblemaday.com/report/669): bounds only, status PARTIAL, and it says limit existence for k≥4 is not established.
- CAUTION: open PR https://github.com/lefttosolve2/open-math-agents/pull/266299 (asieke, parts.i; companion PR 266137 for parts.ii) submits a Lean answer to the formal-conjectures target. For k≠3 the answer is not a number. It is a noncomputable 'value' of two abscissas of series whose coefficients are built from finite counts with 2^best ≤ count ≤ bound·2^best, where best appears to be the maximal line count. It returns some x when the two agree.
- My reading of that file (from tool summaries, not a full line-by-line reading or compile): the construction re-encodes the liminf and limsup of the unknown sequence, much as Hadamard's formula does, so it names no constant and does not settle existence. A summarising model disputed that it was a re-encoding, but its own quoted bounds support this reading. It can satisfy the Lean statement without answering the mathematical question, so this does not count as a mathematical claim of the answer. Check it by hand if a Lean-only claim would block an attempt.
- https://lefttosolve.com/p/Erdos669.erdos_669.parts.i shows the problem as open with 'No verified solution yet', and records that a proof was sent by asieke.
- The other Left to Solve, formal-conjectures and GitHub leads named in status.json are by their titles variants (k=2, pair-count upper bound, limit ≤ 1/(k(k-1)), BGS) or proof shortenings, none of them the k≥4 limit.
- The formal-conjectures file tags parts.i and parts.ii as 'research open'.

## known results
- k=2: f_2 = F_2 = C(n,2) in general position, so the limit is 1/2.
- k=3: f_3(n) = floor(n(n-3)/6)+1 for large n (Green-Tao), and the limit for both f_3 and F_3 is 1/6 (BGS lower bound; lines with 4 or more points contribute no larger leading term by the pair count).
- Trivial upper bound: F_k(n) ≤ C(n,2)/C(k,2), so limsup F_k/n² ≤ 1/(k(k-1)).
- Melchior's inequality with the pair count gives limsup F_k/n² ≤ 1/((k+3)(k-2)) for k≥4, which is 1/14 at k=4. I checked the k=4 arithmetic.
- Claimed, resting on Bojanowski/Pokora: limsup F_k/n² ≤ 2/(3k(k-2)) for k≥6.
- Lower bound from a k×m grid with padding (claimed in the report, elementary): liminf f_k/n² ≥ 1/(k²(k-1)), which is 1/48 at k=4.
- Claimed by Demin (unreviewed): liminf f_k/n² ≥ 1/(4A*(k)) from lattice zonotopes, giving 1/28 at k=4; asymptotically ≥ 1.688/k³; limsup F_k/n² ≤ 1/(k²+3k-15) for k=5..8.
- The order of magnitude for large k is n²/k³ (Szemerédi-Trotter and lattice constructions). arXiv 2510.09769 gives constructions without explicit leading constants.
- Related but different: Erdős Problem 101 and the $100 question (no k+1 collinear); Solymosi-Stojaković give n^(2-o(1)) there.

## failed approaches
- Pair identity plus Melchior, as a linear programme: the report says it is saturated by a formal multiplicity vector, so it cannot beat 1/((k+3)(k-2)).
- Bojanowski-type inequality: likewise saturated at its own coefficient.
- Monotonicity of F_k under adding points does not give existence of lim F_k/n².
- Brute-force search over small rectangles or incidence structures does not reach the asymptotics.
- Tautological Lean 'answers' that re-encode the sequence's liminf and limsup do not determine a value.

## not checked
- erdosproblems.com, including its comments (not opened, per instructions).
- Demin's proofs: only an abstract-level summary of the Zenodo record was read.
- The Lean files were not compiled. parts.i was read only through tool summaries, its definitions of the coefficients and 'best' were not seen directly, and the parts.ii file was not read.
- The other open-math-agents 'shorten proofs' PRs and most GitHub repos were judged by title only. The vibemathing repo landing page showed no results.
- Original BGS, Green-Tao and Brass-Moser-Pach texts, and non-English or paywalled literature, were not re-read. No forward-citation search was done.
- status.json lists no failed sources, so there was nothing to retry.

## tractability
2

## attack
Aim to improve the k=4 upper bound below 1/14 rather than find the exact limit. Equality in Melchior plus the pair count would need about n²/14 lines with exactly 4 points, about n²/14 ordinary lines, and o(n²) of other multiplicities. Dually, this is a real line arrangement whose vertices are almost all double or quadruple and whose faces are almost all triangles. Try a stability lemma: show that large near-simplicial patches must follow a periodic local pattern (for example, a square grid with diagonals), then show that straight lines cannot sustain that pattern across a positive proportion of the arrangement. That would give 1/14 − ε. The obstacle is that the near-equality structure is only local, with o(n²) defects that can cut lines repeatedly, and a single line crosses order n others. Closing the gap to the claimed lower bound of 1/28 would need much more. A smaller separate target is existence of the limit, which needs a density-preserving blow-up construction; none is known to me.
