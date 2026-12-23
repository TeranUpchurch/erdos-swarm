# Prior art for Erdős Problem 693

## verdict
answered_or_claimed

## evidence
- A ResearchGate listing (Sayantan Roy, dated Sept 2026), titled 'A Complete Solution to Erdős Problem 693: Maximal Gaps in the Set of Multiples of the Interval (n, 2n)', claims the maximal gap is Θ_k(log n) for fixed k≥2. That would answer the question yes. The search snippet says the upper bound uses a first-moment estimate, the Lovász Local Lemma and a CRT derandomisation, and that the lower bound comes from Rankin–Westzynthius prime gaps. I could not open the page (HTTP 403), so I only have the snippet. It is unreviewed and not on arXiv as far as I could find.
- The same author's Zenodo paper (record 23051607, 2026-09-30, 4 versions in one day, 'On Erdős Problem #693: Divisor Clustering, Second Moments, and a Conditional Solution') says the problem is open. I read the PDF. It only proves G ≤ (log n)^{1+α+ε} conditional on an unproved 'Strong Divisor Uncorrelation Conjecture', and its unconditional bounds are (log n)^{α+o(1)} ≤ G ≤ n^{o(1)}. Its proofs have visible gaps: Janson's inequality is applied with an unjustified dependency graph, and the lower-bound proof is a hand-wave. So this paper does not settle the problem, and it sits awkwardly beside the ResearchGate 'complete solution' claim.
- Bennet Luis Koch, Zenodo 25129874 (2026-12-12), 'Waiting times and short correlations for integers with a divisor in an interval'. I read the PDF. Typical gaps and waiting times up to n^k are (log n)^{δ+o(1)} with δ≈0.086071. Pairs at shift h≤(log n)^B have density (log n)^{-2δ+o(1)}. Theorem 2 gives G_k(n) ≫_ε log n·log₂n/(log₄n)^{1+ε} along a subsequence, for all k≥2 at once. It states that a uniform polylogarithmic upper bound for the maximum 'remains open here'. It cites Roy's Zenodo paper only as a 'conditional approach' and does not use it. If Koch's Theorem 2 is correct, it exceeds log n by a log log n factor. That contradicts the ResearchGate Θ(log n) claim, so one of the two is wrong. Koch's paper acknowledges that ChatGPT and Codex were used to develop the arguments.
- The Erdős Problem a Day working report (computed 2026-07-28, label PARTIAL) says the problem is open. It gives only a trivial O(n^{2/3}) bound for the internal gap, via Erdős–Turán and van der Corput, and notes that the discrepancy error term swamps a polylog window. It also cites Tenenbaum, who calls this a 'deep open question'.
- Formal-conjectures PR #4086 (merged 2026-05-27) lists erdos_693 as 'research open'. The lefttosolve2 PR #115204 file Erdos693.erdos_693.R2 only proves a reduction. It shows that the Nat.log bound H2 implies the Real.log statement, and H2 itself is not proved. The other Lean/batch PRs in status.json are reductions or batches, and I did not open each one. The chy4pro and vibemathing GitHub repos make no proof claim: the first is computational data and says 'nothing here is a proof', and the second is a candidate-only harness with no stated result.
- Computation (chy4pro README): for k=2, exact maximal gaps run to n=22930 with a(n) ≤ 0.67·log²n. The record is a(7723)=47. This is consistent with a polylog bound but does not prove one.

## not checked
- The full text of the ResearchGate 'Complete Solution' (403). I cannot say whether its argument is correct, what exactly it proves, or whether it has a Zenodo or arXiv twin. I did not search for a Zenodo or arXiv version by title.
- The actual contents of the Lean files in the lefttosolve2 PRs, apart from #115204. In particular I did not open the R2.H2 and R2.H2.R2 files or the 15-file batch PR #290994 to see whether any of them proves the full statement.
- Koch's reference [7], 'MikhailLevit1987, Math-8300-A3, we-solve, 22 Oct 2026': it is not a standard publication and I found no trace of it.
- A comprehensive arXiv listing search for the last few weeks. Web search surfaced nothing on arXiv beyond the unrelated Erdős #647, #650 and #711 papers.
- I could not open the erdosproblems.com page or its forum, because of the robots exclusion. So I do not know the site's current status or comments on #693.

## known results
- Ford (Annals 2008): the number of integers up to x with a divisor in (y,2y] is x/((log y)^δ (log log y)^{3/2}) up to constants, with δ=1-(1+log log 2)/log 2≈0.086. This is the density of the set A.
- Koch (Dec 2026): for fixed k, typical gaps and waiting times are (log n)^{δ+o(1)}. Along a subsequence the maximum gap is ≫ log n·log₂n/(log₄n)^{1+ε}. No uniform upper bound is given.
- Trivial upper bound: max gap ≪ n^{2/3}, from the discrepancy argument in the Erdős Problem a Day report.
- Lower bound from Rankin-type Jacobsthal constructions: about log n·log₂n/log₃n, which Koch improves slightly (to the form above).
- Computation: for k=2 the exact maximal gap is ≤ 0.67·log²n for 100≤n≤22930. OEIS A391118 lists the k=2 values.

## failed approaches
- First/second moment (Chebyshev) and Janson-type arguments on short windows: Ford's second-moment bound S₂ is weaker than needed by a factor 1/δ(n) = (log n)^{δ}(log log n)^{3/2}, so the variance bound is too weak. Roy's paper reduces everything to an unproved conjecture on this point.
- Erdős–Turán plus van der Corput on the remainder term: the error term O(n^{2/3}) swamps a window of length (log n)^O(1).
- Ford's short-interval theorem needs interval length ≳ x/(log)^{10}-type, far longer than polylog.
- The lcm trick gives a gap ≥ n+1, but that point is beyond n^k for large n, so it does not disprove the conjecture.
- Koch's Fourier/bilinear transfer (Duke–Friedlander–Iwaniec Kloosterman bounds) controls only fixed shifts h≤(log n)^B in average or density. It does not control the worst window.

## tractability
1

## attack
First settle the competing claims: obtain the full text of Roy's ResearchGate paper and check its Lovász Local Lemma/CRT step. Its claimed Θ(log n) contradicts Koch's Theorem 2 (a log log n factor above log n), so one of the two is wrong, and I would bet on the claimed solution. If you want to attack the problem itself, the most concrete line is to prove a lower bound on P(a window of length (log n)^C contains no element of A) that survives a union bound over about n^k windows. That needs an almost-sure (not average) version of Koch's pair-correlation estimate: the second moment of F over windows with an exponentially small tail. It would also need the 'selected large prime' sieve to give independence between windows at the scale (log n)^δ. The obstacle is that the point of Koch's Theorem 1 (typical windows) is that rare bad windows are exactly where the tail probability is uncontrolled. Moments only give polynomial tails, while a union bound over n^{k-1} windows needs a tail of about n^{-(k-1)}. A construction-side alternative is to push Koch's recursive CRT construction to a (log n)^{1+c} gap, which would disprove the polylog-with-small-exponent version but not the (log n)^{O(1)} question."
