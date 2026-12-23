# Prior art for Erdős Problem 420

## verdict
answered_or_claimed

## evidence
- Parts (ii) and (iii) (density of F(log n,n), and of F(f,n) for monotone f→∞, f≤log n) are claimed PROVED by Plasma AI, with a Lean formalization. The Erdős Ledger lists the claim as accepted on 2026-10-20 (scope partial). Source: raw plasma-ai claim page 2026_10_23_plasma_ai.md and https://erdosledger.com/problems/420. The claim says it covers every nondecreasing f→∞ with f≤log n eventually, and every tail n≥N, so it matches the exact statement of (ii) and (iii).
- The plasma-ai/erdos-420 repo README says the first question, on (log n)^C, is not addressed. The proof uses a covering argument, Maynard's sieve, a Selberg upper sieve and a sliding window. It depends on Theorem 1.1 of a separate OpenAI preprint, which I did not identify. I could not independently check the proofs.
- Part (i), divergence of F((log n)^C,n) for large C, is still marked open on the Ledger and in formal-conjectures (erdos_420.parts.i has sorry). I found no claim that settles it.
- The solved variants in formal-conjectures are EGIP96 Corollaries 2 and 3. Corollary 2: for infinitely many n, K(n) > log n·log₂n·log₄n/(9 log₃³n), so F<2 infinitely often for f=c log n. Corollary 3: K(n)<n^{4/9} for large n. Freiberg, arXiv:2609.15597 (Sept 2026), improves the Rankin-type lower bound by a factor of order log₃ n. None of these settles (i).
- Many open lefttosolve PRs (open-math-agents) target parts i, ii and iii. Several describe Lean-verified batches, so people are actively working on part (i) too, but I did not look at their content.

## not checked
- The full text of EGIP96 (math.dartmouth.edu/~carlp/factorial.pdf), to see what it says about (log n)^C and what the best unconditional upper bound for K(n) is.
- The Plasma AI Lean proof and the OpenAI preprint it depends on. I did not verify that the density claim is correct.
- The content of the lefttosolve2/open-math-agents PRs for parts.i. I did not check whether any of them claims a proof of (i).
- The vibemathing repo for #420 and the Palomar registry entry.
- arXiv listings for the last few weeks, other than a couple of searches. Direct arXiv searches for 'F((log n)^C' returned nothing.

## known results
- EGIP96 (Erdős–Graham–Ivić–Pomerance, 'On the number of divisors of n!', 1996): the ratio d((n+1)!)/d(n!)→1 on a density-1 set. Limit points of d((n+1)!)/d(n!) are exactly 1+1/k and 1 (also noted on #419). K(n)>n^{4/9} fails: K(n)<n^{4/9} for large n. K(n)/log n is unbounded, with the Rankin-type bound given above.
- Freiberg 2026 (arXiv:2609.15597) improves the infinitely-often lower bound for K(n) by log₃ n.
- Plasma AI 2026 claim: density in (1,∞) for monotone f→∞ with f≤log n, which would answer (ii) and (iii) affirmatively.
- Note that F(f,n) is nondecreasing in f, so (i) holds for large C if it holds for one C. The F<2 results show that for f≈log n·(log₂ n)·... divergence fails along a subsequence, so any C must be at least 1 (and in fact more than 1).

## failed approaches
- The covering/sieve constructions (Erdős–Rankin type) give long runs of integers with only small prime factors. These make F small, 2 or less, along a sparse set of n. The problem is that they cap what you can show about F(f,n) for f up to about log n·log₂n·log₄n/log₃³n, and Freiberg only moves this by log₃ n. So these methods show the failure of divergence for small f, not divergence for a large power of log n.
- I found no recorded failed attempt at (i) specifically.

## tractability
2

## attack
Only part (i) remains, assuming the Plasma AI claim holds. (1) Direct lower bound. Write log τ(m!)=Σ_p log(1+v_p(m!)). Going from n to n+k multiplies τ by Π_{p|(n+1)...(n+k)} (1+v_p(n+k)!)/(1+v_p(n!)) at the primes that gain a power. Show that among k=(log n)^C consecutive integers there are enough integers with large prime factors, with a cumulative gain of at least log 2. The obstacle: the Erdős–Rankin-type construction shows one can find n where (n+1..n+k) are all smooth for k up to about log n·log₂n·log₄n/log₃³n. For k=(log n)^C with C>1 you need a quantitative bound on smooth runs. The standard Jacobsthal-type or Rankin upper bound for the maximum run of integers that are all covered by small primes gives only (log n)^(1+o(1)) via the primes in (n, n+k]. So you probably need a sieve or a large-sieve bound, together with a lower bound on τ-contributions from prime factors p>k, since every prime p in (k,n+k] dividing one integer of the interval gives a factor 2 for small p and about (1+1/ a) for larger. The deciding step is to show F≥2 at a smaller k than the prime-gap threshold, which Corollary 3 currently does at n^{4/9}. Improving this from n^{4/9} to polylog needs strong prime-gap or smooth-number input. This is at the Maier/Baker–Harman–Pintz barrier unless the shift can use any prime factor at all, not just primes. Check whether the gain from a single prime p||m with p>k (factor 2 if p∤n!, which needs p>n, so no) is really available. The more practical gain comes from primes p≤n that cross a power-of-p threshold. (2) Computational search. Compute the true K(n) for n up to about 10^7 to 10^9 via v_p updates, and look at the growth of max_n K(n)/log n. If it shows (log n)^(1+ε) or more, it suggests C slightly above 1 may fail, and the data would guide the correct conjecture. The obstacle: the extremal n are huge, so this is only heuristic. (3) Unconventional: use the Plasma AI covering-plus-Maynard framework in reverse. Their density proof shows F((log n),n) takes values near any target in (1,∞), so the set where F<2 for f=log n is not sparse. If F(log n, n)<2 for a positive-density or at least large subset, divergence for C=1 fails, and then (log n)^C for large C could hold only through a quantitative statement such as 'K(n)≤(log n)^C'. Try to prove the corresponding upper bound K(n)≤(log n)^C by using the Maynard-sieve fact that every window of length (log n)^C contains integers with a prime factor in (n^{1/2}, n], then counting (1+1/v_p) contributions. Check this against the Plasma AI proof, because it may contain a lemma that already gives most of this."]
