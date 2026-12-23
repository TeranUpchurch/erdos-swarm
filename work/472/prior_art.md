# Prior art for Erdős Problem 472

## verdict
open

## evidence
- I found no proof or disproof, claimed or reviewed, of the existence of a seed giving an infinite sequence.
- Zenodo 24703496 (Yi Yu, 2026-12-01, AI-reviewed, not peer-reviewed) rules out only bounded, uniformly recurrent lags on a tail, and says Ulam's question remains open.
- Zenodo 24706032 (same author) gives simultaneous divisibility under recurrent bounded lags and says the full problem remains open.
- Zenodo 24722329 is conditional on the same lag hypothesis, which is not known for the least-prime rule. It says Problem 472 remains open.
- github.com/mocca95/erdos-472-prime-sequences claims only partial, density, random-seed and conditional results plus computation, and states that the question remains open.
- erdosproblemaday.com/report/472 reports 10^7 terms from seed (3,5) and says the problem is not solved.
- google-deepmind/formal-conjectures 472.lean marks the main statement and both variants 'research open' with sorry, and has no formal_proof attribute.
- The two lean4human repositories titled 'Infinitude...' and 'Existence of an infinite...' show target and submission templates only. The fetched pages show no solution.
- OEIS A389713, per search summary, says it is unknown whether the sequence is infinite.
- The vibemathing repository is a candidate-only workspace and its page shows no result.
- DataCite, listed as a failed source, was retried successfully. The records returned were the three Yi Yu preprints, each in two versions.

## not checked
- erdosproblems.com/472 and its comments (excluded by robots.txt). A search summary quoting it was seen, but the page was not opened.
- Full PDF/TeX of the Zenodo preprints and of the three mocca95 manuscripts. Only landing pages and the README were read, so none of their theorems is verified.
- Diffs of the lefttosolve2/open-math-agents PRs (R1, R1.H1, batch 280964). The PR 78055 page does not say what it proves.
- Contents of the Lean targets and open issues in the lean4human repositories, and the research folders in the vibemathing repository.
- TheJustinSunPrize PRs (their titles indicate a formalization registration and a small example), Erdős–Graham p. 94, and Guy's Unsolved Problems in Number Theory.
- No zbMATH or MathSciNet search.

## known results
- From seed (3,5), mocca95 reports two independent programs agreeing to 10^9 terms: last prime 63,015,107,567, largest gap 5,856. This is self-reported and not reproduced here.
- Under the strict-history rule a one-element seed cannot extend (proved in the formal-conjectures file). Seed (3,7) stops under the strict rule but has candidate 13 if the current term is allowed as a partner.
- Claimed (AI-assisted, unreviewed): bounded, uniformly recurrent summand lags cannot occur in any infinite sequence of this kind (Yi Yu). The least-prime orbit is stated to have unbounded lags.
- Claimed (mocca95, unreviewed): any infinite sequence has relative density zero among the primes, with growth lower bounds. For seed length up to (log X)^B, the proportion of random seeds surviving forever tends to 0.
- Claimed (mocca95, unreviewed): conditional affirmative answers for long complete seeds in the 1 mod 6 progression, under either of two unproved uniform prime-tuple estimates.
- Claimed (mocca95, unreviewed): deleting o(X/(log X)^2) primes up to X can make every finite seed terminate, in that modified prime set.

## failed approaches
- Finite sieve or fixed-shift arguments: the partner indices in an infinite orbit must be unbounded, so a fixed set of shifts cannot sustain it.
- Known prime-difference results (Pintz; Huang and Wu, as cited in the problem-a-day report) do not give a representation for each specific q_n − 1. This is a Maillet-type pointwise requirement.
- Pure counting of prime pairs is claimed insufficient because of the deletion obstruction (mocca95, second paper).
- One of the two uniform tuple estimates cannot be extended to long tuples with unrestricted polynomial shifts (mocca95, third paper, Theorem 8).
- Computation to 10^7 or 10^9 terms gives no uniform guarantee.

## tractability
1

## attack
These are my own assessments, not results from the literature.

The expected answer is yes. A long seed offers many partners at every step, so heuristically the chance of getting stuck is negligible. A proof needs a prime q_n + q_i − 1 at every step of one deterministic orbit. That is a pointwise Goldbach/Maillet-type statement, which no current method gives. A disproof would need every seed to reach a q_n − 1 with no suitable prime-difference representation, which is heuristically false and not findable by search. I found no loophole in the statement: allowing i = n, using the prime 2, or using tiny seeds does not decide it.

1. Averaging over long, dense seeds. Use exceptional-set bounds for prime differences (Montgomery–Vaughan type) and vary the last seed prime to steer the orbit, aiming to show that some seed avoids every exceptional shift. Obstacle: the orbit is infinite and deterministic, so a power-saving exceptional set at each scale does not stop it from landing in that set. Trajectories from different seeds may also merge. You would need an equidistribution statement for orbit endpoints, and none is known.

2. Weaken the conditional input. Start from the claimed conditional theorems (complete seeds in 1 mod 6) and replace the uniform tuple estimate with something on average, for example of Bombieri–Vinogradov or Maynard–Tao strength. Obstacle: the least-prime choice depends on all earlier primality outcomes, and sieve methods cannot certify a prime for a prescribed shift because of parity. Realistically this yields only another conditional result.

3. Unconventional: treat the problem as a survival or percolation question on the tree of seeds. Try to build a measure on seeds, chosen adaptively in blocks (a Cantor-type construction), whose orbits have positive survival probability, using the freedom that the seed may be arbitrarily long and carefully structured. Obstacle: a finite seed fixes only finitely much freedom, while infinitely many steps must be certified afterwards. Compactness gives at best an infinite seed, which does not answer the question.

A computing budget is unlikely to move the exact statement.
