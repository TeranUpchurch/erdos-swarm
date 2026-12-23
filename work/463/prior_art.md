# Prior art for Erdős Problem 463

## verdict
open

## evidence
- Formal-conjectures 463.lean (Google DeepMind) still has erdos_463 tagged 'research open' with sorry; statement matches status.md (exists f→∞, all large n, composite m, n+f(n)<m<n+minFac m).
- Hexagon 2611.01517v2 (Meng Tong, AI-assisted, unreviewed): only almost-all results. For almost all n there is a composite m with n+(1-o(1))√n<m<n+p(m). The abstract says the all-large-n versions of #385/#463 remain open. It does not settle the exact statement.
- Zenodo 25065057 (Yi Yu, preprint): counts of n near the √n ceiling, a positive proportion at scale X^{1/4} log X, and a prime-pair criterion for n=s²-s+1. The abstract says 'the original eventual-existence question and the asymptotic question remain open.'
- Zenodo 25134542 (Yi Yu working notes, 12 Dec 2026): restricted files, content unreadable, so I can't tell whether it claims more.
- Related almost-all work on #385/#430: Zenodo 24698533 (Poisson law, AI-generated, pointwise problem called open), Zenodo 24705771, Hexagon 2612.00213 (Malek). Gafni–Tao arXiv 2508.06463 gives an almost-all F(n)>n with O(X/log²X) exceptions. None settles all n.
- Tao's 2024 blog on #385 says the pointwise question likely needs a parity-problem breakthrough that excludes Siegel zeroes. Comments there report that the bad n for F(n)>n are of the form p+1 and have zero density, and that F(n)-n ≥ p-2 at n=p²+1.
- The lefttosolve2 'open-math-agents' PRs for Erdos463.erdos_463.R1/R2/H1 are reductions or sub-lemma files. The R1.H1 page was bot-rejected for format and doesn't state a theorem. None is shown to prove the full statement. The vibemathing repo is a candidate-only scaffold with no results. The JSP-000463 PRs in TheJustinSunPrize/awards concern unrelated content (a graph C3/C4 formalization and an Erdős 573 disproof). The formal-conjectures PR 2924 'known_result' was closed, and its contents were not read.

## not checked
- Contents of the lefttosolve R1/R2 reduction files, which I did not read; they could contain a claimed full proof or a conditional statement.
- Yi Yu's restricted 12 Dec notes and the Zenodo certificate supplement.
- The Malek preprint (Hexagon 2612.00213 and the Zenodo record). The PDF fetch returned binary data and my search did not find the record. I did not run local PDF extraction.
- arXiv 2608.24930 (sum of least prime factors in short intervals) beyond its abstract. It looks related to #462, not #463.
- The last ~9k characters of Tao's #385 post and its comments.
- conjectures.io page for 463 (HTTP 522) and erdosproblems.com (excluded by the rules).
- formal-conjectures PR 2924 and issue 2083 contents.
- Whether #463 follows from a stronger version of #385(ii), F(n)-n→∞, and what the exact relation is.

## known results
- Trivially F(n)<n+√n. Almost-all n have a composite m in (n+(1-o(1))√n, n+p(m)) (Tong, unreviewed). Malek reportedly proved F(n)=n+(1+o(1))√n for almost all n (unverified).
- Gafni–Tao (arXiv 2508.06463): almost all prime gaps contain a rough number, which gives an almost-all F(n)>n.
- Numerically, the largest bad n for F(n)>n found in Tao's #385 thread was about 267680 (bad n are p+1). Another source reports no exceptions up to 1e11 for the all-n statement.
- If n=p²+1 then F(n)-n ≥ p-2, so F(n)-n is unbounded along this sparse family.
- Yi Yu: both deficits at the same n cannot be below n^{1/4}-O(1).

## failed approaches
- Standard sieve methods are blocked by the parity problem. Tao suggests the pointwise #385 needs a parity breakthrough that excludes Siegel zeroes, and says Siegel zeroes may not be the only obstacle. GRH alone would not dispose of it.
- All progress found is almost-all (second-moment, Poisson-type or short-interval prime estimates). It does not control the exceptional set, so it gives no uniform f(n)→∞ for every large n.
- The AI-agent PR swarms (lefttosolve2, vibemathing) have produced no accepted full proof.

## tractability
1

## attack
The most concrete line is to restrict to structured n that give a composite m with p(m) large, such as m=q·r with both primes ≥ about √n, or m near a square s² with s prime, and then show every n lies near such a family. For all n this needs primes (or P2 numbers) in short intervals of length about n^{1/2} with specific residue and factor conditions. That is a parity-sensitive requirement, because it forces simultaneous control of primes in an interval of length n^{1/2} for all n, not almost all. The exceptional set, which has the form n=p+1 for #385, is the obstacle. Beating it needs an unconditional pointwise result for P2/rough numbers in short intervals, or a new parity-breaking input. An unconditional all-n solution is unlikely, and a conditional one (for example assuming a strong short-interval prime hypothesis) is the more realistic target.
