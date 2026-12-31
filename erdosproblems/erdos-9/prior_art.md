# Prior art for Erdős Problem 9

## verdict
open

## evidence
- Statement: A = odd integers >= 1 not of the form p+2^k+2^l. Question: does A have positive upper density? This is the exact question I compared the leads against.
- Zenodo 24699890 (Yi Yu, 2026-11-30, AI-generated, AI-reviewed, not human-reviewed): for B>=2 and t a large multiple of T_B, with L=2^t and M=2^L-1, there are >= c_B X/M odd multiples of M up to X with no representation, for 2^(3L/2) <= X <= 2^(BL). Hence >> X^(1-1/B) exceptions for infinitely many X. The abstract says the full density problem remains open.
- Zenodo 24702159 (Yi Yu, 2026-12-01): every interval of length >= 2^((1+delta)L) in (0,2^(BL)] has >= cH/M exceptional odd multiples of M. The paper says it does not establish positive upper density.
- Zenodo 24739275 (Yi Yu, 2026-12-02): an interval (Y,Y+H] has >> H/h exceptions in a residue class r mod h, for h an odd multiple of M with h/phi(h)<=A and H>=h*2^(delta L). Corollary: (x,x+x^eta] has >= x^(eta-eps) exceptions. The abstract says the positive-upper-density problem remains open.
- arXiv 2607.05357 (Ding, Sun, Zhao, 2026-07): N(x) >> x exp(-(4+eta) log x * logloglog x / loglog x). This improves Pan's x^(1-o(1)) bound but is still not positive density.
- Pan, arXiv 0905.3809 (Acta Arith.): N(x) >> x^(1-eps). Crocker (1971): N(x) >> loglog x. Romanoff: the representable odd numbers have positive lower density. van der Corput: the non-representable odd numbers have positive lower density. Erdős's covering-congruence progression gives infinitely many exceptions.
- Jensen Kohlmeyer's Lean repository (JENW1N/erdos9-lean-certificates) states that no resolution is claimed and the problem is open. Its July 2026 correction withdrew 2 files and repaired 7 of the 9 files that failed the rebuild.
- GitHub issue 188768 on lefttosolve2/open-math-agents: the hypothesis H2 of reduction R1 is equivalent to the parent problem, so it is not a real reduction. The vibemathing repo makes no solution claim.
- The formal-conjectures flag 'erdos_9.variants.infinite solved' refers to the weaker variant that A is infinite (Crocker). It is not the density question.

## not checked
- The erdosproblems.com page and forum thread (excluded by the rules). Search snippets only listed them and I did not read them.
- Full PDFs of the Yu Zenodo preprints. I only read abstracts and summaries, and the page LaTeX was garbled.
- The FINDINGS.md file in the Kohlmeyer repository.
- The contents of the vibemathing repo's research and result-library folders.
- Open-math-agents PRs 334249, 213977, 172487, 267899 and 276840.
- The final searches for announcements from December 2026 and for the Chen-Feng-Templier abstract were interrupted and did not run, so I did not cover the last few weeks beyond the leads above.
- Whether anyone has a reservation on, or is actively working on, the full problem.

## known results
- Crocker (1971): infinitely many exceptions, N(x) >> loglog x.
- Pan (2011): N(x) >> x^(1-eps).
- Ding-Sun-Zhao (arXiv 2607.05357, 2026): N(x) >> x exp(-(4+eta) log x logloglog x / loglog x).
- Romanoff: the representable odd numbers have positive lower density.
- van der Corput: the non-representable odd numbers have positive lower density.
- Erdős: an infinite arithmetic progression of exceptions, built from covering congruences.
- Gallagher: the density of odd numbers of the form p+2^a1+...+2^ak tends to 1 as k grows.
- Granville-Soundararajan and Chen-Feng-Templier: conditional results. I did not read these papers.
- Yu (Zenodo, Nov-Dec 2026, AI-assisted, unreviewed): lower bounds for exceptions on multiples of M=2^L-1 in short intervals, with x^(eta-eps) exceptions in (x,x+x^eta]. These do not give positive density.

## failed approaches
- Pure covering congruences: Erdős believed they fail for three-term sums. They give only a thin set of exceptions, namely an arithmetic progression. Pan and Ding-Sun-Zhao work around this with flexible, probabilistic coverings.
- The exponent loss in Ding-Sun-Zhao comes from three limits. Stewart's theorem on primes with ord_q(2)=d is available only for a limited range of d. Sum 1/q_d has to converge. The leftover uncovered pairs need Brun-Titchmarsh with modulus W < x^(1/3).
- Yu's results are restricted to multiples of M=2^L-1, so the proportion is c/M and falls as M grows. Getting a fixed positive proportion needs uniformity across many scales L.
- Exhaustive search is no use: the smallest nontrivial exceptions are large, and the good m below 2,000,000 are only 0 and 1.
- AI-pipeline reductions on GitHub (R1/H2) turned out to be equivalent to the original problem.

## tractability
2

## attack
Line 1: Combine Yu's multiples-of-M construction with the Ding-Sun-Zhao covering. The aim is exceptions at density bounded below across many scales. Take a union over several L=2^t, or choose moduli with h/phi(h) bounded, and make the pieces disjoint so the proportions add to a constant. Obstacle: each piece has proportion about 1/M, and the sum over scales must diverge or stay bounded below. This needs the sieve to hold with uniform constants. Line 2: Sharpen Ding-Sun-Zhao by removing the exponent loss, i.e. use more primes q_d, or Fermat-type factors of 2^n-1, with a better covering design. Then run a second-moment or sieve argument to show a positive proportion of a well-chosen residue class avoids p+2^a+2^b. Obstacle: it needs primes of exact order d for d in a wide range, and Sum 1/q_d must converge. Also the prime-counting error terms must stay under the main term in short ranges. Line 3 (unconventional): Search computationally for a covering system. Choose a modulus W built from 2^L-1 factors and search with SAT or ILP for residue classes such that every n in the class has all residuals n-2^a-2^b divisible by a prime from the system. The search would find a small modulus whose class has density about 1/W. Pair it with a probabilistic argument that handles the uncovered pairs for a positive proportion of translates. Obstacle: the number of (a,b) pairs grows like log^2 n, and finding a finite covering with small density cost is the Erdős-type obstruction. A positive result would settle a known hard question about upper density, so the odds are modest.
