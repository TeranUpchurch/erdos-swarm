# Prior art for Erdős Problem 1203

## verdict
open

## evidence
- No source I read claims F(n)→∞. Every lead is partial, and each says the full problem remains open.
- Zenodo 24717465 and 24704420 (Yi Yu, AI-assisted, Dec 1 2026, unreviewed): at most X·exp(-(log X)·exp(-C·L^α/ℓ^{1/A})) integers n in any interval of length X have F(n)≤A. They also prove F(n)>1 for every n. Both say 'The full problem remains open.' 24699824 is the earlier version.
- GitHub evillalobosrequena/erdos-1203 (Lean 4): F(n)≥1 for all n, and {n: F(n)≤M} has natural density 0 for each M. F(n)→∞ is proven only conditionally, under an unproven short-window hypothesis on large prime factors.
- GitHub CharlesY47/erdos-1203-307: F(n)≥1.5840662 for n≥36707, sharp because n=36706 is an exception. README: 'Neither full open conjecture is resolved'.
- formal-conjectures 1203.lean: erdos_1203 is tagged 'research open'. Only the variant F(n)≥1-ε is marked solved. That is the easy bound, not the full problem. PR #8571 (open) says 'The divergence conjecture remains open' and notes the endpoint-vs-interval-maximum definition issue. Issue #8176 flags statement-formalization problems.
- Zenodo 25475369 (C. M. Hong, Dec 21 2026): exact minimum of the truncated F_y (primes ≤ y) and Poisson-type laws. Abstract says 'The unrestricted pointwise question of Erdős remains open.'
- arXiv 2604.15042 does not mention 1203 by name. Its Thm 1.1 gives infinitely many n with ω(n+k)≤C·log k for all k≥2, which gives F(n)≤C·loglog k along those n. This is consistent with F(n)→∞ being delicate and does not refute it. Its Conj. 5 (some k with ω(n+k)>(1-ε)log k) would imply F(n)→∞.
- The lefttosolve/GitHub 'merged' items for Erdos1203.erdos_1203.R1, R1.H1 and variants.lower_bound are sub-lemma or variant Lean files, not the main theorem. I did not open them.

## not checked
- The contents of lefttosolve PRs #326926, #90524 and #115205 (R1/R1.H1). They are probably reductions, and their statements were not read.
- The full text of arXiv 2604.15042 past character 100000.
- Zenodo 24699824 and the Hong paper's full text. I read only the abstract-level summaries.
- The erdosproblems.com page and forum, which are off-limits. Any human comments there were not seen.
- arXiv listing searches for the last few weeks beyond one extended web search. I did not look for a 'Lean-only' full proof in other repos.
- Whether the 'interval maximum' reformulation in PR #8571 changes the problem's difficulty. The actual Erdős statement may take the max over the whole interval [1,t], which differs from this endpoint version.

## known results
- F(n)≥1-o(1), and in fact F(n)>1 for all n (easy, via a primorial/Chinese remainder argument, from the interval [1,t] being the minimizer).
- F(n)≥1.584 for n≥36707 (unreviewed GitHub claim).
- Density zero for {n: F(n)≤M}, with a quantitative uniform exception bound X·exp(-(log X)·exp(-C·L^α/ℓ^{1/A})) (Yi Yu, unreviewed AI-assisted).
- Conditional F(n)→∞ under a short-window large-prime hypothesis (GitHub, Lean).
- Infinitely many n have ω(n+k)≪log k for all k (arXiv 2604.15042), so any proof must use the loglog k scale and cannot go via the classical ω ≈ log k/loglog k extremal order alone.

## failed approaches
- Density or almost-all arguments reach only exceptional sets of density 0, with no pointwise control. The blocker is a deterministic n.
- Fixed finite windows of k give only a bounded constant such as 1.584, so a growing window is needed.
- The conditional route needs control of large prime factors in very short windows, a sieve-parity or Linnik-type obstacle.
- Truncating ω to primes ≤ y gives exact minima (Hong), but removing the cutoff is the open part.

## tractability
2

## attack
Fix n and work with the window k∈[K,2K]. Use a CRT/sieve lower bound to find k with n+k divisible by many small primes. This needs the shifted-prime-product structure: choose k≡-n mod a product of primes up to y, with k≤K. Primes p≤y with ∏p≤K then give ω(n+k)≈log K/loglog K. The target is only loglog K·ω/log K→∞, so ω(n+k) must exceed C·log K/loglog K for every C. That is beyond the primorial barrier, since the primorial gives exactly the constant 1. Getting past it needs n+k to have many prime factors whose product exceeds k. Those factors must come from large primes dividing n+k (size up to n), which the argument cannot see for fixed k≪n. The obstacle is that, for fixed n, no unconditional control of large prime factors of n+k in short windows is known. The conditional route above reduces the problem to exactly this."]
