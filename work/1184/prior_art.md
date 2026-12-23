# Prior art for Erdős Problem 1184

## verdict
open

## evidence
- The exact statement (all fixed α>1) is still open. The formal-conjectures file marks erdos_1184 'research open'. Only the weaker variants (lower and upper bounds) are marked solved.
- Younis, arXiv:2409.05761, proves smooth-number asymptotics in short intervals [x, x+x^θ] for θ>17/30 unconditionally and for θ>1/2 under RH. With interval length and smoothness bound both k, this gives the claim for 1<α<30/17 unconditionally and 1<α<2 under RH. That is a partial result only. The ledger lead and the victormunoz/erdos-1184 repo both say so.
- The victormunoz/erdos-1184 repo explicitly says it is not a full answer. It lists 30/17≤α<2 (unconditional) and α≥2 as open, and says α≥2 lies beyond zero-density methods even under RH.
- The lefttosolve and github_prs leads are Lean proofs and batches of the variants upper and lower, which are the trivial or Erdős-outline bounds. None is a proof of the asymptotic. The PR titled 'Add the solved range 1<α<2 as a variant' (formal-conjectures #8677) is still open, which suggests the 1<α<2 range is treated as a variant and not as the whole problem.
- My web search found no paper or claim that proves the full asymptotic for all α>1.

## not checked
- I did not read the Lean PR contents (open-math-agents #302093, #244027 and others, formal-conjectures #9601), so I can't rule out a claimed full proof there. Their titles refer only to variants.
- I did not check Guth–Maynard's zero-density improvement in detail, or whether it extends Younis's range beyond 30/17.
- I did not search for recent arXiv papers on smooth numbers in intervals of length about y (Friedlander–Granville, Harman, Matomäki, Balog type results) for the θ≤1/2 regime.
- I did not read the Ramachandra–Shorey–Tijdeman source for the large-n regime.
- I did not read the arXiv paper in full. I only saw its abstract summary.
- I did not open erdosproblems.com, as instructed.

## known results
- Younis 2024 (arXiv:2409.05761): short-interval smooth asymptotics, giving the claim for 1<α<30/17 unconditionally and 1<α<2 under RH.
- Ramachandra–Shorey–Tijdeman: f(n,k) ≥ k − π(k) for n > exp(c(log k)^2).
- Erdős: for n > k^α − k, f(n,k) > k(1 − 1/α + ε). For n ≤ k^α − k, f(n,k) < k(α−1) + k/log k (trivial for α>2).
- Erdős considered the asymptotic f = (1−ρ(α)+o(1))k 'certain'.

## failed approaches
- Zero-density and Perron-contour methods stop at θ=1/α>17/30 unconditionally. Even RH only reaches θ>1/2, i.e. α<2.
- Sieve-only bounds give the 1−1/α-type constants, not ρ(α).

## tractability
2

## attack
1) Push the unconditional range. Feed the Guth–Maynard large-values or zero-density improvement into Younis's Perron argument and check whether 30/17 moves toward 2. The obstacle is that the smoothness parameter y=k=x^{1/α} is a small power of x, so the saddle-point analysis needs strong zeta bounds on the relevant vertical lines. 2) For α≥2 (interval length ≤ x^{1/2}), use the Matomäki–Radziwiłł / Harman-style approach, which handles smooth numbers in intervals of length x^ε via multiplicative-function averages and type I/II sieve information. Almost-all-n results are more plausible than every n, and the problem states a limit for every sequence n(k), so the 'for all n' version is the hard part. The obstacle is that a lower bound of the right size for every n probably needs more than the almost-all results. Also note a possible failure for α>2, where the claim is for ALL n=k^{α+o(1)} and n lies in a thin range of a sparse sequence, so a counterexample may be constructible by CRT: choose n so that n+1..n+k are all divisible by many small primes' high powers, making more of them k-smooth. The obstacle is that CRT-forced smoothness needs n huge, about exp(k). That is not k^α, so this is probably dead. 3) Unconventional: for α≥2, test numerically whether the proportion of k-smooth values in [n,n+k] fluctuates around ρ(α). Run exact sieves for k up to about 10^6 with n≈k^2.5, and look for outlier n from structured families, for example n+i near a k-smooth polynomial value or a highly composite template. This is cheap, and it could show whether the 'for all n' claim is plausible or whether a lower-order deviation survives. Overall this is a hard analytic problem with a partial-range frontier, so no easy win."]
