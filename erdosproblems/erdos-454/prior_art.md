# Prior art for Erdős Problem 454

## verdict
open

## evidence
- The statement asks for limsup (f(n) - 2p_n) = infinity. formal-conjectures 454.lean marks the main theorem erdos_454 as `research open`, with proof `sorry`. Only the variant two_le_limsup (limsup >= 2, Pomerance 1979 [Po79]) is marked solved.
- Every 'solved' lead in status.json (ledger/Palomar PALOMAR-2026-12-04-000087, lefttosolve, formal-conjectures PR 8844, the merged open-math-agents PRs) is for the variant two_le_limsup, meaning limsup >= 2. The Palomar API entry describes it as a lower bound that does not resolve #454.
- open-math-agents PR 331504 ('Shorter proofs for Erdős 454 and 1088') says these shorten existing results and 'do not solve either open main conjecture'.
- The closed Justin Sun Prize issue 316 and PR 315 are titled 'Pomerance's bound limsup >= 2', so they are also the variant.
- A web search for the problem and the mathematics found no paper, claim or preprint showing the limsup is infinite. The erdosproblems.com history page appeared in search results but I did not open it, per the rules; the search snippet says the problem is open with Pomerance's >= 2 as the best result.
- The open PRs Erdos454.erdos_454.R2, R2.H1, R1.H2.R1 and R1.H2.R1.H1 are auto-generated reduction/sub-problem Lean files from the lefttosolve pipeline. I could not read their statements.

## not checked
- Statements inside the open lefttosolve PR files R2, R2.H1, R1.H2.R1 and R1.H2.R1.H1. The PR pages show only file names.
- The vibemathing GitHub repo for #454 (candidate research). I did not open it, so I don't know whether it claims a full proof.
- Pomerance's original paper [Po79] and its exact method. I did not read it.
- The erdosproblems.com page and its forum, excluded by the rules.
- Targeted arXiv listing searches for the last few weeks. Only general web searches were run.
- Whether Erdős–Pomerance or follow-up work (e.g. on the prime number graph or convexity of p_n) gives limsup > 2 or growth. I found none, but the search was shallow.

## known results
- Pomerance 1979 [Po79]: limsup (f(n) - 2p_n) >= 2. This is the best known bound and is Lean-formalized several times (Palomar, formal-conjectures PR 8844).
- Trivial context: f(n) <= p_{n+1}+p_{n-1}, so f(n) - 2p_n is at most the larger gap, and the quantity is unbounded above only if suitable n exist. The limsup is therefore at most the limsup of the prime gaps, which is infinite.
- Related: Erdős Problem 454 sits with the prime number graph / convexity questions studied by Pomerance and Solé ('Lines in the prime number graph', arXiv 2605.22752). That paper does not address this problem.

## failed approaches
- I found no documented failed attempts. The natural approach is to pick n with p_n a local 'low point' of the prime-index graph, so every symmetric pair p_{n-i}, p_{n+i} lies above the midpoint. Pomerance's argument reaches only a constant (2), probably because the constraint must hold for all i up to n, including i of size about n where only the global growth of p_k matters.
- Blocking issue: for large i the sum p_{n+i}+p_{n-i} is controlled by the second difference of p_k, about i^2 / (n log n)·(1/…) from the PNT. Proving it exceeds 2p_n + K needs the second-order structure of the primes (primes in short intervals with error terms) at every scale at once. Small i needs local gap information, which is a Maier-type fluctuation problem.

## tractability
2

## attack
1) Probabilistic/sieve construction. Find n where p_{n+1}-p_n is large and p_n - p_{n-1} is small (or both are large), then force the condition at all scales. Small i comes from the gap sequence near n. Medium i uses a Maier-matrix/Erdős–Rankin style construction to prescribe long runs of gaps. Large i uses PNT with error terms, since p_k is strictly concave-looking in the wrong direction: the sum p_{n+i}+p_{n-i}-2p_n is about -i^2 times a second-derivative term, which is negative on the smooth model. So the real difficulty is that smooth theory gives f(n) < 2p_n. You must find n where the primes fluctuate upward, and the obstacle is making this happen for all i simultaneously. Check the sign of the smooth term first. This could show that Pomerance's >= 2 is already near the truth in the smooth regime and that the problem needs irregularity.\n2) Computational search. Compute f(n) - 2p_n for n up to about 10^8 to 10^9 (about 10^10 primes via a segmented sieve) and look at record values. Record growth would suggest the truth and the structure of extremal n (probably after large gaps). Use the extremal n as templates for a Rankin-type construction. The cost is O(n) per n, but only the few i that realise the minimum matter, so test candidate n with a large gap first.\n3) Unconventional: treat n as a continuous parameter in a second-moment or Baire-category argument. Show the set of n with f(n)-2p_n < K has density below 1 for every K using the Bombieri–Vinogradov / Maier irregularity of gaps. Alternatively, test the probabilistic Cramér model: if in the random model almost surely limsup = infinity, formalize it and port it using a Granville-type model with only provable inputs."]
