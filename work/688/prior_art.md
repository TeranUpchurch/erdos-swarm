# Prior art for Erdős Problem 688

## verdict
open

## evidence
- Statement asks for an estimate of ε_n and whether ε_n=o(1). The leads that claim a solution only cover a variant.
- formal-conjectures 688.lean: parts.i (Θ estimate) and parts.ii (ε_n=o(1)) are both marked open. Only the variant (log log log n)/(log log n) = O(ε_n) is marked solved. That is a lower bound, which Erdős said in [Er80] p.106 is 'not difficult to prove'.
- Açıkgöz repo (erdos688-lean4-proof): lower_bound.lean proves ε_n ≫ lglglg n / lglg n. upper_bound.lean proves only limsup ε_n ≤ 1/e. Neither proves o(1) (README checked).
- erdosproblemaday report 688: PARTIAL. It proves limsup ε_n ≤ 1/e. It reduces o(1) to a uniform bound for the max gap of the product of primes in (n^α,n]. The primorial Jacobsthal bound gives only O(n^2), one power of n too weak. It computes exact L(n) for 11≤n≤70.
- Small-value repos (backlands420, f3rnandomoreno, ZeroxLeVrai) give L(n)=3 for 67≤n≤179 and covering certificates. These are finite computations and say nothing asymptotic.
- The open-math-agents PRs and the Palomar entry concern the same lglglg variant, parts.ii.R1 attempts, and batches. I did not see any merged or claimed proof of parts.ii. The details of those PRs were not read.
- A web search found no paper proving ε_n=o(1) or ε_n ≫ 1.

## not checked
- Contents of the lefttosolve2/open-math-agents PRs, especially parts.ii.R1 and parts.ii.R1.H2.R1, which could hold an attempt or claim at o(1)
- Palomar registry entry, vibemathing repo, and the notes/erdos688_analysis.md file in the Açıkgöz repo
- Erdős 1979 and 1980 papers directly
- Green's 100 Open Problems #43 and #46, read only via a secondary report
- arXiv listings from the last few weeks, apart from one general search
- erdosproblems.com, which is excluded by the rules

## known results
- Lower bound ε_n ≫ lglg-ratio: log log log n / log log n (Erdős, easy; Lean-formalized Dec 2026).
- Upper bound limsup ε_n ≤ 1/e via Mertens (Lean-formalized and in the Erdős-a-Day report).
- Exact small values: L(n)∈{2,3} for 11≤n≤179, where ε_n=log L(n)/log n.
- Erdős (1980) suggested the Erdős–Ruzsa bounded-reciprocal covering conjecture would very likely imply ε_n is bounded below by a positive constant. That would make the answer to o(1) negative.
- Filaseta–Ford–Konyagin–Pomerance–Yu (2007) on sieving by large moduli give density results only, not a covering of the full interval.

## failed approaches
- The primorial Jacobsthal bound gives gap O(n^2), one power of n short.
- Mertens-type reciprocal-sum counting yields only the 1/e bound, because it ignores overlaps between residue classes.
- The Green 43/46 line says pairwise residue-class interaction near N^0.51 is the obstacle.

## tractability
1

## attack
The lower bound and the 1/e upper bound are done. The remaining question is whether ε_n→0 or stays bounded below. Any positive lower bound would be a covering of [1,n] by one class per prime in (n^ε,n]. That needs the sum of 1/p over those primes, about log(1/ε), to cover the interval efficiently. The line to try is a large-sieve or Selberg-sieve upper bound on the size of the union of one residue class per prime in (n^α,n]. It must show that the uncovered set is nonempty, and it has to beat the O(n^2) Jacobsthal-type loss. The obstacle is that the primes near n each cover only about 1 integer in [1,n], so the sieve has almost no room to work. This is the same barrier as in the large-moduli covering problems of Filaseta–Ford–Konyagin–Pomerance–Yu, and Green's list describes it as open.
