# Prior art for Erdős Problem 663

## verdict
open

## evidence
- The fixed-k question is not settled by any lead. The Ledger report of 2026-12-19 (Martini) and the rolottr/erdos-663-growing-k README both state that the fixed-k problem stays open.
- The Martini disproof covers only the growing-k variant. Its k(n) = max(2, floor(30 log n / log log n)) is o(log n) but grows with n. The proof uses a CRT residue set plus pigeonhole, and the README says the companion note refines the bound to 5 log n. It does not touch fixed k. formal-conjectures merged PR 10878, which marks only the growing_k variant as disproved.
- The erdosproblemaday report (Patrick White with Claude) gives a status of PARTIAL. It records the elementary bound q(n,k) <= (1+o(1)) k log n. For k=2 it reports that the first n with q(n,2) > 199 is a 62-digit number, where q = 211. The ratio q/log n is 1.50, 1.40, 1.35 at y = 97, 151, 199. The report notes that three values show no trend. Its search found no later paper on fixed k.
- The lefttosolve2/open-math-agents PRs (Erdos663.R1/R2 and so on) are auto-generated Lean sub-lemma batches. I did not open them, and nothing in their titles suggests a full answer.
- A web search found no source proving or disproving fixed-k q(n,k) < (1+o(1)) log n. Related Erdős problem 457 covers q(n, log n). It is a different regime.

## not checked
- Contents of the vibemathing repo, the Palomar registry entries, and the open-math-agents Lean PRs
- Erdős's 1981 Congressus Numerantium paper and the related Erdős–Selfridge and Ecklund–Eggleton–Selfridge literature, directly
- arXiv listing search for the last few weeks, beyond one standard web search
- Whether the o(1) can be negative or must be positive for each fixed k (the two sides of the problem as stated)
- erdosproblems.com, which was not opened because of its robots.txt

## known results
- Elementary upper bound: q(n,k) <= (1+o(1)) k log n, from the prime number theorem. Taking all primes p <= y to divide the product forces n >= about e^y when k is large enough, so this is the trivial bound.
- Lower-bound examples: by CRT there are n with q(n,k) >= (1+o(1)) log n for every fixed k >= 2. The conjecture is that this is sharp, i.e. the upper bound has the same constant.
- k=2: n = 68979941211663467981891685180356798343731381481900118460455756739438 is the first n with q(n,2) > 199 (q = 211), per the unverified White/Claude report.
- Growing k: the claim q(n,k(n)) <= (1+o(1)) log n is false for k(n) = max(2, floor(30 log n / log log n)). The counterexample is registered, self-assessed and Lean-checked, and the companion note gives limsup q/log n = infinity.

## failed approaches
- Averaging and equidistribution of CRT allocation sums do not exclude one exceptionally small residue. A deterministic lower-tail anti-concentration bound is the missing step.
- Cardinality alone fails. There are about k^(pi(Q)-pi(k)) candidate allocations, but that count does not give a lower bound on the smallest positive CRT residue.
- Brute force cannot reach the asymptotic regime. The estimate at y = 1000 is about 5e14 core-hours.
- The growing-k construction (a pigeonhole on a dense residue set with 1 <= a mod p <= m) relies on k growing and gives no handle at fixed k.

## tractability
1

## attack
1) Reduce to the claim that the smallest positive n satisfying the CRT constraints is e^{(1+o(1))y}. For k=2, each prime p <= y must divide n+1 or n+2. That is a choice of one of 2 residue classes mod p for each p, so about 2^{pi(y)} candidates, which is roughly e^{y/log y * log 2} candidates in a window of size primorial e^{y}. The expected minimum is about e^{y(1 - log2/log y)}, which is e^{(1+o(1))y}. The obstacle is turning this expectation into a rigorous lower-tail bound for an arithmetic, non-random family. Try a second-moment or large-sieve argument on the subset-sum structure, or a Fourier bound on the sum of fractions a_p/p. Note that the problem's direction is an upper bound on q, so the needed statement is that some allocation gives n < e^{(1+o(1))y}. Any proof needs a small CRT solution to exist, which is a covering-type or pigeonhole statement. 2) Run an exact computation for k=2 and k=3 up to y of about 230 to 260, using meet-in-the-middle on the primorial subset sum. Compare log R/y with 1 + c/log y to see which way the o(1) goes. A trend would not be a proof, but it could expose a counterexample mechanism. The obstacle is cost, which doubles about every 2 primes beyond y near 200. 3) Unconventional: transfer the Martini growing-k pigeonhole to fixed k with lattice methods. View the residues (n mod p) as points in a lattice, and use Minkowski or LLL to find a short vector, which means a small n. This is a lattice analogue of the small-solution problem for simultaneous congruences. The obstacle is that the number of constraints (pi(y)) is vastly larger than the lattice dimension that LLL can handle, and the covering radius of the primorial lattice is unknown."]
