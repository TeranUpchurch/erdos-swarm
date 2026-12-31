# Prior art for Erdős Problem 1113

## verdict
open

## evidence
- Formal-conjectures (raw 1113.lean) lists erdos_1113 as `research open`; only 'infinitely_many_sierpinski' (Sierpinski 1960) is solved. The FFK variant is also open.
- Ledger report (Patrick White and Claude, 2026-07-28) is only a bound: for m=734110615000775^4, any prime cover has at least 686 primes, and one covering prime is at least 37684382224. This is not a proof that no cover exists.
- A search result summarizing Izotov 1995 and Filaseta–Finch–Kozek (J. Number Theory 128 (2008) 1916–1940) says that m=734110615000775^4 is Sierpinski and that its lack of a covering set is only 'suggested', not proved. I did not read the paper's text. FFK's revised conjecture is that every Sierpinski number is a perfect power or has a finite cover.
- Erdős–Graham conjectured that such numbers exist. A negative answer would imply infinitely many Fermat primes, so that direction is itself hard.
- The lefttosolve2/open-math-agents PRs on the FFK variants are automated Lean reduction batches. I did not open them and found no claimed full resolution. The vibemathing repo is an unopened candidate-research stub.

## not checked
- Full text of the FFK 2008 paper and Izotov 1995, to see exactly what is proved about m^4 and covers.
- Contents of the lefttosolve2 PRs, especially R2.H1, and the vibemathing repo.
- arXiv listings from the last few weeks, since I ran only one web search.
- The erdosproblemaday report itself, which I only saw as a status.json summary.
- Whether the Lean files in the PRs prove the full statement. Only titles were seen.

## known results
- Sierpinski (1960): there are infinitely many Sierpinski numbers, using covering systems.
- Izotov 1995 and FFK 2008: m=734110615000775^4 is Sierpinski, and heuristic or conditional arguments suggest it has no finite cover. I could not confirm whether this is unconditional.
- Ledger bound: any cover of m=734110615000775^4 has at least 686 primes and includes a prime of at least 37684382224.
- Erdős–Graham: conjectured that such numbers exist. Negative answer would imply infinitely many Fermat primes.

## failed approaches
- A negative resolution (every Sierpinski number has a finite cover) would need infinitely many Fermat primes, which is out of reach.
- The positive direction needs proof that for a specific m, the orders of 2 modulo the possible prime divisors cannot be organized into a finite covering. For m^4 the Aurifeuillian-style factorizations 2^(4k)m^4+1 give unboundedly many new primes. Proving that every factor lies outside any finite set requires controlling primitive prime divisors, and the argument does not close.
- The PR history shows only reductions (R1/R2) and partial lemmas, not a resolution.

## tractability
2

## attack
1) Rigorous no-finite-cover proof for m=734110615000775^4 (or a variant). Write m=a^4. Then 2^k m+1 factors algebraically when k≡2 mod 4 (Aurifeuillian: 4x^4+1 = (2x^2+2x+1)(2x^2-2x+1) with x=a·2^u). Show that for any finite prime set P, some k has both factors coprime to P, or else that each factor is itself covered by only finitely many primes. The obstacle is that primes in P can have orders dividing the period, so a covering of residue classes must be ruled out. The 686 pairwise coprime terms bound suggests a Fermat-prime-free argument: show that for every finite P, a Chinese-remainder / large-sieve count leaves an uncovered k. The obstacle is that this requires the covering to fail for all P, which is the whole problem.\n2) Computational search for a counterexample to the FFK conjecture: look for a Sierpinski number that is not a perfect power and has no finite cover. This needs a proof of no cover, so it is infeasible by search. A cheaper search targets a Sierpinski number with a covering set that has no exponent-gap structure, to test the conjecture. It would at best give evidence.\n3) Unconventional: use the Fermat-prime link. Since a negative answer implies infinitely many Fermat primes, suppose only 5 Fermat primes exist (F0 to F4). Then for any m, the orders of 2 modulo primes in any cover are restricted, and a cover of the form 'primes whose order of 2 divides 2^j' is limited to the finite Fermat factors plus the primes dividing 2^(2^n)+1 for larger n. Conditionally on the finite-Fermat hypothesis, one could try to prove that a Sierpinski number with a cover must be of a restricted shape, and then identify one outside that shape. That would give a conditional proof only. Obstacle: it is conditional, and the statement is unconditional."]
