# Prior art for Erdős Problem 112

## verdict
open

## evidence
- The statement asks to determine k(n,m) for all n, m. No source I read claims this.
- Erdős Ledger page for 112 says 'The full question remains open' and marks no entry as full. Its entries are finite values or bounds, conditional k(n,3) bounds, restricted-symmetry results, and a Lean check of the old Erdős–Rado upper bound.
- The plasma-ai claim (Muhamadiev) is only k(3,4)=21. It is unreviewed, the page reports 273 cases never run, and it says the problem remains open.
- The formal-conjectures 'solved' flags are on variants named for known bounds (Erdős–Rado, Larson–Mitchell, Ramsey comparisons), judging by the lead titles and the titles of PR 10677 and the review issues. I did not read the Lean file.
- Growth rate (my combination of published results, not a source's claim): R(n,m) ≤ k(n,m), Bradač (arXiv:2605.28793) gives R(m,n) ≥ Ω(n^{m-1}/(log n)^{2m-4}) for fixed m≥3, and Ihringer–Rajendraprasad–Weinert give upper bounds of order n^{m-1}/(log n)^{m-2} (as summarized by erdosproblemaday). So k(n,m)=n^{m-1+o(1)} for fixed m≥3. This determines neither exact values nor the regime where m grows.
- k(2,m) is the Erdős–Moser transitive subtournament problem, whose exponential growth constant I know of no resolution for. A full determination of k(n,m) would have to include it.

## not checked
- Blake Anderson's X post (doubling the lower-bound constant for k(n,3)) was not opened.
- The Zenodo records, GitHub repositories, Palomar entries, lefttosolve2 pull requests and Shmalo's DOI were not opened individually. I relied on the ledger's and status.json's summaries, which concern partial or finite results.
- The Bradač paper was checked only through its arXiv abstract page. I did not check its proof or its peer-review status.
- The upper bound for m≥4 was not read in the Ihringer–Rajendraprasad–Weinert theorem itself. The abstract summary confirms only that asymptotic upper bounds are given for n≥3.
- The formal-conjectures 112.lean file was not read.
- erdosproblems.com and its forum were not opened, as instructed.
- I ran no targeted search for unpublished work from the last few weeks beyond the ledger entries and the searches on asymptotics and k(2,m).

## known results
- R(n,m) ≤ k(n,m) ≤ R(n,m,m) (Hunter, as recorded in Bloom's collection).
- General Erdős–Rado upper bound: k(n,m) ≤ (2^(m-1)(n-1)^m + n-2)/(2n-3).
- Larson–Mitchell: k(n,3) ≤ n². Ihringer–Rajendraprasad–Weinert: k(n,3) ≤ n²-n+3, and k(n,3)=Θ(n²/log n).
- Fixed m≥3: k(n,m)=n^{m-1+o(1)}, from the IRW upper bound with Bradač's 2026 Ramsey lower bound (my deduction).
- Small values: k(2,3)=4, k(3,3)=9 (Bermond), k(4,3)=15, k(5,3)=23. k(3,4)=21 is claimed with computer certificates (Kirtchakov, Muhamadiev), not peer reviewed.
- Claimed or partly checked: 30 ≤ k(6,3) ≤ 31; k(7,3)≥39; k(8,3)≥47; k(6,4)≥78; k(3,6)≥73; k(4,5)≥78.
- Claimed, conditional or unreviewed: k(n,3) ≤ n²-n+2 (Shmalo); k(n,3) ≤ n²-n+1 for n≥6 assuming finite computer statements (Orden).

## failed approaches
- Cyclic Cayley constructions for k(3,4): valid at order 20, none at orders 21–24 (erdosproblemaday report). This does not rule out non-cyclic graphs.
- Direct SAT at 21 vertices did not terminate; a case split was needed.
- Muhamadiev's case split left 273 of 640 cases unrun.
- Bounded local repair of near-witnesses found nothing.
- An earlier integer-programming claim of k(3,4) ≤ 24 came with no certificate and was withdrawn.

## tractability
1

## attack
Determining k(n,m) in full is not a realistic target: it contains the Erdős–Moser problem (n=2), and for fixed m it is tied to off-diagonal Ramsey asymptotics. The most concrete sub-target is the logarithmic factor for m≥4, between n^{m-1}/(log n)^{2m-4} and n^{m-1}/(log n)^{m-2}. One line would be to adapt Bradač's construction, or the follow-up preprints on the logarithmic exponent, to build oriented graphs directly. The obstacle is that orienting a Ramsey graph only gives k ≥ R, so any gain beyond the Ramsey bound needs an orientation that destroys transitive tournaments inside large cliques. For m=3 the order is already known and only the constant remains. Either way this would be a partial result, not a solution of Problem 112. Finite cases are already crowded with recent computer work.
