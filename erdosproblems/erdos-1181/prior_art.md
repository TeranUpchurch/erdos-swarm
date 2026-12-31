# Prior art for Erdős Problem 1181

## verdict
open

## evidence
- Zenodo 25108304 (Yi Yu, 2026-12-11): exceptional set A_a={n: Q(n)>=a(log n)^2} has N^{o(1)} elements up to N; finiteness of A_a for some a<1 is explicitly listed as open. Not a full answer.
- Zenodo 24596565 (Kiral, 2026-11-27): only O(X^{c/2+eta}) exceptions up to X; partial.
- formal-conjectures PR 8901: records q(n,log n) <= (1+o(1))(log n)^2 as the known bound and says the (1-eps) improvement is still the open question (moved from #457 to #1181 in March 2026).
- formal-conjectures PR 9322 (merged) only formalises the statement; Lean/primorial PRs (Justin Sun prize 653, lefttosolve) are closed or only auxiliary lemmas, not a proof.

## not checked
- Full PDFs of the Yu and Kiral Zenodo preprints (only the abstract/metadata of Yu's was seen; Kiral's not opened)
- arXiv 2606.19863 and 2604.15042 (appeared in search; not opened, URL fetch failed)
- erdosproblems.com (excluded by rules)
- Any very recent (December 2026) arXiv postings
- Contents of the lefttosolve PRs

## known results
- Trivial/PNT bound q(n,k) < (1+o(1)) k log n, so q(n,log n) <= (1+o(1))(log n)^2 (Erdős 1979).
- Yu: Q(n) ~ log n in normal order; failures of Q(n)>=a(log n)^2 number N^{o(1)}.
- Kiral: O(X^{c/2+eta}) exceptions to q<(1-c)(log n)^2 up to X.
- Related: #457 (is q(n,log n) >= (2+eps)log n infinitely often) and #663.

## failed approaches
- Signed Chinese-remainder construction route noted by Yu as failing on a density-one set of scales.
- Counting-based exceptional-set methods get only N^{o(1)} or power savings, not finiteness.

## tractability
2

## attack
Show that a failure at n forces every prime p<(1-c)(log n)^2 to divide some n+i, i<=log n. Covering log n consecutive integers by about (log n)^2/(2 log log n) primes requires a nearly perfect residue system (hit span near capacity, as in Yu). The line is to turn Yu's near-capacity structure into a contradiction via sieve or parity-type arguments, for example a Jacobsthal-type bound on covering an interval of length L by one residue class mod each prime p<(1-c)L^2. The obstacle is that the exceptional set must be shown empty, not just small. Small primes may cover many positions, so the counting must hold for every n, and no counting argument has done this.
