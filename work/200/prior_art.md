# Prior art for Erdős Problem 200

## verdict
open

## evidence
- formal-conjectures 200.lean (fetched): main statement erdos_200 (longest prime AP in [1,N] is o(log N)) is tagged 'research open'. Only variants.upper (length <= (1+o(1)) log N, 'follows from PNT') is tagged solved. This is why the 'solved' leads from lefttosolve and formal-conjectures PR #9588 appear: they concern the weaker upper variant, not the o(log N) statement.
- Zenodo 25132885 (Agustin): finite computation on integers up to 10^13 with no proper prime divisor <= 2000. It finds eleven 30-term APs, one extends to 31, none to 32. The page says it does 'not address Erdős Problem 200, which remains open' and claims no record for primes.
- Zenodo 25133131 (Agustin): preprint on the distribution of a truncated Selberg sieve denominator for prime progressions of length k ~ log N. It proves distributional and moment results about the sieve denominator. It does not claim to bound the max length of prime APs or solve #200. I read only the abstract page, not the PDF.
- The lefttosolve2/open-math-agents PRs (R1, R2, R2.H1, 'reduction: Erdos200.erdos_200.R2', batches) are automated agent submissions. I could read only PR 114699's page, which shows a commit labelled 'reduction' and no diff. Nothing there shows a full proof, and no PR is tied to a claim of resolving the main statement.
- The vibemathing repo has only a candidate harness. It lists no result, evidence or solution.
- Searches (standard and extended) for 2026 arXiv work on o(log N) bounds for prime APs found nothing relevant. Hits were unrelated: Runbo Li on Harman's sieve, bounded gaps with H1<=176, and others.

## not checked
- The Zenodo PDFs themselves. Only the record abstract pages were read.
- The diffs of the lefttosolve2/open-math-agents PRs. My fetch of one raw diff was stopped by a safety classifier and I did not retry it. The Lean content of PRs 114699, 181211, 242732, 337514 and others is unread. The two closest to a full answer are the R2.H1 PRs.
- PR #9588 in formal-conjectures, which links a 'verified Lean proof' of the upper variant. By the file's own description this is the PNT upper bound, but I did not open it.
- The datacite source, which failed on timeout. I did not retry it.
- Erdős-Graham 1980 and other primary literature. No full-text search of arXiv listings beyond the web-search tool.
- The vibemathing repo's research and result-library folders.

## known results
- Green-Tao (2008): primes contain arbitrarily long APs.
- Trivial/PNT upper bound: a prime AP of length k in [1,N] has length at most (1+o(1)) log N (formal-conjectures, 'variants.upper'). This is solved.
- A prime AP of length k that does not start at a prime <= k has common difference divisible by the primorial of k, which is roughly e^{(1+o(1))k}. This is the standard source of the log N barrier.
- Longest known explicit prime AP has length 27, with difference 23#, from search results, not verified against a primary source.
- Computational: Agustin's sieved-integer APs of length 30 to 31 are not primes.

## failed approaches
- No documented failed approaches were found. The sieve-denominator study (Zenodo 25133131) suggests the Selberg sieve upper bound for APs of length ~log N is typically off by an exponential factor in k. That is my interpretation of the abstract, not a stated result.
- The primorial argument gives k <= (1+o(1)) log N. Improving it needs a power-saving upper-bound sieve for k-tuples with k ~ c log N, which current sieves do not give.

## tractability
1

## attack
The most concrete line is the Selberg or Brun sieve upper bound for the number of k-term prime APs with k = c log N, combined with the primorial constraint on the difference d. One would show the sum over d <= N/k of the sieve bound is below 1 for every c > 0, which gives k = o(log N). The obstacle is that sieve dimension k ~ log N is far outside the range where sieve upper bounds are sharp, and the singular series can be exponentially large for the d that matter. The Agustin preprint on the truncated Selberg denominator studies exactly this quantity, but it does not close the gap. Expect a real barrier. A construction that beats o(log N), which would settle the question negatively, would need unconditional control of prime k-tuples at length ~log N and looks equally far off.
