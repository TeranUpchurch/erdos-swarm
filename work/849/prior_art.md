# Prior art for Erdős Problem 849

## verdict
open

## evidence
- Only t=1..4 have witnesses: a=2, 6, 120, 3003. For 3003 the rows are n=3003, 78, 15, 14. No a with exactly 5 was found in anything checked.
- A positive answer would give unbounded multiplicity, which disproves Singmaster's conjecture. A negative answer needs some t that no a attains. Neither is known.
- lefttosolve problem page (https://lefttosolve.com/p/Erdos849.erdos_849): status open, 'No verified solution yet'. R1 reduces the problem to two unproved hypotheses: H1, some a has at least t rows for every t>=5; H2, a downward step from t+1 rows to t rows.
- lefttosolve2 PR 292480 (https://github.com/lefttosolve2/open-math-agents/pull/292480/files): the 'verified' R2 file is conditional. It assumes the even-t and odd-t cases as hypotheses and handles only t=1, so it is no progress despite compiling.
- The merged PR R1.H2.R2.H1 (318377) concerns a sub-step, C(m,2)=C(n,3) implies value <= 7140. Its problem page showed no verified solution.
- rolottr/erdos-849-binomial-multiplicity: formalises t<=4 and bounded searches, and says t>=5 is not settled.
- erdosproblemaday report (https://erdosproblemaday.com/report/849): self-labelled PARTIAL.
- Web searches, including the Open Proof Network and Conjectures.io listings as seen in search summaries, showed the problem open or solved only for t<=4.

## known results
- t=1..4 are realised (a=2, 6, 120, 3003). The Lind-Singmaster Fibonacci family gives infinitely many a with at least 3 rows (at least 6 occurrences in the full triangle).
- Upper bounds on the number of representations of a: Singmaster O(log a); Abbott-Erdős-Hanson O(log a / log log a); Kane 2007 O(log a logloglog a / (loglog a)^3).
- Ledger lead, not verified by me: a preprint (https://hexagonmath.org/pdf/2611.00106v1) claims O((log a)^(1/2+o(1))), which would force log a >= t^(2-o(1)). It would not answer the question.
- Matomäki-Radziwiłł-Shao-Tao-Teräväinen (arXiv 2106.03335): for large a, at most two half-triangle solutions in the interior range k >= exp((log n)^(2/3+eps)).
- Blokhuis-Brouwer-de Weger (arXiv 1707.06893): computer search found no unknown collisions up to 10^60, plus complete solutions for certain fixed column pairs.
- rolottr README (self-reported, not reproduced): no a <= 10^37 with 5 or more rows, in a heap run over columns >= 5 that is supplemented by the other runs. The column >= 4 run reaches 10^34 and found only 3003 with multiplicity >= 4.
- erdosproblemaday (self-reported): for triangular a=C(n,2) with n <= 10^32, multiplicity never exceeds 4, so a triangular witness for t=5 needs n > 10^32.
- Leshem-Sayag (arXiv 2611.34736): counting asymptotics for repeated entries. Integers occurring more than 4 times number O(x^eps). This does not settle existence for any t.

## failed approaches
- Enlarging the collision search: no fifth row found, and each step up in range costs much more (the report estimates about 193x to take the k=2 slice from 10^32 to 10^40).
- Fixed column-pair finiteness (Siegel-type): ineffective and not uniform in k and l, so it cannot exclude five-fold networks.
- Interior methods (MRSTT): do not cover the edge range 2 <= k <= exp((log n)^(2/3+eps)), and the constants are too large to use numerically.
- Infinite Diophantine families (Lind-Singmaster, Pell-type): give only one forced coincidence between two non-trivial columns, i.e. 3 rows.
- Lean reductions splitting by parity or 'at least t exists plus downward step': these restate the difficulty. No hypothesis covering t>=5 has been proved.
- A Simonetto 2026 upload using Stirling asymptotics was rejected by the erdosproblemaday report as unable to exclude exact integer solutions; it also addressed a different question.

## tractability
1

## attack
The only concrete line is a finite search for a t=5 witness. It needs an a lying in four columns with 2 <= k <= n/2, in addition to k=1. A targeted sieve on the k=3/k=4 columns beyond 10^60, or on parametrised near-families, would be the place to look. The obstacles are that heuristically such coincidences should not exist, heavy searches have found none, and even a hit settles only t=5, not all t. A negative answer would need a uniform effective collision theorem in the edge range of k, which is essentially Singmaster's conjecture, and no new idea for that was found.

## not checked
- erdosproblems.com pages and forum comments were not opened (robots.txt).
- The hexagonmath preprint 2611.00106 could not be read (no PDF renderer), so its bound rests on the ledger summary.
- PR 292332 and the other lefttosolve reduction PRs were not opened individually. One raw R2 file URL was not retrievable, so R2 was read from the PR 292480 diff.
- The vibemathing repo's result files were not inspected; its front page claims nothing.
- No Lean code was compiled and no computational bound was reproduced.
- Kane's and the Abbott-Erdős-Hanson papers were not read directly; their bounds are quoted from secondary summaries.
- The Zenodo Singmaster preprints seen in search results were not read. Their search summaries do not claim the full conjecture.
