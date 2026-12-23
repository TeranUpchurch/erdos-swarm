# Prior art for Erdős Problem 155

## verdict
open

## evidence
- None of the leads I read claims the full statement. The Zenodo record 24718802 (AI-written, Dec 2026) says the full problem remains open, even for finiteness of failures at k=3 or 4. https://zenodo.org/records/24718802
- The Zenodo k=3 note says it 'does not settle the eventual inequality even for k=3'. https://zenodo.org/records/24704619
- lefttosolve2 PR 289396: the file I read, reductions/Erdos155.erdos_155.R1.H2.R2.lean, is a conditional reduction. It takes k=2 and the dyadic shifts k=2^m as hypotheses. https://github.com/lefttosolve2/open-math-agents/pull/289396
- Foundation-0/math0 PR 184 claims only k≤2 and endpoint-window bounds, and says four of its five problems, including this one, remain open. https://github.com/Foundation-0/math0/pull/184
- The itsfinidi repo (self-reported) states that #155 remains open. https://github.com/itsfinidi/erdos-155-sidon-increments
- solved-conjectures issue 1186 disclaims any solution and says its author is pausing work on it. https://github.com/1337isnot1337/solved-conjectures/issues/1186
- google-deepmind/formal-conjectures PR 11023, merged 2026-12-23, adds the square-root variant and says both questions remain open. https://github.com/google-deepmind/formal-conjectures/pull/11023
- Web searches for equivalent wordings (Sidon increments, gaps between consecutive optimal Golomb ruler lengths) found no proof or disproof.

## not checked
- erdosproblems.com page and forum comments (excluded by robots rules).
- The other open lefttosolve2 batch PRs (289313, 308016, 270341, 277120) and the merged or closed per-node PRs. I read only the one reduction file from 289396, so I infer the others are also partial.
- No Lean proof was compiled or audited, and no computation was re-run.
- Contents of the result-library and research folders in vibemathing/problem-um-ep-155; the landing page shows no results.
- The original Erdős–Sárközy–Sós paper, and MathSciNet or zbMATH citation chains.
- The Zenodo k=3 note mentions an unnamed mirror that labels the problem 'SOLVED' without a source. I did not identify or check it.
- Carter–O'Bryant–Tao (arXiv:2610.36207): I read only a summary of the abstract. It bounds diameters and element distribution, and I saw nothing about consecutive increments.

## known results
- Reformulation: let L(m) be the optimal length of an m-mark Golomb ruler. The statement holds for every k exactly when L(m+1)−L(m) → ∞. This is elementary and also stated in the itsfinidi repo and issue 1186.
- k=1 and k=2 hold for all N≥1 by deleting the endpoint next to the larger of the two distinct end gaps (claimed by Yi Yu, math0 and others; elementary).
- k=3 is the first open case. It amounts to showing L(m+1)−L(m)≥3 for all large m.
- Claimed, not peer reviewed: for k=3 and N≥64, failures are at least 12 apart. For k=3 or 4 and N≥64, runs of consecutive failures have length at most k−2 (Yi Yu, Zenodo, AI-generated).
- Claimed: F(N+k)−F(N)≤2 for 3≤k≤7, a general upper bound of order √(k/2), and a density-one statement for k=o(√N) (itsfinidi repo, self-reported).
- Computed data: the Zenodo note reports no failure of k=3 for 64≤N≤584, using Golomb ruler data through 28 marks.
- Carter–O'Bryant–Tao 2026: a k-mark Sidon set has diameter at least about k²−1.89k^{3/2}. This does not control individual increments.

## failed approaches
- Endpoint deletion alone: math0 PR 184 claims every endpoint-only argument stops at k=2.
- Deletion-and-translation: math0 cites a 13-mark ruler at N=112 where the method fails.
- Gap-shortening, circular cut-and-unwrap and two-piece recoupling moves (issue 1186): the author reports these do not rule out even k=3. A 6-mark optimum of length 17 cannot reach either 5-mark optimum of length 11 by any two-piece move.
- Parity and hand case analysis (Yi Yu): gives isolation of k=3 failures but not finiteness, and no pointwise increment bound better than 2.
- Dyadic and monotonicity reductions (lefttosolve2): these only move the difficulty to k=2 and k=2^m, which the file takes as hypotheses.

## tractability
1

## attack
Target k=3 only: show that, for large m, no optimal (m+2)-mark ruler has length at most L(m+1)+2. One route is to take such a near-extremal ruler and use the equidistribution and largest-gap results for dense Sidon sets (Carter–O'Bryant–Tao) to find a modification with more than one mark that saves at least 3 in length while keeping the Sidon property. The obstacle is that those results control averages at scale about m^{3/2} in the diameter, while the problem needs an exact saving of a bounded number of units between consecutive optima. Local moves (endpoint deletion, cutting, two-piece recoupling) are reported to fail, and nothing is known about the structure of exactly optimal rulers. I know of no specific idea that bridges this.
