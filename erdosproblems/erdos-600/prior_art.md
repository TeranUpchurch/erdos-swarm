# Prior art for Erdős Problem 600

## verdict
open

## evidence
- The teorth/erdosproblems database (problems.yaml) lists #600 as open, last updated 2025-08-31. It is marked formalized (statement), with OEIS A400028 'possible'.
- juanfran/erdos-600-triangle-thresholds says both limits remain open. It claims partial results only, not human-verified: https://github.com/juanfran/erdos-600-triangle-thresholds
- Foundation-0/math0 PR 186 (merged 2026-12-19) gives conditional Lean results on an unbounded gap along a subsequence. It says the full statement and the ratio question remain open: https://github.com/Foundation-0/math0/pull/186
- The Palomar, formal-conjectures and crx-erdos-600 leads concern only the Ruzsa-Szemerédi bound e(n,r)=o(n^2), which answers neither question.
- Albayrak's Zenodo records give finite values only (e(19,10)=129; e(n,2)=3T(n)+1 for n=3..14). They cannot settle an asymptotic question.
- lefttosolve2 PR 157171 (parts.ii.R2, merged) describes itself as a 'reduction', not a proof of part ii. PR 327229 was rejected as not compiling and closed; it was only a proof-shortening attempt.
- The vibemathing repo is a scaffold with no claimed results.
- A web-search summary claimed Keevash and Sudakov solved #600 with threshold floor(n^2/4). This is wrong for this statement, since e(n,r)=o(n^2) for fixed r, and should be disregarded.

## not checked
- erdosproblems.com, including its comment thread (excluded by rule).
- arXiv API: it timed out in the automated check and returned HTTP 429 on my retry. I relied on web search for arXiv coverage, so very recent listings may be missed.
- DataCite: retried successfully, but I read only the first 100,000 characters of the response.
- Most lefttosolve2 PRs (parts.i.*, the other parts.ii.* and the batch PRs): their Lean theorem statements and reduction targets were not read. Only 157171 and 327229 were opened, and neither page showed the statements.
- The proofs in the juanfran repo and the Lean files in math0 were not verified or built.
- The TheJustinSunPrize PR and max-otc repo were not opened; their titles say they cover only the upper bound.
- The original Erdős and Erdős-Rothschild sources for the exact historical wording.

## known results
- Ruzsa-Szemerédi / triangle removal: e(n,r)=o(n^2) for each fixed r.
- Behrend-type constructions give the lower bound n^2 exp(-O(sqrt(log n))) for r>=2. Also e(n,2)-1 is 3 times the (6,3)-type maximum number of triangles with each edge in exactly one triangle.
- Claimed, unreviewed (juanfran): for fixed r>=2, e(j,r+1)-e(j,r) >= n^2 exp(-O_r(sqrt(log n))) on long intervals of orders whose centres have divergent reciprocal sum. This gives limsup = infinity, not the limit over all n.
- Claimed, unreviewed (juanfran): e(n,r+1)/e(n,r)=1+O(log r / r) uniformly in n. This is useful as r grows but says nothing about the limit for fixed r.
- Conditional Lean (math0): unbounded gap along a subsequence, assuming external superlinear and subquadratic estimates. The gap tends to infinity along extremal families with Delta - ((r+1)/2)*delta -> infinity.
- Fox-Loh and related Erdős-Rothschild work concerns dense graphs (cn^2 edges) and book size. It does not address consecutive thresholds.

## failed approaches
- Adding single edges to an extremal graph: math0 gives regular graphs B_{r,k} where this cannot work. Its own reviewer considered the README's wording of this stronger than what was shown.
- Vertex cloning and degree-difference arguments: these work when degrees are very unequal and stall on near-regular extremal graphs (math0).
- Passing from a codegree-r graph to a subgraph with codegree r-1: juanfran claims some graphs of the right order need a c(log log r)/r fraction of edges deleted. This blocks cheap extraction for the ratio but does not separate the extremal functions.
- Getting the gap on all n from density-increment or blow-up inequalities: this yields only intervals or subsequences (juanfran; math0 describes a density-peak/regularity wall).

## tractability
2

## attack
Write F_s(n) for the maximum number of edges when every edge is in between 1 and s triangles, so e(n,r)=F_{r-1}(n)+1. These are untested suggestions.

1. **Gap for every n, by surgery on near-regular extremisers (most promising).** Cloning a vertex v of an F_{r-1} extremal graph keeps all codegrees at most r. It therefore gives F_r(n+1) >= F_{r-1}(n)+deg(v). Clone many vertices whose link edges are disjoint, and pay for them by deleting a clustered set whose internal edges are counted only once. Alternatively, merge or splice sparse gadgets so that only a few edges rise to codegree r.
   - Obstacle: deleting vertices strips other edges of their only triangle. For r=2, a naive one-in, one-out swap in a regular graph loses about d/2 edges. Any gain must use non-local structure or show that near-regular extremisers can be perturbed.
   - Only a gain tending to infinity is needed, far less than n^{1-o(1)}.

2. **Upgrade the interval result to all n.** Juanfran's argument gets large gaps wherever F grows regularly. Look for a stronger smoothness inequality for F_s, for example from random vertex deletion, tensor or blow-up products, or gluing two extremal graphs along random maps. The aim is to rule out long flat or irregular stretches where F_r and F_{r-1} could nearly coincide.
   - Obstacle: monotonicity and averaging only control F up to factors compatible with the Behrend-versus-removal-lemma uncertainty. A bad sparse set of n cannot currently be excluded.

3. **Unconventional: entropy or polymer-style symmetrisation using additive structure.** Encode codegree-r graphs as linear-like systems over Z_N or F_p^k. Then ask whether an extra representation slot (solutions of an equation allowed r times rather than r-1) can always be exploited after passing to a random product or dilate with a negligible loss of density. This imports thinking from Sidon B_h[g] sets, where raising g does change extremal constants, so it could also suggest that the ratio claim is false.
   - Obstacle: a disproof needs an upper bound on F_{r-1} relative to F_r, and no method currently gives that near the (6,3) scale. A proof needs a near-lossless reduction of codegree that does not go through subgraphs.

**Outlook.** The gap question is the realistic target. The ratio question is much harder, since it compares (6,3)-type quantities up to a factor of 1+o(1). Small-n SAT or exhaustive search can suggest structures, such as whether extremisers are regular, but cannot decide either limit.
