# Prior art for Erdős Problem 589

## verdict
open

## evidence
- Best bounds found are sqrt(n log n) << g(n) <= n^{5/6+o(1)} (Füredi 1991; Balogh and Solymosi, arXiv:1704.05089). The exponent is unknown anywhere in [1/2, 5/6], and I found no claim that determines it.
- O. Roche-Newton, 'A general-position problem for planar line arrangements', arXiv:2607.25742 (28 Jul 2026, only v1), gets n^{4/5+delta} for LINES in R^2 with no four concurrent. It does not improve g(n): it has large parallel pencils, which dualize to many collinear points. Its concluding remarks, as summarized by the fetch tool, call #589 wide open. https://arxiv.org/abs/2607.25742
- My own check of that gap, based on the fetched construction: lines y=ax+b with a in [r], b in [r^7], sampled at p ~ r^-3, leave about r^4 lines per slope among about r^5 lines. Projectively these are about r^4 collinear dual points, and thinning each pencil to 3 leaves only O(r) points, so the construction does not transfer as it stands.
- Pham, Quang-Ham and Xue, arXiv:2610.34254 (25 Oct 2026), gives Omega(sqrt N) general-position points when at most sqrt N points are collinear (Payne-Wood conjecture). This is a different regime and does not improve the no-four-on-a-line bound. https://arxiv.org/abs/2610.34254
- The Ledger report at https://zenodo.org/records/25528685 claims exact small values (g(10..13)=6, g(14)=g(15)=7, g(20)=g(21)=8). It is not peer reviewed, is AI-produced, and says the asymptotic question is not addressed.
- The other leads named in status.json (ledger claims for Füredi and Balogh-Solymosi, Palomar, formal-conjectures variants, erdosproblemaday) are described there as partial bounds, formalizations or small values. None is described as a full answer.

## not checked
- erdosproblems.com, including its comments (excluded by the rules).
- Füredi's 1991 paper itself; its bounds are taken from later papers and summaries.
- The Roche-Newton and Balogh-Solymosi full texts line by line. The PDF could not be rendered, so the Roche-Newton details come from a fetch-tool summary of the HTML version.
- The research/ and result-library/ folders of the vibemathing repo. Its front page showed no claim.
- The lefttosolve2 pull requests and issues, the formal-conjectures issues, the plasma-ai claim pages, the Ledger page and the Palomar entry. I relied on the titles and text in status.json.
- One search mirror quotes Füredi's lower bound as n^{1/2} log n, and a GitHub issue title flags that form as stronger than what was proved. I used sqrt(n log n) but did not check the original.
- No sources were listed under failed_sources, so there was nothing to retry.

## known results
- Trivial: g(n) >> sqrt(n) by greedy choice or random deletion.
- Füredi 1991: g(n) >> sqrt(n log n) from independent sets in partial Steiner triple systems; g(n) = o(n) from density Hales-Jewett.
- Balogh-Solymosi (2017/2018): g(n) <= n^{5/6+o(1)}, using hypergraph containers on random subsets of a 3D grid, then projecting.
- Roche-Newton 2026: the dual line version with no four lines through a common affine point has upper bound n^{4/5+delta}; parallel lines are allowed, so it is not equivalent to g(n). The same paper shows Balogh-Solymosi supersaturation in [n]^3 is optimal up to logs.
- Small values: g(1..9) = 1,2,2,3,4,4,4,5,5 (working report); further values claimed on Zenodo (see evidence).

## failed approaches
- The lower bound from hypergraph independence alone (linear 3-uniform, up to order n^2 edges) stops at about sqrt(n log n), since abstract Steiner-type systems can be that bad. Any improvement has to use geometry.
- Sharper supersaturation in [n]^3 cannot improve 5/6, because Roche-Newton shows the lemma is already optimal up to logs.
- Roche-Newton's unbalanced planar grid gives 4/5 only in the affine dual. Its parallel pencils break the no-four-on-a-line condition in the point setting.

## tractability
2

## attack
Determining g(n) is out of reach on current evidence. The realistic target is a better exponent or log factor.

1. **Upper bound: carry the unbalanced-grid gain to points.** Optimise the Balogh-Solymosi container argument over point families other than the cube [m]^3: anisotropic boxes, generalized arithmetic progressions, and higher-dimensional grids or varieties with a generic projection. For each, compute exponents for collinear triples, collinear quadruples and supersaturation, then solve the resulting linear program by computer.
   - Obstacle: long lines in a skewed direction inflate the quadruple count and force a sparser sample. The RN construction fails exactly this way.
   - In [m]^d with large d, large no-three-collinear sets on spheres make naive higher dimensions worse.
   - A negative result (no box beats 5/6) is cheap to get.

2. **Lower bound: a structure-versus-randomness split that uses geometry.** If there are few collinear triples (n^{2-c}), sparse-hypergraph independence already beats sqrt(n log n) by a polynomial factor. So only sets with about n^{2-o(1)} triples matter. Then try polynomial partitioning, or Green-Tao-type structure, to find a large piece on a cubic curve, where the group law gives a linear-size 3-free set.
   - Obstacle: there is no inverse theorem for n^{2-o(1)} collinear triples (Elekes-type conjectures are open), and random projections of grids are not near cubics.
   - A conditional or log-factor gain is more plausible than a power.

3. **Unconventional: search for better algebraic ground sets.** Use computer search (evolutionary or LLM-guided) over small integer point sets or lattice and variety families. Score them by the exact largest 3-free fraction and by the triple-to-quadruple ratio that the container method needs, not by g(n) itself.
   - Obstacle: small n says little about exponents, so each candidate family needs a proved supersaturation lemma.

A side target that needs only computation is g(16) to g(19), each 7 or 8 if the Zenodo values and monotonicity hold, using SAT with realizability checks. It would not count as progress on the estimate.
