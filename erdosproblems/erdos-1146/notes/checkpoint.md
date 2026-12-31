# Erdős #1146 checkpoint

There is no full proof or disproof, formal verification, public solution claim, or submission. Priority has not been established.

## Current position

2026-12-31, desktop Codex. [Closed pairs](closed-pairs.md) reproduces the previous smaller-side constants and gives 25/27 at order 64 by enumeration. The witness uses X minus S, so the ordinary forward input is the reflection of X. Next use the smaller missing side to bound any drop between consecutive groups by the overlap of translates. The general problem remains open.

[Boundary recurrence](boundary-lift.md), [direct check](check_boundary_lift.py) and [mask scan](boundary_scan.py) passed on [Actions 52852481765](https://github.com/TeranUpchurch/erdos-swarm/actions/runs/52852481765) at 1cf0584. At order 32 the smaller-side constant is 12/13 for smooth labels (442,347 masks) and 5/8 for binary (426,987). Independently checked the smooth witness X=G minus the negatives of the 13 labels, whose output omits zero only. Next examine small c where a near-tight majority P and its deletion P minus A must straddle half and have nearly matched boundary growth. No complete proof.

[Coherent transport](coherent-transport.md) is an exact criterion, not a uniform lower bound. [Cloud checker](check_lift_blocks.py) passed 94,885 block/demand tests in [run 52851835494](https://github.com/TeranUpchurch/erdos-swarm/actions/runs/52851835494) at 6d80338, detecting the binary failure at order eight. Next use rerouting through smooth squares or a dual potential to force flow away from a coherent block. No complete proof.

[Approximate coupling obstruction](local-mass-rigidity.md) uses a stationary chain, a bounded return denominator, and the dense progression argument. This unreviewed proof leaves diffuse laws possible. Next investigate transport on measures outside every fixed signed ball. No full proof.

[Matching rigidity](tile-rigidity.md) limits every fixed signed length, even with weights. [Updated search](search_shift_tiles.py) and [cloud run 52850523936](https://github.com/TeranUpchurch/erdos-swarm/actions/runs/52850523936) found aperiodic gains at most 21 through exponent 14 in the tested range. The proof is an unreviewed draft with no numerical 21 bound. Next leave fixed-length comparisons. Investigate stationary couplings supported on sets of small translation defect instead, with no word length assumption. No full proof.

[Permutation bound](shift-tiles.md) and [search](search_shift_tiles.py). [GitHub Actions 52850214222](https://github.com/TeranUpchurch/erdos-swarm/actions/runs/52850214222) succeeded on compute/1146-shift-tiles at d19fed5. Over 2,557,657 four-element lists at exponents 8 through 14, the reported maximum at each order came from the subgroup of order four, equivalent to a quotient. At exponent 14 the maximum added 194 labels including 124 requiring a four-cycle on that list. Next assess genuinely nonperiodic growth and whether several comparisons can be made with the same threshold sets. No full proof.

[Midpoint enlargement](midpoint-growth.md) passed 787,960 input/offset checks and the expansion comparisons in [the exact test](check_midpoint_growth.py). Next generalize the two copies to permutations of a shared list of translates. The issue is the variance of the densities after sorting that list. No full proof.

[Stopping trees](adaptive-words.md) and [checker](check_adaptive_words.py) passed 81,920 tree/input/depth comparisons across both families. Eight smooth cases at order 16 beat every fixed window. No complete proof. Next use the adaptive score recursively to characterize near equality, retaining the enlarged projected labels.

[Window profile](window-profile.md) uses a common slack and Hardy inequality for both ends. [Extended exact checks](check_window_words.py) passed 2,736 cases after correcting a missing factor 1+mu in the initial Taylor estimate. The proof still requires outer expansion well above the record ratio. Next investigate comparable outer expansions through nonlinear profile iteration. No full proof.

[Restricted words](window-words.md) with [exact tests](check_window_words.py) passed 1,664 smooth and 1,072 binary checks, with genuine missing points in 1,192 and 656 respectively. Next control the variance of the two-index profile for moving endpoints and seek a contradiction when the surviving window is short. The local rank obstruction still applies at individual destinations. No complete proof. The Davis audits remain partial and the DeepMind issue concerned statement formalization. Direct forum access failed.

**Checkpoint. No complete proof or priority claim.** [Local obstruction](rank-obstruction.md) gives the exact best local submodular test and smooth examples with vanishing local score. Verified disjoint missing sets for 1,567 source choices across exponents 12 through 160, using every eighth exponent while the corresponding step is strictly below the gap to the largest smooth number below the order. Next use [reverse supply](sharp-prefix.md) and [connected words](connected-words.md) to couple multiple consecutive layers. For each endpoint count the labels lost on deleting a random last step from a shortest word. Test whether the near-complete incidence patterns in the example persist under the required near-uniform source marginals and commuting replacements. The example has no such global guarantee. The earlier local ratio approach has no uniform estimate. No submission or automated restart.

[Submodular comparisons](rank-compare.md) and [rank checker](check_rank_compare.py) passed 1,248 cases. [Binary checker](check_binary_comparison.py) exhausts 4,152 rotation classes per family through order 16. Smooth minimum ratio 1 in these tests, binary minimum 16/25. Next seek representations separating a positive fraction of the edge labels from their incoming spans, with dimension small compared with the inverse error. No full proof.

**Paused. No full proof.** [Whole-group comparison](translate-sort.md) gives a sufficient ratio criterion after the compressed-path obstruction. The [checker](check_translate_sort.py) originally recursed on recurring branches. With terminal values included at depth four, all 1,710 comparisons passed through order 16 across smooth and binary examples. Next minimize the best ratio over adverse admissible heights, including nonmaximizers, and identify where the binary family loses the bound. If one-step ratios collapse, test several steps jointly.

[Simultaneous path compression](compressed-paths.md) preserves a directed inequality for every pair of masks. An explicit rounded digit sum has unbounded variance while satisfying them all, so these comparisons alone cannot close the gap. [Checker](check_compressed_paths.py) passed 1,400,216 ordered comparisons and found an original violation at order 256 for shift 243. Next retain the orientations of multiple translated copies before sorting.

[Half-turn projection](half-transport.md) disproves the perturbed two-level assertion at order four and gives simultaneous lower bounds on the original vertical flows. [Exact tests](check_half_transport.py) found binary dual equality for 12 normalized smooth maxima through 16 and 368 maxima across all generating half-turn sets at order eight. The refactored [lift checker](check_flat_support.py) passed all 1,020 previous cases. The corrections may vanish. Next use arithmetic restrictions on supported paths and check the compatible labels across scales. No complete proof.

**Saved handoff after the connected lift.** No complete proof. [Connected integer lift](flat-support.md) gives consistent signed label counts on the connected support after a small demand perturbation. [Exact checks](check_flat_support.py) passed 1,020 choices of maximum, root and priority order on smooth and binary examples of orders 4, 8 and 16. The checks cover support and coordinate identities, without numerically solving for entropy weights. Next prioritize the half-turn shift, test whether its first coordinate can always take just two consecutive values, and analyze how the equal-height pairs connect the two levels. Compare the induced quotient cuts with [the sorting tree](sorting-tree.md) to bound cumulative projection losses. If the two-level assertion fails, use the fact that each supported directed path must maximize its label counts lexicographically among all words of the same length and displacement. Seek a bound uniform in the scale for the actual smooth shifts. Connectivity can fail when removing the perturbation.

[Flow totals](flow-marginals.md) gives entropy reweighting with componentwise constraints. [check_flow_marginals.py](check_flow_marginals.py) checked the two direct cut bounds on 84 components through order 16, with 69 equality cases in the doubled-label test. This tests only the combinatorial cuts. The total contribution of many compatible labels is still uncontrolled.

[Local flow](local-flow.md) strengthens the averaged word estimate to a Laplacian identity. The extended [checker](check_tight_flow.py) passed 1,804 local comparisons and 399 incompatible family tests with numerical tolerance 1e-8 or better. The estimate leaves many nearly disjoint collections of shifts possible. Next use convex combinations of powers of the weights to charge losses of individual labels without cancellation.

[Tight flow](tight-flow.md) gives positive exponential weights and an exact identity for products of rise operators. [check_tight_flow.py](check_tight_flow.py) enumerated 15 normalized maxima for the smooth and binary families through order 16 and checked 135 operator cases through length four numerically, with residual tolerance 1e-8. Next examine dense families of compatible labels using the weighted estimate for each word.

[Rise matching](rise-matching.md) permits independent choices of child matchings. [check_rise_matching.py](check_rise_matching.py) passed 930 cases with 927 added vertical edges and 51 further units of gain, including the binary comparison. The 171 smooth cases with mixed pairs and no gain prohibit a nodewise lower bound. [Thinning](thinning-tree.md) and [check_thinning_tree.py](check_thinning_tree.py) passed 2,833 nodes per mode. The cutoff rule discarded 36 rises. Next exploit alternating paths connecting different unused endpoints.

### Saved handoff after the projection work

No complete proof. The local and branch copies matched in the last audit of 144 files, including 64 Python files parsed and 423 local links checked. This count is a file audit, not a rerun of every historical script. The latest two checkers and the individual checks listed below passed locally. No claim or PR was made.

**Next attempt, in order**

1. Read [sorting-tree.md](sorting-tree.md) and [balanced-tree.md](balanced-tree.md). Keep the sorted children for the first attempt so the competition cost is nonnegative. At a node of order $2D$, take the original smooth labels through $2D$ and thin to those through $D$ for both children. Account separately for the discarded maxima and competitions. The lost maximum at a child is one exactly where every attaining forward rise uses a discarded label. Check the resulting telescoping identity with [check_sorting_tree.py](check_sorting_tree.py).
2. Try to show that a large sum of squared mixed fractions forces many such losses or competitions under a common nested choice of tests. Exploit the actual powers of three and lift collisions of tight paths. Use the binary-only family as a falsification test, since binary digit sum has unbounded variance. A fresh test chosen independently at each node can increase the inherited maximum and invalidates the budget.
3. If this fails, use component flips with the exact correction in [balanced-tree.md](balanced-tree.md). Optimize over the joint choice of signs and retained labels. Check whether maintaining the maximum of each tied target group leaves large components whose lifted walks would require a forbidden sum of labels. Do not assume the correction has a favorable sign.
4. A separate fallback is [mixed-path.md](mixed-path.md). Each of the three auxiliary tests can be used at each scale. The unresolved loss is the number of scales. A bound at isolated bands cannot by itself handle arbitrarily slow decay.

The preceding research commits are 05e9ca9 and 7399235. The pushed copy is under work/1146 on branch research/1146 in TeranUpchurch/erdos-swarm. No automated restart is scheduled by this work.

[Balanced reordering](balanced-tree.md) allows flipping connected components and choosing adaptive subsets of labels along the tree. [check_balanced_tree.py](check_balanced_tree.py) passed 1,451 legal assignments on 310 functions. Balancing improved the size discrepancy in 200 cases. For the actual shifts at order eight every maximizing potential in the test still lost variance on both children under every legal choice. This rules out universal lossless projection.

[Binary sorting](sorting-tree.md) keeps both children and telescopes the maximum over any common subset of labels. [check_sorting_tree.py](check_sorting_tree.py) passed 9,928 subset tests on 310 functions including a binary-only comparison family, with exact variance, absolute increment and squared increment identities. The next step is to see which adaptive choices of tests can still be charged to the initial range of increments.

[Switching places](mixed-path.md) permits a different prime or the real test at each scale, charging the first exit of each frequency. [check_mixed_path.py](check_mixed_path.py) checked 243 paths and 10,935 probes with 2,793 exits for each prime and 4,058 real exits. Exit decisions use integers and kernel checks are numerical. The sum still allows a constant contribution at each of logarithmically many scales.

[Pattern barrier](pattern-barrier.md) supersedes the hoped-for complexity saving. The bottom digits alone force logarithmic dimension. Even after editing, two similar translates imply sparse digits for a replacement numerator. [check_pattern_barrier.py](check_pattern_barrier.py) passed 62,520 translate comparisons through height 128 for both primes. Return to global arguments.

[Signed digit patterns](digit-patterns.md) gives a second sufficient test for a negative answer via Gaussian chaining on translated signed digits. [check_digit_patterns.py](check_digit_patterns.py) verified 35,872 exact phase reconstructions and corrections. The observed dimensions at heights two through five ranged from two to four. This is no evidence of asymptotic sparsity.

[Block projection](block-fold.md) uses two offsets whose sum compensates for the change of reflection center. Either side of a cut carrying a fixed amount of variance inherits a small reflected deficit. [check_block_fold.py](check_block_fold.py) passed 12,976 block tests including 4,942 interior blocks of positive mass and 20,692,096 cross inequalities. The obstruction remains dispersion over many blocks.

[Window projection](window-fold.md) uses cancellation on a short interval in the convolution formula. [check_window_fold.py](check_window_fold.py) tested 26,292 positive-mass windows on all 875 independent sets at orders 8, 16 and 32 at depth one. The probability costs are rational and the Fourier tests numerical. The local cancellation argument works at any depth. The tests only check this part of the construction.

[Interval projection](interval-fold.md) and [dense packings](dense-intervals.md) use one independent set to test many nondivisor orders. [check_interval_fold.py](check_interval_fold.py) passed 769,878 single-step lift checks on 25,240 intervals, including 23,576 nondivisor cases, plus 825 set restrictions and 195,214 higher-depth lift checks. A separate run checked 4,660 signed corrections on 1,231 cases with smooth endpoints at orders 256, 1,024 and 4,096. No test verifies the asymptotic net constant. The next issue is simultaneous incompatibility for nearby lengths such as a power of two plus or minus one.

[Single-place estimates](single-place.md) use blocks of conditional means on either prime and a separate real-frequency band argument. [check_single_place.py](check_single_place.py) passed 621,504 incoming inequalities and exact variance decompositions at window lengths 32, 64, 9 and 27, with numerical checks on Fourier factors. The conditional rate still allows arbitrarily slow decay.

[Occupancy projection](occupancy-fold.md) compares $p_{x+z}$ and $1-p_{x-z}$ at a shared threshold. The probability formula and convolution martingale apply to every quotient using the same original independent set. [check_occupancy_fold.py](check_occupancy_fold.py) checked 3,474 projections at depths one and two, with 920 positive point probabilities and 12,200 forced opposite decisions. All tests passed.

[Weighted projection](weighted-fold.md) uses the first differing threshold bit to round the fractional occupancy on uncertain fibers. A common exceptional set works across all binary levels up to the terminal variance comparison. [check_weighted_fold.py](check_weighted_fold.py) checked 26,122 occupancy rounding cases. The smallest examples had zero successful separated decisions, so the tests also include 20 on the projection from 256 to 128 and 4,972 on auxiliary directed cycles. These verify the formulas and the edge rule only.

[A common cube](private-cube.md) extracts a matching of large drops and averages the maximum deviation over a signed box by updating its two envelopes. For $1\le j=o(R)$ the result gives order $R/j$ directions with coefficients up to $2^j-1$ and a common gap of order $R$. [check_private_cube.py](check_private_cube.py) checked 708 boxes on 177 functions for the envelope identities and mean costs. This does not test the matching hypothesis at large order.

[Random shattering](random-shattering.md) gives a positive probability of finding order $R$ shattered points in $R^4$ random trials, for $R=\lfloor1/(16h)\rfloor$ and a positive symmetric gap at the projected order. [Separated drops](separated-drops.md) gives dimension $\gg R/(K\log R)$ at any prescribed $C\log R\le K=o(R)$ with drops at least $K$ or below $K/2$. [check_separated.py](check_separated.py) exhaustively checked 2,061 conflicting partial families of at least two words on three positions and 5,394 splits. The five scripts for product union, sparse slopes, subset sums, drop patterns and separated drops all passed together.

[Drop patterns](drop-patterns.md) uses a large auxiliary sample and projection of the balanced distance. If symmetric expansion stays bounded below while directed expansion tends to zero, the large-drop families must realize every subset of a point set of size $\gg 1/h$ at some threshold. [check_drop_patterns.py](check_drop_patterns.py) verified the trace bounds, dyadic estimates and exact coarea sums on 9,216 translation triples over four small examples. It does not test the asymptotic hypothesis.

[Subset sums of slopes](slope-cube.md) handles an arbitrary prescribed list of $\lfloor\sqrt{\log(1/h)}/2\rfloor$ smooth bases with binary lengths polynomial in $1/h$. One set works across all ratios of subset sums and additions of depth $\lfloor h^{-1/2}\rfloor$. [check_slope_cube.py](check_slope_cube.py) checked 4,536 substitutions and the line-count inequality on 65,535 nonempty sets with two cosets and three binary coordinates. A different list can still give a different set.

[Sparse slopes](sparse-slopes.md) permits all ratios of $u+vX^i$ with coefficient and exponent bound $h^{-c}$ for $c<1/11$, for a common smooth $X$ subject to the smaller-order condition. [check_sparse_slopes.py](check_sparse_slopes.py) passed 1,965 polynomial identities across bases 2, 9 and $2^{257}$. Each case had multiplicities through six and three successful cuts. The proof allows an arbitrarily chosen base in range, with a possibly different set for each choice.

[Product union](product-union.md) removes the factor $r\log(2T)$ from the required comparison with $h_b,h_d$ by projecting a distance function and testing for simultaneous large products. The gain still costs $O(\eta+rh\log(2T))$. [check_product_union.py](check_product_union.py) verified 50 exact moment identities and 72,960 edge inequalities, including containment integrated over thresholds. The finite tests check the identities, not the limiting argument.

The nine scripts from deck matching through color verification passed together under Python 3.14 with assertions enabled. All 108 files at that checkpoint matched the research branch copy and the 324 local links resolved.

The capped search at 4,096 is superseded by direct [4,096](colors4096.md) and [8,192](colors8192.md) certificates. [tail_colors.py](tail_colors.py) found the first. The second used a separate randomized JavaScript implementation. [verify_colors.py](verify_colors.py) independently checked the two certificates covering 6,118 and 12,830 eligible vertices and testing 6,963 and 15,241 pairs respectively. The maximum is half the order in both cases. These certificates do not scale to a proof by the triangle obstruction.

[Tail matching](tail-hall.md) splits the forbidden-sum problem at half the order. [check_tail_hall.py](check_tail_hall.py) reproduced orders through 1,024 and proved $W_{2048}=1024$ in 593 nodes. The order 4,096 run reached its 12,000-node cap, and the version enforcing closure during recursion reached a separate 3,000-node cap. Both gave only the lower bound 2,048.

[Weighted slopes](weighted-slopes.md) combines the smooth box with an upper level set of exponentially weighted vectors of other prime exponents. This permits numerator and denominator through $h^{-c}$ for each fixed $0<c<1/3$ on top of long smooth intervals, while keeping the gain small. [check_weighted_slopes.py](check_weighted_slopes.py) passed 9,398 multiplier identities and 96,800 inverse-branch checks. The small test uses short exponent vectors and checks the algebra only.

[Projected affine relations](projected-affine.md) project an exponentially thin seed and keep the larger shift cutoff. Trimming controls collisions in an auxiliary set, while the original projected set controls the gain. The construction includes all inverse branches of the nonunit multipliers. [check_projected_affine.py](check_projected_affine.py) passed 12 finite configurations, 162 collision identities and 16,642 destinations, including 9,120 exterior destinations accessible with denominator two. This tests the identities at small parameters, not the asymptotic choice of parameters.

[Plünnecke routing](plunnecke-paths.md) resolves the within-depth collision issue for the required count by changing the matching. In the notation there, $2m|B|\le |E|$ and $m|H_1|\le2|E|$. The deficit projection now costs at most $1+1/m$ per level. [check_plunnecke.py](check_plunnecke.py) verified 199 maximum sets and 427 flows from nearby holes, with 3,460 units routed and 48 nonempty singleton cases of depth at least two. This includes auxiliary shift families.

[Deck paths](deck-paths.md) forces exact complementary distances for every ordering of a projected conflict. The hole count separates different depths, but collisions within one depth remain. [check_deck_paths.py](check_deck_paths.py) passed 2,292 position tests on 1,076 directed conflicts among 1,120 admissible sets, with 140 interior positions. Tests include auxiliary shift families.

[Simultaneous profiles](profile-fold.md) compares the full reflected deficit with a positive weighted sum of deficits at smaller depths and orders. The projected steps may be retained in full. The coefficients still allow losses upon iteration. [check_profile_fold.py](check_profile_fold.py) passed 292 thresholds on 128 admissible inputs in 24 finite configurations.

The [strict Hall argument](deck-matching.md) minimizes singleton count among maximum sets. Every tight neighborhood must be a union of components. The initial checker tested provisional records during recursion, which failed upon extension to 128. The corrected two-pass [checker](check_deck.py) reproduced the earlier four orders and found 20 maxima of size 24 at 128, of which four minimize the singleton count at 16. It checked 90 closures across all five orders after the second optimization.

[Deck matching](deck-matching.md) uses maximal cardinality to force a Hall condition. All projected shifts must be retained. [check_deck.py](check_deck.py) verified 126 maximum independent sets at orders 8, 16, 32 and 64. The maxima were 1, 3, 5 and 11. All 126 had strictly more one-point than three-point quarter classes. The test found 108 directed conflict incidences coming only from labels omitted at the smaller order, across the maximizing sets.

The [handoff](README.md) separates the sharp local result from the global equivalences. All 19 new finite checks from the cross-class example through the quarter-turn projection passed in a combined run with assertions enabled on Python 3.14. This is not an independent proof review. The main question is still open here.

[Quarter-turn rounding](quarter-fold.md) confines the possible loss in a dyadic projection of the sum graph to the excess of singly occupied classes over triply occupied ones. [check_quarter.py](check_quarter.py) tested all 875 eligible sets at orders 8, 16 and 32, with maxima 1, 3 and 5. There were 758 rounding losses and 16 gains.

[Half-density graph](half-graph.md) uses antisymmetric random translates of a balanced distance to give a linear error in $h_k$ for the independence ratio. The deficiency equals half the minimum symmetric deletion density separating all reflected pairs in the directed graph. [check_half_graph.py](check_half_graph.py) checked 19,962 sign assignments and 834 deletion sets through order 16 for one to three steps. This checks the exact separator identity only.

[Parity conflicts](parity-conflicts.md) bounds the increase in the forbidden-sum maximum by the cost of deleting vertices to make two smaller graphs bipartite. Only top representatives participate. Even after short cycles are excluded, a family of downward closed examples needs a nonsummable deletion cost in normalized units. The examples have no proven extremality. [check_parity_conflicts.py](check_parity_conflicts.py) passed 32,713 sum tests and 71,088 paths with 356,708 edge checks and 18,089 wraps.

[Forbidden sums](forbidden-sums.md) gives a quantitative equivalence with the largest Durfee square side for self-conjugate simultaneous cores. [check_forbidden.py](check_forbidden.py) found the exact maximum $L/2$ through the first ten dyadic orders. The case $L=1024$ had 1,382 eligible vertices and 27 recursive calls. Simple coloring bounds alone cannot prove linear growth because almost all vertices in any fixed multiple of the period avoid all forbidden triangles.

[Simultaneous cores](cores.md) identifies the supremum of the variance with a maximum partition size after scaling and centering. The formulation applies to all integer orders. [check_cores.py](check_cores.py) checked the hook and variance formulas on all 35,655 admissible partitions across orders 2, 4, 8 and 16. The all-gaps candidate falls short of the maximum at 4 and 16. Only the candidate was computed beyond 16, up to 65,536.

[Tilted windows](tilted-windows.md) makes the error in a projection additive in standard deviation by using a minimum over future periods with linear cost. With a shorter order it permits all smooth steps including arbitrarily many wraps. [check_tilted.py](check_tilted.py) passed 415,248 increment inequalities, including 146,144 wraps with 10,729 nontrivial corrections. The finite test treats steps through the original order.

[Strip bound](strip-bound.md) uses the jump estimate on powers of three to control the wrap loss in windows of length $2^{D-1}$. Summing terminal frequencies separately leaves the square-root factor times the smaller full expansion constant. [check_strip_bound.py](check_strip_bound.py) passed 150 window configurations with 1,513,188 frequencies in the progression tests and 15,942 in the terminal tests.

[Gaussian rounding](gaussian-converse.md) gives a quantitative converse test using either prime. Uniform expansion would require a lower bound of order $H^2/\log H$ for the specified arrays. The estimate alone does not decide the question. [check_gaussian.py](check_gaussian.py) tested 11,968 rounded samples and 16,984 shift bounds using exact arithmetic. The random projection step is analytic.

[Root saturation](root-saturation.md) lifts the translated powers of nine to a cyclic group eight times larger. A base-nine jump estimate summed across frequencies gives a square-root loss. [Paired frequencies](paired-frequencies.md) matches that order by pairing the fractional errors of ternary frequencies before rounding. The example handles every crossing shift at depth three, but its internal shifts give a large global boundary. These are draft local bounds, with no claim of a full solution.

[check_root_saturation.py](check_root_saturation.py) passed 262,071 frequency checks, 250 lifts and 2,769,104 drop intervals. [check_paired.py](check_paired.py) passed 159,573 phase checks across 421 pairs and exercised 47 intervals with actual marked drops using base-nine digit sums.

[Mixed pairs](mixed-pairs.md) gives a cut inequality with the difference between consecutive minima explicit. The three duplicate residues are forbidden between mixed pairs and every alternating cycle must lift consistently. The graph must contain a large component when the improvement is appreciable. Strict improvements may be very small.

[check_mixed_pairs.py](check_mixed_pairs.py) verified the duplicate residues at 97 orders and checked 7,644 lifted edges and 97,091 cuts in small groups, including 11,652 split cases and 66 with a strict ratio improvement. The small cut tests include auxiliary shift families with the half-order shift.

[Block sums](block-sums.md) gives a common completion for nearly all the weight on feasible partial sums. For a block one short of the full depth, one incoming label works at nearly all possible boundary predecessors. A single kernel controls loss for every fixed hit test, with potentially different exceptional edges. [check_block_sums.py](check_block_sums.py) passed 4,822 weighted comparisons, including 434 with initial block length greater than one.

[A common position](common-position.md) averages the reverse assignments that preserve individual first letters. Their weighted average bounds loss in the total available weight, while avoiding a small exceptional set of boundary points. This gives a suffix admitting almost all available letters in a single position. It does not yet control a random suffix or independent changes at several positions.

[check_common_position.py](check_common_position.py) passed 25,272 weighted inequalities, including 3,796 unpenalized tests with positive loss. These exact tests use uniform and exponential label weights and also penalize boundary points by parity.

[Connected words](connected-words.md) transports one unit per component of ordered words, with the first word in the receiving component determining the prefix. Except for an $O(j^2\mu\epsilon)$ fraction at short depths, the whole graph is connected by single-letter changes. The initial points in $X$ need not coincide. The remaining task is to find an incompatibility with actual smooth shifts.

The route was [mandatory labels](mandatory.md), [short lists](lattice.md), then [all labels](all-labels.md). Counting first nonzero labels bounds the number of independent additive obstructions without a union bound over possible witnesses. The full lattice proof handles finite-index defects, and the connectivity argument gives actual exchanges generating that lattice.

* [check_mandatory.py](check_mandatory.py) passed 6,178 comparisons for one to three labels, including 812 positive cases.
* [check_all_labels.py](check_all_labels.py) checked 15,335 endpoints and 12,728 label comparisons by integer elimination, with an additional index-two test.
* [check_connected.py](check_connected.py) checked 61,340 graphs and 16,848 layer bounds, including 7,760 disconnected graphs. Small groups test the exact count inequalities, not the limiting conclusion.

[Sharp prefix estimates](sharp-prefix.md) replace the capacity in the earlier prefix proof by $(R+\mu\epsilon)/R'$. The conditional probability error for a fixed priority test is $O(n^2\mu\epsilon)$. The stronger one-sided mass bound has an exponent linear in depth times the initial event mass and $\mu$ after removing the factor $\rho^{n-m}$. The linear dependence does not follow for the two-sided error.

[check_sharp_prefix.py](check_sharp_prefix.py) passed 114,451 cuts, 4,341 layer tests and 6,846 prefix comparisons on 2,019 minimizing pairs, including 6,302 comparisons where the prefix source was smaller than the boundary. Most cases use small orders outside the asymptotic range and check the exact inequalities only.

[Relative flow](relative-flow.md) gives a common transport with exact supply at every source, allowing the upper error on each group of labels to scale with the mass of its incoming set. A minimum-cost argument confines expensive edges to a small common set of sources. The proof uses the record assumption for the cutoff and leaves open how to prevent dispersion across the exponent triangle.

[check_relative_flow.py](check_relative_flow.py) checked 15,632 feasible three-by-three unit networks, including 12,013 requiring an expensive edge and 3,931 where alternating reachability enlarged the starting set. All 292,656 tests of the incoming bound passed. This tests the flow mechanism separately from the analytic estimates on cyclic sets.

The [handoff](README.md) states the target. [Cross-class comparisons](cross-classes.md) now give an obstruction to removing the saturation loss. Spaced ternary digits, a union of translates handling wrap, and sparse seeds give nearly tight comparisons with variance bounded below even for exact directed distance truncated at two. The global boundary of the even-source example stays large.

[check_cross_classes.py](check_cross_classes.py) passed six cases at $k=13,15,16$. These exercise the original digit sum, tower, wrap, selected-class coverage and residue inclusions at finite parameters. They do not verify the asymptotic estimates or the spaced variant.

## Research record

The [saturation argument](saturation.md) switches from random labels to exact constraints in the full dyadic group. At binary depth $i$, two shifts with the same lower digits and difference $2^i$ force rigidity when the conditional increment is maximal. Near equality controls the next block of digits and each Fourier coefficient on the remaining group. The optimal dependence on the number of detection indices remains unknown.

[Multiplier orbit labels](orbit-code.md) combines the thin seeds and long-interval collision bound with a random union of translates. After fixing the labeling, the first $m=o(1/h)$ bits on the multiplier orbit have nearly uniform joint law. For $m=o(1/\sqrt h)$ almost all destinations also satisfy the simultaneous one-sided order (2). The naive entropy contradiction fails since $m=o(d)$ and the group has $p^d$ points. Using the averaged law alone to argue that a fixed process has large entropy would be incorrect.

[Long intervals of dilates](long-dilates.md) combines the exponential thinning result with the actual multiplicative orders modulo powers of 2 and 3. In the prime cases the stability interval can now have length $t$ up to $n/16$ with $h\log t=o(1)$. The depth-four version of thinning is essential for the collision bound. The common additive boundary costs $O(h\log t)$ and the joint cost of moving by up to $a$ multiplier steps is at most $a/(2t)$. The proof still lacks a reason these two conditions are incompatible. The real and multiscale gaps also remain.

The small-set approach uses [exponential thinning](exponential.md), which supersedes [the intersection estimate](thinning.md). From a vanishing normalized boundary $h$ it produces sets of density $\exp(-\Theta(r))$ with relative growth $O(mrh)$ at depth $m$ whenever $r\to\infty$ and $mrh\le1$. The new ingredient is concentration of the autocorrelation of a positive distance weight under successive reveals of the low binary digits. This uses the jump tail only for pure powers of two. The next problem is whether actual three-smooth shifts force faster growth of such small sets, or allow the small sets to be used as seeds in the rational-slope construction. No contradiction has been established.

[Rational slopes](rational.md) reduces the full question to finding one fixed $K$ that forces a positive boundary on balanced sets for the union of all relations $by=ax+s\bmod L$, with $1\le a,b\le K$ and $s$ a sum of at most $K$ allowed shifts. Use every inverse image. The proof fixes $K$ before taking the large-order limit. No uniform expansion proof for that relation is available here. The earlier affine result below gives better parameter control for smooth multipliers.

[The affine window](affine.md) now gives simultaneous stability for the full dyadic problem, including the noninvertible multiplier 2. If normalized expansion tends to zero, a shorter cyclic group has a balanced set $B$ for which almost every exterior point $y$ stays outside under **every** $y\mapsto 2^i3^j y-s$ for $0\le i,j\le\lfloor\sqrt t\rfloor$, $s$ any allowed shift, with $t=\lfloor h^{-1/6}\rfloor\to\infty$. The converse takes $i=j=0$. A contradiction for this affine condition would suffice. Multiplication stability by itself has not been ruled out.

[Simultaneous stability](dilates.md) strengthens the prime reduction. A hypothetical sequence of bad sets on prime powers gives another sequence at balanced density with small common boundary both under addition and under a growing interval of powers of the other prime acting by multiplication. The original minimizer need not be invariant. The next target is to rule this out, or exploit the closure under multiplication to construct actual bad sets. The real case and summation over scales remain unresolved. The [Chung–Diaconis–Graham walk](https://arxiv.org/abs/2003.08117) motivates testing affine shifts. Ordinary mixing after order $d$ individual steps is insufficient since losses can accumulate at every step.

[Endpoint removal](endpoints.md) tests the prime cases by discarding long initial and final ranges of powers of the other prime. At a suitably chosen length the repeated neighborhoods retain almost all their mass even with all those steps discarded. The missing implication would be a constraint on the set itself under multiplication by the unit. Changing coordinates on the neighborhoods alone does not give that implication.

The vertex approach bypasses a uniform Fourier gap. See [progressions.md](progressions.md), [vertex-corners.md](vertex-corners.md) and [vertex-distance.md](vertex-distance.md). These are local research drafts. If no thin vertex problems have arbitrarily small normalized expansion, the argument gives $h_k\gg1/\sqrt{1+\log k}$. This is conditional and still decays. No uniform lower bound has been proved for the thin problems themselves. A sequence of small vertex expansions in any one of them would suffice for the negative direction of the cyclic problem. The hard case in summing the distance estimate is simultaneous leakage at many dyadic sizes. The projected directed gradients have a common bound at each original point, but testing each size separately loses that information.

For digit counts see [packing.md](packing.md) and [averaging.md](averaging.md). The first draft handles simultaneous rational relations among the triangles using a supermodular inequality and Theorem 2.3 of Evertse and Ferretti. The second uses squares and the smaller arrays of Lopez to obtain a candidate bound $F(H,a)/H^2\ge\exp(-O(\log H\log\log\log H/\log\log H))$. This tends to zero and the drafts need independent checking.

The [three-case reduction](corners.md) isolates the possible failures of the optimized Fourier criterion. The [transfer](transfer.md) gives the candidate cyclic expansion bound and restrictions on all three cases. In the prime-power cases the exponent must typically exceed the logarithm of the observation time and every fixed power of the inverse squared-distance bound, while remaining sublinear in the observation time. Neither bound rules out the entire interval.

The independent [directed distance argument](distance.md) improves the transfer to a square root of the spectral bound on a nearby smaller modulus. It gets a bounded second moment from the one-sided distance gradient by counting all intervals containing a large negative jump. It still needs a uniform input or another way to exploit the one-sided gradient.

[The limit argument](limit.md) constructs an invariant measure off zero if the uniform digit bound fails. Divergence of the unweighted masses does not imply that the limiting measure is infinite. An infinite limit would yield nonatomic non-Haar invariant probabilities, which also needs a separate rigidity argument to exclude.

[Time averaging](time.md) reduces each of the three tests to a one-index maximization over an expected time average. The law may change via random translation along the orbit. The index must work independently of the sampled frequency.

The direct [progression projection](progressions.md) compares the variance on a progression of length $LR$ at any smooth step $m$ with the variance on its stacks of length $R$ at step $Lm$. It allows shifts up to $JL$ on the cyclic group of order $L$ with a wrap cost of at most $J/R$ times the original boundary. The losses from projecting to shorter scales are still not summable.

The separate combinatorial approach is in [full.md](full.md). Read [transport.md](transport.md) and the profile argument through (5) in [layers.md](layers.md) for its inputs. The earlier [path construction](paths.md) explains why permuting the restricted steps forces distinct subset sums and many distinct midpoints. The [projection note](projection.md) introduces the record assumption. The [top-band argument](band.md) stopped at a frequency range smaller than every fixed power of the modulus.

The missing step is to exclude the simultaneous neighborhood comparisons for actual smooth shifts at arbitrarily small record ratio $\mu$. [Prefix choices](prefix.md), [growth](growth.md) and [entrance multiplicity](entrance.md) give further restrictions. [The trimmed example](thin-strip.md) shows why deleting a vanishing fraction of shifts can change the outcome. It omits genuine shifts and cannot disprove #1146.

## Verification

These are historical run results and their scope. The closeout checks cover file integrity, Python syntax and local links. The full mathematical test suite was not rerun at closeout.

* [check_band.py](check_band.py) accompanies the [top-band argument](band.md). Its numerical scope is limited to the identities and estimates in that note.

* [check_saturation.py](check_saturation.py) passed 262,107 frequency checks, 49 complete residue blocks and 780 shift inequalities. These test local ingredients only.

* [check_orbit.py](check_orbit.py) passed 7,056 center configurations. It tests the two-start identity and coupling count with independent fair center bits. For multi-point seeds those bits produce biased point labels, so the test retains the cross term. The draft uses calibrated Poisson counts and fair point labels.

* [check_long.py](check_long.py) passed 6,000 lag bounds, 20 quotient coverage tests and 168 comparisons of conditional densities. These finite tests do not certify the limiting theorem.

* [check_exponential.py](check_exponential.py) passed exact checks on 48 words, 3,936 conditional differences and 40,064 products. The argument for concentration and the level-set choice still require mathematical review.

* [check_rational.py](check_rational.py) passed the rescaling and wrap identities on 94,212 witnesses including 66,240 nonunit cases. This tests the central inclusion, leaving the asymptotic reasoning for independent review.

* [check_affine.py](check_affine.py) tests the shortened window on 72 examples covering 4,765,440 translation and point pairs. The finite examples do not test an asymptotic contradiction.

* [check_dilates.py](check_dilates.py) passed 800 exact collision and divisibility tests. It tests the overlap identity and the valuation bound only.

* [check_vertex.py](check_vertex.py) passed on 300 progressions with 1,940,608 incoming gradient inequalities, 5,403 prime-window frequencies and 156 real Fourier coefficient identities. These checks use finite cyclic distances and floating point for the Fourier identities.

* [check_progressions.py](check_progressions.py) passed 1,020 finite projections with 432 cases having a positive wrap cost and 408 cases using multiple wraps.

* [check_time.py](check_time.py) passed 1,300 ceiling identities, 108,768 real rounding checks and 270,734 prime-power checks.

* [check_distance.py](check_distance.py) passed on 717 words, 13,406,812 intervals (89,141 with large drops) and 1,391,982 rounding checks. These test the tail and rounding arguments only.

* [check_packing.py](check_packing.py) exercised the subspace inequality on 93,881 integer configurations, including 293,996 individual subspace checks over the binary field. It passed. This only tests finite combinatorics.
* [check_full.py](check_full.py) passed 201,792 bounds on 8,208 examples. [check_prefix.py](check_prefix.py) passed on 981 graphs. [check_strip.py](check_strip.py) passed 204,768 upper checks and 3,953 conditional carry checks on smaller analogues.

* The local integer tests in [check_lift.py](check_lift.py) passed 8,200 nontrivial examples, with 590 positive receiving-price examples, 2,420 nonempty exceptional sets and 211 uses of excluded edges. These test the finite lifting mechanism. They do not verify the asymptotic argument.
* [check_transport.py](check_transport.py) passed the local transport, union, and layer inequalities on the selected finite examples. [check_projection.py](check_projection.py) is the earlier projection test.
* [GitHub Actions](https://github.com/TeranUpchurch/erdos-swarm/actions/runs/52442631221) passed 10,429 finite midpoint cases. [CircleCI](https://app.circleci.com/workflow/edb7e8a6-a9fd-4d48-b3e5-c7e71e22f672/job/0af3ae52-9abc-41f4-9665-11404e88900f) completed the distance-layer calculation through order $2^{26}$. Both finished. Only the finite experiment code and CI settings were pushed on [the compute branch](https://github.com/TeranUpchurch/erdos-swarm/commit/b856cd3). The research drafts are unreviewed. The separate research branch tracks the notes and local checks.
