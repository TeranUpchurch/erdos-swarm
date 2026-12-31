# Erdős #1146 research handoff

**Open in this project.** These are unreviewed working notes and finite experiments by Teran Upchurch with OpenAI Codex. There is no full proof, formal verification, submission or priority claim.

Read [the checkpoint](checkpoint.md) for the current arguments, dependencies and test results. The goal is strict Schnirelmann density growth for every intermediate density, adjoining zero to both summands as in [the formal statement](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1146.lean).

## What would settle the question

The latest handoff is at the top of [the checkpoint](checkpoint.md). Resume with [sorting](sorting-tree.md) and [component balancing](balanced-tree.md). The unresolved comparison is between variance lost at many levels and the single bound on competing shifts. The finite obstruction at order eight rules out the simplest lossless rule.

Let $S_k$ contain zero and all $2^a3^b\le 2^k$ reduced modulo $2^k$. Write $|X|_0$ for the fraction of the group occupied by $X$. The working target from [Davis's cyclic reduction](https://itsdavis.com/solved-conjectures/docs/erdos-essential-component-research/) is a constant $c>0$, independent of $k$, such that every set of density $x$ satisfies
$$
 |X+S_k|_0-x\ge c\,x(1-x).
$$
A positive answer would follow from this bound. For a negative answer, a sequence of half-sized sets with boundary tending to zero would suffice by the cyclic reduction. No such sequence has been constructed. The [trimmed example](thin-strip.md) omits genuine shifts.

## Global approaches

[Boundary recurrence](boundary-lift.md) computes the next expansion constant by testing coherent subsets of a projected boundary.

[Coherent transport](coherent-transport.md) reduces lifting vertex expansion to minimizing flow through one disjoint block.

[Positive local mass](local-mass-rigidity.md) extends the obstruction to approximate couplings on arbitrarily large supports.

[Rigidity of permutation comparisons](tile-rigidity.md) controls arbitrary couplings on fixed-length signed sums using a unit equation theorem.

[Permutation comparisons](shift-tiles.md) add shifts supported by a common list of translated copies.

[Midpoint additions](midpoint-growth.md) retain shifts that exchange the two translated copies.

[Adaptive words](adaptive-words.md) permits different projection endpoints after each low-bit prefix.

[Two ends](window-profile.md) bounds the window error by the expansion constants of the outer groups.

[Restricted words](window-words.md) bounds the points lost by confining every step to the same binary window.

[Local rank obstruction](rank-obstruction.md) shows that separating many incoming edges needs information beyond one destination.

[Simultaneous rank comparisons](rank-compare.md) bounds the mass of transported labels outside the span of active incoming labels.

[Comparing translates](translate-sort.md) keeps all original shifts in both children.

[All path lengths](compressed-paths.md) shows exactly why sorting the complete distance table can still lose the carry information needed for a proof.

[Half-turn transport](half-transport.md) gives a cut-selected quotient with two explicit corrections to the sorted loss.

[Connected integer lift](flat-support.md) and [exact support checks](check_flat_support.py) for prioritized tight flows.

[Prescribed flow totals](flow-marginals.md) allows an arbitrary feasible transport to be replaced with one satisfying the local inequalities without changing its mass on each connected label component.

[Local flow](local-flow.md) gives a pointwise differential inequality for every displacement and bounds the weight carried by any group of mutually incompatible consecutive labels.

[Tight flow](tight-flow.md) weights the rises at maximum variance. The total weight equals the group order times variance. A commutator identity limits how much outgoing weight can disappear along each word and how often weighted pairs fail to make a tight square.

[Rise matching](rise-matching.md) lifts both child matchings together and counts unused vertical edges. [Thinning](thinning-tree.md) controls both removed rises and differences between child gains.

[Balanced reordering](balanced-tree.md) can lower the loss in the binary tree, sometimes to zero. It specifies which components must move together, when a variance increase is impossible by integrality, and what correction the competition argument needs after reordering.

[Binary sorting](sorting-tree.md) gives exact accounts of the variance and the competition between maximizing shifts over the entire projection tree. The total competition is bounded independently of the number of levels. The missing comparison is whether the variance forces large competition for some common test.

[Switching places](mixed-path.md) strengthens the separate estimates below. Rapid decay now forces simultaneous failure of the binary, ternary and real auxiliary bounds over whole ranges of shared parameters. The remaining logarithmic loss allows slow decay.

[Arbitrary binary blocks](block-fold.md) preserve depth and project all labels divisible by the initial power of two. The variance contributions of disjoint consecutive blocks add exactly. Either side of every cut can be tested with the same original optimal set.

[Window projection](window-fold.md) controls all eligible subintervals in one realization. The cost depends on high-frequency variance at the chosen length. Its complementary obstruction involves small real frequencies with high character order.

[Interval projection](interval-fold.md) compares partitions with nondivisor lengths. [Packing intervals](dense-intervals.md) preserves almost all the deficit in the lower bound with a sublinear change of depth for many prescribed differences of smooth sums. The next target is a simultaneous obstruction at these orders.

[Single-place estimates](single-place.md) give the earlier conditional inverse-square-root logarithmic bound under any one of the three auxiliary hypotheses. Faster decay forces failure at all three places separately.

[Occupancy projection](occupancy-fold.md) gives a simultaneous bound without comparing expansion constants. The projected deficit stays within a constant factor while a positive fraction of the original variance survives. Repeated loss of variance remains possible.

[Weighted projection](weighted-fold.md) controls the entire block of any fixed polynomial number of binary levels in $1/h$ at depth one with relative loss at most $h^{1-o(1)}$. All projected shifts are retained. The argument does not yet span a block where the fiber expansion is comparable with the full expansion.

[A common cube](private-cube.md) gives an additive version of the pattern obstruction. If symmetric expansion stays positive there are order $R$ assigned smooth directions, and every subset sum realizes its own pattern with a gap of order $R$. The construction permits signed boxes with a tradeoff in dimension.

[Random shattering](random-shattering.md) locates these drop patterns on polynomial-size samples. [Separated drops](separated-drops.md) requires a gap between the two kinds of points at a prescribed threshold, still under the symmetric expansion hypothesis.

[Large-drop patterns](drop-patterns.md) tests whether a difference between directed and symmetric expansion requires high VC dimension. It gives a conditional shattering bound of order $1/h$ at some threshold. Neither the symmetric gap nor an exclusion of those patterns is proved.

[Subset sums of slopes](slope-cube.md) allows a growing list of arbitrary smooth bases in range, with one common set for all ratios of nonempty subset sums. It also gives an entropy lower bound on the number of multiplier labels required by this method.

[Sparse slopes](sparse-slopes.md) now includes the map $x\mapsto x+X^ix$ together with both component slopes, for a chosen smooth base $X$ with large gaps between its powers. Multiplicities matter when the labels satisfy product identities.

[Combining multiplier tests before rounding](product-union.md) separates the cost of projecting from the number of labels. A fixed factor between the expansion minimum and the two shorter-order minima suffices. The collision argument can tolerate exponentially growing second moments.

The current global approach uses [a matching on singleton classes](deck-matching.md). For maximum independent sets, the graph of all projected conflicts has a perfect matching between two copies of its vertex set. The remaining difficulty is converting fractional choices into compatible quotient vertices without a loss at each scale.

Another route is [projection before dilating](projected-affine.md). [Weighted prime exponents](weighted-slopes.md) allow all positive rational slopes of height at most $h^{-c}$ for $c<1/3$, combined with smooth factors whose exponents reach any fixed power of $1/h$. Every inverse branch is included. It remains to exclude such sets when the exponent range is short compared with the group dimension.

[Deck paths](deck-paths.md) and [Plünnecke routing](plunnecke-paths.md) give disjoint paths after changing the endpoint pairing. The resulting projection loses at most a factor $1+1/m$ in the reflected deficit at depth $m$. This controls $O(m)$ binary levels, leaving the case of many more levels open.

## What happened to the factor $J$

The local loss has matching bounds in these drafts. [Saturation](saturation.md) originally cost $J$ detection indices. [The eightfold lift](root-saturation.md) brings this down to $\sqrt J$. [Paired frequencies](paired-frequencies.md) and the [extra starting points](cross-classes.md) rule out any smaller order even with simultaneous comparisons at depth three and the actual distance truncated at two. These examples have a large **global** boundary. [The strip estimate](strip-bound.md) leaves a factor equal to the smaller full expansion constant.

## Equivalent ways to finish the global proof

[Simultaneous profiles](profile-fold.md) gives a multiscale projection for the graph formulation. The coefficients allow a loss upon iteration, so this does not establish a uniform gap.

Each row gives a sufficient target for a positive answer. An unbounded violation of a size bound, or a gap tending to zero in the first row, would give a negative answer. Here $L=2^k$.

| Formulation | Uniform target | What is missing |
|---|---|---|
| [Reflected graph](half-graph.md) | Keep independent density below $1/2-c$ for edges $x+y+1\in S_k$, including loops. | [Quarter-turn rounding](quarter-fold.md) still loses density on one-point classes. |
| [Forbidden sums](forbidden-sums.md) | Show $\#A=O(L)$ if $A\subseteq\mathbb Z_{\ge0}$ and $A+A+1$ avoids the semigroup generated by $L$ and every $L+2^i3^j$. | [Tail matching](tail-hall.md) gives an exact excess formula. The maximum is $L/2$ through 8,192. [Parity conflicts](parity-conflicts.md) show why general odd-cycle deletion bounds cannot complete induction. |
| [Core partitions](cores.md) | Bound the largest partition simultaneously core for those generators by $O(L^2)$. | Taking every semigroup gap can miss the maximum even at $L=4$. |
| [Tilted windows](tilted-windows.md) | Bound the standard deviation of $F(x)+x/L$ over a period when $F(x+L)=F(x)-1$ and $F(x+s)\le F(x)+1$ for all smooth $s$. | The projection still has an additive error. |

For the graph formulation the precise missing step is to show that after any sufficiently small deletion symmetric under $x\mapsto-1-x$, some surviving $x$ and its reflection are mutually reachable by directed smooth steps. Controlling just one direction is insufficient. The different formulations do not give independent evidence for a solution.

## Further tests

* [Signed digit patterns](digit-patterns.md) gives a VC dimension bound, but [the pattern barrier](pattern-barrier.md) shows the unedited dimension is always logarithmic. Similar translates give a different numerator for the earlier Gaussian test.

* [Gaussian rounding](gaussian-converse.md) would give a negative answer from digit arrays with $o(H^2/\log H)$ detections. No such sequence is known here.
* [Mixed pairs](mixed-pairs.md) gives a cut and cycle constraint on a strict record. The bound weakens with the difference of successive minima.
* [Relative flow](relative-flow.md) and [the sharper prefix estimate](sharp-prefix.md) bound rare shifts and paths. [Connected words](connected-words.md) and [the lattice result](all-labels.md) allow the starting point to change during replacements.
* [A common position](common-position.md) and [block sums](block-sums.md) give a single completion for almost all the weight on feasible prefixes. The proportion of compatible pairs of independent blocks remains uncontrolled.

## Research map

| Route | Main drafts | Remaining gap |
|---|---|---|
| Full dyadic problem | [Affine maps](affine.md), [rational slopes](rational.md) | Find one fixed coefficient bound that forces expansion for the directed relation, allowing every inverse branch. |
| Small sets | [Distance](distance.md), [exponential thinning](exponential.md) | Rule out slow growth at densities exponentially small in the inverse expansion ratio. |
| Prime powers | [Long multiplier intervals](long-dilates.md), [orbit labels](orbit-code.md) | The fixed labeling is close to independent only for words short enough to fit in the starting point. The entropy argument gives no contradiction. |
| Projections | [Three vertex problems](vertex-corners.md), [conditional estimate](vertex-distance.md) | Uniform expansion in the three smaller problems is unproved. Even assuming it, the resulting bound decays with $k$. |
| Arithmetic | [Packing](packing.md), [averaging](averaging.md), [transfer](transfer.md) | The proposed digit estimate needs independent review and loses a factor across scales. |
| Transport | [Initial lifting](lift.md), [full neighborhoods](full.md) | Nearby restricted predecessors can coexist. The comparison alone does not rule this out. |

The [detailed checkpoint](checkpoint.md) indexes the other drafts, earlier approaches, test counts and cloud runs. The work draws on [Cinna Davis](https://itsdavis.com/solved-conjectures/results/erdos-1146-expansion/subspace/), [Javi Lopez](https://github.com/Javilop/erdos-1146-digit-changes) and [Víctor Gómez](https://github.com/machbel/erdos-1146). Each draft lists the inputs used.

## Verification and publication status

The Python scripts check finite examples. Run them individually from this directory with assertions enabled, for example `python -B check_relative_flow.py`. No test establishes a uniform asymptotic result. Before making any priority claim, independently audit a complete argument and repeat the prior-art search. The research branch contains working drafts only.

## Archive provenance

All 181 research files in this directory match the saved December 30 OpenAI Codex work from [checkpoint 4f8b421](https://github.com/TeranUpchurch/erdos-swarm/commit/4f8b421b6e46978e31cbad42b4964df9a6cf3f32). The [earlier experiment source files](../experiments/) and [inactive historical CI configurations](../compute/) are preserved separately; the original research and compute branches remain available to reproduce the exact CI runs.

Source update (2026-12-31): [Davis digit-change and expansion results](davis-source-update-2026-12-31.md), including limitations and attribution.
