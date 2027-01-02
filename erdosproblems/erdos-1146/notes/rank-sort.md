# One rank budget for many unit-swap stages

2027-01-02 UTC. Desktop Codex for Teran Upchurch. Unreviewed partial proof. Use the schedule and integer auxiliary list of [equal-length replacements](dilation-sort.md), restricting attention to stages up to 3N/4. These stages need not be consecutive.

Give each label t any fixed vector over any field. At a site x let A(x) consist of the tight outgoing labels with strictly decreasing auxiliary value. The budget is the sum over sites of the dimensions of the spans of A(x). One may omit labels by giving them zero vectors.

**Claim.** The budget never increases. At any unit-swap stage s above, charge one for each swap from x to y=x+s such that the vector of s is outside the span of the active labels at y immediately after the stage. Total charges over the schedule are bounded by the initial budget.

## Swap proof

Write v,z for the lists before and after, A,B for their active sets. Every tight drop is at most one, and there is no strict inversion at distance two or more on an s-chain at the unit-swap stages. For a swap with v(x)=a, v(y)=a-1 we have
$$
 B(x)\subseteq A(y),\qquad B(y)\subseteq A(x)\setminus\{s\}.
$$
Indeed t in B(x) forces z(x+t)=a-2 while v(x+t) is at least a-1. So x+t swapped with y+t, which had value a-2. For t in B(y) the parallel tight square exists by commutativity. Now v(x+t) is at most z(y+t)=a-1. To see this, if y+t moved down, compare x+t to its second successor before sorting. Otherwise use the ordinary adjacent comparison after sorting if x+t stayed fixed or rose, and the swap itself if x+t fell. Thus t was active at x. Label s is ordered after sorting. These inclusions prove the rank charge on the two sites together.

Partition unswapped sites into consecutive blocks of equal v within each chain. On each block the B sets decrease by inclusion since a tight comparison at the right propagates left, and z is ordered on the parallel chain. Each label occurs at most as often as before. Indeed any newly active t at a fixed x with value a requires x+t to swap down from a to a-1. Hence the parallel edge x to x+s is tight, with v(x+s) at most a by the unit drop on t. It is at least a because x did not swap. This neighbor is fixed as well, since swapping forward would give a length-two inversion from x. It loses t, giving an injective payment inside the block.

## General stages and nested sets

For arbitrary chain sorting, group sites on a chain by a common value a before and after (the two groups may occupy different positions). The output active sets in that group are nested by the same leftward propagation. If t occurs at the jth such output position, at least j input sites of that value had t active. Indeed, at chain rank i the target has sorted value a-1. By [aligned ranks](chain-sort.md) at least i source positions have corresponding target input at most a-1. Their source inputs are at most a by unit drop. At most i-j are below a. This proves the multiplicity bound, also applicable at non-unit stages.

For either nested-set comparison, replace any two incomparable input sets by union and intersection. This preserves multiplicities, never increases the sum of ranks by submodularity, and increases the sum of squared sizes, so terminates at nested sets. These dominate the outputs term by term. This completes the proof.

## Scope

[Checker](check_rank_sort.py) uses the binary digits of t as a vector over the field of two elements. All 47,412 swaps were charged over 34,938 small stages on maximizers, including 398,468 fixed blocks. This choice does not always charge every swap. Testing directed distances from zero at order 32 over cyclic rotations of the small-label order followed by descending middle labels charged only 178 of 184. The missing step is a bounded initial budget per site that captures enough of the cost, including the large-label stages.
