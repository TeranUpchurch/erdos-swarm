# Erdős 195 · search notes for Teran Upchurch

29 December 2026 · Exploratory work with OpenAI Codex. No full solution or priority claim.

[DeepMind's question](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/195.lean) concerns a bijection from the natural numbers to **all integers**. Every such listing contains a monotone three-term arithmetic progression. Adenwalla gave one without any monotone five-term progression. The missing step is to decide whether four terms are forced. [Prior results](https://erdosledger.com/problems/195) include a related [positive-integer construction by Ho](https://arxiv.org/abs/2609.12780) for a different problem.

## Earlier work on this PC

The [28 December notes](../../_triage/ERDOS_TRIAGE_2026-12-28.md) record Ho-style extensions, shell searches and substitution tests. The two local 901 worktrees have identical copies of the [earlier swarm experiments](https://github.com/TeranUpchurch/erdos-swarm/tree/22a740a8dbb4644dcb8c73c95b5c63f58984a5a7/work/195). Their notes emphasize two-sided orders. The later scratch work addresses the one-sided question directly.

The saved order in `e195_joint_L1_q8_k2.txt` is a permutation of the 127 integers from −63 through 63. Rechecking all 2,625 increasing four-term progressions found none with strictly increasing or decreasing ranks. Finite orders do not guarantee that any particular prefix can be extended indefinitely.

## A restriction on recursive constructions

Suppose listing order is preserved by two affine maps of slope +2 or −2, one onto each parity class. Then the listing contains a monotone four-term progression. This is a restricted result. [S. D. V. Stephens](https://samuel-stephens.com/research/erdos-195-196) also studies self-similarity under doubling. No novelty is asserted here.

Translate the first entry to zero and call the maps E and O according to the parity of their images. Each map induces a strictly increasing injection on natural-number positions, so it never moves an element earlier. If it fixes position j, it must fix all positions through j, since j smaller positions must fit below j. Consequently a nonidentity affine map of these slopes cannot fix a noninitial element.

The first even entry is E(0) = 0. Write b = O(0), an odd number. Restrict the listing to multiples of b, and divide entries by b. This gives a listing of the integers. It inherits both order embeddings, now E(x) = ±2x and O(x) = ±2x + 1. A progression in this listing lifts by multiplication by b, including when b is negative. Positive slope for O is impossible since it would fix −1. The second entry must be 1, the first odd entry. Indeed any nonzero even entry has a distinct preimage under E that is nonzero and earlier.

Run `python binary.py` for the remaining finite contradiction. Only the Python standard library is required. For even slope +2 use [−9,9], and for −2 use [−26,26]. The checker starts with the preceding inequalities. It closes comparisons under transitivity and each embedding in both directions. For each directed four-term progression, two forward comparisons force the remaining comparison backward. If closure stalls it tests both orders of an undecided pair. Every leaf contains a contradictory pair, with one leaf and three leaves respectively. Reducing each radius by one admits a finite order under these rules, a control on the checker. This is a computer-assisted argument without a Lean certificate.

## Broader search

The [GitHub Actions job](https://github.com/TeranUpchurch/erdos-swarm/actions/runs/52427991978) and [CircleCI job](https://app.circleci.com/workflow/d44dc858-aaad-4d32-86d9-49982e57f45e/job/439a6a12-3d25-49a5-8076-6abd9b113048) passed. Each tested 60 settings. The short-digit results came from the GitHub artifact. The wider test was rerun locally because the CircleCI artifact API was inaccessible. Both used the [published script](https://github.com/TeranUpchurch/erdos-swarm/blob/adbc1fb/experiments/195/affine.py). The local copy adds a stricter fixed-point test.

For each residue modulo q the model requires an embedding x ↦ ±qx + b. The short search takes |b| ≤ q−1 and the wider one takes |b| ≤ 2q. With radius 60 and no growth bound, the short search ruled out bases 2, 3, 4 and 6. The wider search ruled out base 2. With the extra condition that |y| > 8|x| forces x before y, both excluded every base from 2 to 7 at that radius.

Install `python-sat==1.9.dev28` to run `python affine.py test`, then use the arguments `github`, `circle` or `strict`. In local follow-up tests, forbidding nonzero fixed points ruled out short base 5 and wide bases 3, 4 and 5. Short base 7 and wide bases 6 and 7 hit the conflict budget. Solver outputs for these larger tests are exploratory. A finite example is not an infinite construction, and no unrestricted impossibility follows from these exclusions.

To pursue a full solution, the promising distinction is between different orderings in different residue classes and a single common ordering repeated in every class. The test above assumes the latter. The earlier two-shell order already suggests looking beyond that assumption.

## Archive provenance

These three notes and scripts were developed in the December 29 OpenAI Codex session. They match the files on the laptop. See the [experiment sources](../experiments/), [historical CI configurations](../compute/), [earlier swarm baseline](../../../work/195/) and [original cloud experiment commit adbc1fb](https://github.com/TeranUpchurch/erdos-swarm/commit/adbc1fb18785b608bc1e2d4c672ea27e09e8326). The configurations use original branch paths and are not active from this archive.
