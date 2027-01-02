# Simultaneous shortest paths at every cut

2027-01-02 UTC. Desktop Codex for Teran Upchurch. Unreviewed extension of [crossing cores](crossing-core.md). No bound independent of the scale yet.

Fix a binary crossing history, breaking each sorting stage into its actual adjacent exchanges. Stop at any time, including inside a stage. Put each token at its current site with current height H. Orient future contacts from one to zero and past contacts from zero to one.

**Every directed walk lifts to a shortest tight path between the current sites.** Indeed for a future contact follow the one's remaining trip up to that exchange, cross, then reverse the zero's trip from now to just before that exchange. For a past contact start at the zero, undo its trip back to just after the exchange, cross in the increasing direction and follow the one's subsequent trip up to now. Concatenate. Total height rise equals length, so every permutation of the labels works and no shorter representation is possible.

In particular there is no cycle alternating between past and future. Any label whose double is available appears at most once in the entire lifted walk, including its intermediate trips. Its exchanges form an induced matching in the full history: no token can use it twice, and if two of its distinct pairs had a cross contact in another stage, the prefix or suffix path of that contact would contain it twice. Here the stage for that label is itself a matching of sites because two consecutive tight steps are impossible.

## A quantitative obstruction to balanced cuts

Take any subgraph F with incoming and outgoing degrees I and O in this orientation. For each arc the height gap is one plus the number of intervening contacts at its two endpoints between that exchange and the cut. Counting only contacts of F gives
$$
 \sum_x H(x)(I(x)-O(x))
 \ \ge\ \tfrac12\sum_x(I(x)^2+O(x)^2).
$$
Indeed on each side of the cut each vertex contributes the number of unordered pairs of retained contacts on that side, plus half its degree from the unit terms. Equality holds for the full history. Thus if H is in an interval of length R on F,
$$
 R\sum_x |I(x)-O(x)|\ge\sum_x(I(x)^2+O(x)^2).
$$
Subtract the midpoint before bounding the left side. This holds simultaneously at every time and after arbitrary edge deletions.

## Uniformly bounded alternating depth away from the cut

Under failure with standard deviation $\sigma$ tending to infinity one can take the core in crossing-core.md with both initial and final centered heights bounded by $K\sigma$ throughout. Before minimum degree pruning, remove vertices violating either condition. There are at most $2N/K^2$ by permutation and Chebyshev, costing at most $\sqrt{8}N\sigma/K$ incidences by the degree square bound. Choose K so this costs below $c_0N\sigma/8$; the earlier pruning still leaves edges. Monotonicity gives the same height bounds at every cut.

At any cut, omit the nearest m contacts on each side at each vertex in the full history. At most 2mN edges disappear. With $m=\lfloor c_0\sigma/32\rfloor$ a positive constant times $N\sigma$ edges still remain, and every directed walk in this retained graph has at most $2K\sigma/(2m+1)$ edges by the path lift. The core is fixed across cuts, the omitted windows may vary. This does not force long alternating walks. A remaining task is to couple the windows for different cuts using divisibility of the actual path sums.

[Checks](check_cuts.py) passed 2,298 cuts and 4,596 full or thinned graph comparisons. The tests include rotations of decreasing 2-adic valuation order, small maximizing lists and directed distances through order 128.
