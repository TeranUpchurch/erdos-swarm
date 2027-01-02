# A binary crossing graph covering all chain lengths

2027-01-02 UTC. Desktop Codex for Teran Upchurch. Unreviewed proof draft.

Suppose the maximal variance V is unbounded and put $\sigma=\sqrt V$. Then for every sufficiently large such scale, **every order of the labels** produces a simple bipartite crossing graph with a nonempty core of minimum degree at least $c\sigma$. At every retained edge, the original sites and the final sites give two oppositely oriented tight paths of lengths between $c\sigma$ and $C\sigma$. The constants are absolute. This is necessary for failure, not an exclusion.

## One binary pass

Fix an integer maximizer f and put one token at each site, colored one if its initial height is strictly below the mean and zero otherwise. Sort these bits on the tight chains once per label in any order, performing adjacent 10 to 01 exchanges only. By [chain sorting](chain-sort.md) the final ones form an upper set. Each one advances by a tight step at each exchange and each zero retreats by one. Consequently a pair can cross only once. Record a graph on the original tokens with one edge per crossing.

Write h for the centered height. By [pressure](tight-flow.md), the sum of h at the final ones is nonnegative. At the start it is minus half the sum of absolute heights after centering. Each crossing increases this sum by one, so the number M of edges satisfies
$$
 M\ge N\mathbb E|h|/2\ge c_0 N\sigma
$$
for $\sigma\ge1$. Indeed [tail control](tail-prices.md) gives $\mathbb E h^4=O(\sigma^4)$ by summing over successive bands of width $8(1+\sigma)$ starting two such standard-scale units from the mean (start at $2(1+\sigma)$). Hölder gives $\sigma^3\le\mathbb E|h|\sqrt{\mathbb E h^4}$.

## Two path certificates at each edge

For a one a crossing a zero b, let i,j count their earlier exchanges, and p,q their later exchanges. Follow a's prefix, the crossing step, and b's reversed prefix. This gives a tight path of length i+j+1 from the original a to the original b. Using b's reversed suffix, the same crossing step, then a's suffix gives a tight path of length p+q+1 from the final b to the final a. Tightness proves shortest length and permits every reordering. The prefix labels are from earlier stages or the current one, the suffix labels from later stages or the current one.

Writing D for degrees, summing either length over all crossings gives exactly half the sum of squared degrees by counting ranks at each vertex. Also
$$
 \sum D^2=\sum_x(h(\mathrm{end}(x))-h(x))^2\le4N\sigma^2
$$
by monotonic motion and the final permutation. In particular $M\le N\sigma$.

## Pruning

Set $r=\lfloor c_0\sigma/8\rfloor$. Discard edges incident to a degree above $16\sigma/c_0$, costing at most $c_0 N\sigma/4$ edges by the square bound. Also discard the first and last r incident edges in the original chronology at every vertex, costing at most 2rN. Repeatedly delete vertices of remaining degree below r, losing at most rN more edges. Edges remain. On them all four ranks i,j,p,q are at least r and bounded by the degree cutoff, as required. The path certificates use the original histories, including deleted edges.

[Tests](check_crossing.py) passed 209 schedules and 2,111 crossings including directed distances through order 128. Next exploit the freedom to prescribe stage order, for instance by decreasing 2-adic valuation. On a prefix path a unique label occurrence of minimum valuation fixes the valuation of the initial difference. Repeated occurrences and ties need control. No uniform bound on the core has been proved.
