# A direct common ceiling below 5/28

2027-01-02 UTC. Desktop Codex for Teran Upchurch. Unreviewed proof. For every integer variance maximizer at smooth order at least 32, there exists a single tight flow with all three internal directions priced in
$$
 [1/8,77/432].
$$
This sharpens [four maps](four-maps.md), using a direct finite argument instead of near equality.

## Comparison

Use the cuts and counts of [fractional repair](clique-interval.md). With t the mean block count P, put $m=\min(t,4-t,1)^2$. Use the new four maps with probability $2m/7$, otherwise the [direction repair](direction-prices.md). Use the same outcome on all blocks. The output W is admissible and preserves the sum of $g=f-1_A$ in expectation in each block. For each block let
$$
 L=4\mathbb E\sum_{x\text{ in block}}(g(x)^2-W(x)^2),\qquad
 Z=\sum_{x\text{ in block}}(W(x)-g(x)).
$$
Both are invariant under adding a constant to the input (L by expectation). From maximality, expansion of the variance and Jensen over order-32 slices,
$$
 32H\ge\mathbb E_B[P(4-P)+(P-t)^2-L]
 -\mathbb E_{\rm slice,outcome}(\sum_{B\text{ in slice}} Z)^2/64.
$$
Indeed the cut density is t/4, and the global change of mean from g to W is the mean block Z divided by four.

For target ceiling $1/8+\eta$ we need $32H\ge\mathbb E_B[C-(1+8\eta)rs]$. On an active block subtract the entering count via the exact formula in fractional repair. Thus the cost to bound by $8\eta\sum rs$ on one slice is the sum over active blocks of
$$
 L-\min_{r\le p\le4-s,\ p\text{ integer}}\{r(4-p)+sp+(p-t)^2\},
$$
plus the expected square of the sum of Z divided by eight, less the inactive credits described below. For the old repair $L=8rs/(r+s)$ and the sign reversal from its membership change disappears after squaring.

## Inactive blocks

Inactive flat g blocks need no credit. At an inactive nonflat block g has range one. Both repairs have zero L. Its old Z is zero and the new vector of Z is $(b,-b,0,0)$ with b one or two. Its credit $P(4-P)-C+(P-t)^2$ is at least m: at P zero or four this follows from the square, and otherwise equality of C with all outside-inside pairs would make g flat. If j such blocks occur and d denotes the difference between the active Plus and Minus totals of Z, the extra new square penalty is at most $(jd+2j^2)/8$ since d is nonnegative. After deducting jm the bound is convex in j, so only zero and the number of unused blocks need testing. Without any active block it is nonpositive by the choice of mixture.

## Exact test

[Checker](check_mixed_prices.py) uses the [order-32 enumeration](prices32.md). The four-site table checks that the new vector and loss are determined by each recorded active type. After division by eight and by the number of leaving edges, 381 distinct parameter lists suffice. The active minimum changes formula only on half-integers, by differences of consecutive integer costs. On each half-unit interval the complete bound is quadratic, since the t-dependent credit is common to both repairs. Three exact evaluations recover each quadratic. The endpoint and interior vertex tests give maximum $23/432$ for the extra price. This proves the claim by the capacitated cut criterion. The comparison does not establish uniform variance or exact prices.
