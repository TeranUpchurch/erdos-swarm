# Equal ceilings from order 32 onward

2027-01-02 UTC, desktop Codex for Teran Upchurch. AI-assisted,
unreviewed. In [direction prices](direction-prices.md) all three
directions can simultaneously have floor $1/8$ and ceiling
$55/288$ when $N\ge32$. The negative direction no longer needs
a larger ceiling. This does not yet fix exact weights.

Use slices of order 32 instead of 16 in Jensen's inequality.
The local height $g=f-1_A$ has forward increments at most one
on $S=\{1,2,3,4,6,9,12,18,27\}$ in slice coordinates.
Write $D$ for directed distance from zero by these steps.
List every ordered pair $(x,y)$ in one four-point block with
$g(y)=g(x)+2$. These pairs encode exactly the active rectangles.
For any two such pairs $(x,y),(u,v)$,
$$
 g(u)-g(x)\le D(v-x)-2.
$$
Thus opposite inequalities must add to a nonnegative bound,
and no directed cycle of these bounds has negative total.

[Exact checker](check_prices32.py) works as follows.

* Translate by an even residue to put the even minimum at zero.
  Normalize each parity separately since only differences within
  its blocks are recorded. Within either parity the available
  steps after division by two include the previous order-16
  family. Enumerate those normalized lists, keeping their ordered
  gap pairs. Include every odd offset for the second list.
  Rotations preserve direction counts and the shared decision
  rule. No identification by reflection is needed.
* Reject opposite inequalities with negative sum. Test the
  remaining difference inequalities by relaxing from zero.
  With $n$ pairs and no negative cycle a cheapest path from
  an added zero-cost source needs at most $n-1$ further edges,
  so a strict change on pass $n$ is impossible. These checks
  need only be necessary. Extra accepted patterns are harmless.
* For each of the 1,632 retained ordered pairs of price patterns,
  use the same 24 shared states across all eight blocks.
  The variance term after multiplying by eight is now
  $\mathbb E(\sum Z)^2/8$. The largest required extra capacity
  per leaving edge is $19/288$. There are at most three negative
  quarter gap pairs in a slice, also confirming the earlier
  incompatibility of a triple and a double on opposite parities.

Run with Python assertions enabled. The local bound discards
the variance of block occupancy and minimizes each block cost
independently. Neither simplification proves sharpness.
