# Exact projection to differences of endpoints

Research draft for Teran Upchurch with OpenAI Codex. This leaves the chain of divisors. The [reflected graph](half-graph.md) makes it possible to project onto **all** intervals with two low-cost endpoints simultaneously. The cost is two extra summands for smooth endpoints, regardless of how many intervals are used.

For any integer $L\ge1$ write $D_m(L)$ for one minus twice the largest independent density in the graph $x+y+1\in mS_L\bmod L$, including loops. Put $S_N=\{0\}\cup\{2^i3^j\le N\}$. Work on representatives $[0,N)$ of the original group. For an independent set $A$ at depth $2r+1$ put
$$
 F(b)=b-2|A\cap[0,b)|.
$$
For **every** $0\le a<b\le N$ belonging to $rS_N$ as integers,
$$
 F(b)-F(a)\ge (b-a)D_1(b-a). \tag{1}
$$
Here and below intervals are half open for their contents. To prove this put $L=b-a$. The translated restriction $(A\cap[a,b))-a$ is independent in the smaller graph. Indeed if two local representatives have sum plus one congruent to $s\in S_L$, that sum lies in $[1,2L-1]$, so is either $s$ or $L+s$. Adding $2a$ gives either $2a+s$ or $a+b+s$, both forbidden at the original depth. This includes the cases $s=0,L$.

Thus for a maximum original set, every increasing partition $0=a_0<\cdots<a_j=N$ into such endpoints satisfies
$$
 \sum_i (a_i-a_{i-1})D_1(a_i-a_{i-1})\le N D_{2r+1}(N). \tag{2}
$$
There is no averaging over offsets and no error per interval. By filling in gaps this applies to disjoint subfamilies too, or to fractional families of intervals of total weight at most one at each site. For the latter, order all eligible endpoints. On consecutive gaps the increments of $F$ are nonnegative by (1). Sum the weighted inequalities and bound each gap multiplicity by one.

In particular along dyadic orders with $h_k\to0$, for every $r=o(1/h_k)$ all these partitions have weighted mean deficit $O(rh_k)$ by the half graph. The same set $A$ witnesses all the restrictions. This produces actual reflected independent sets even at odd and composite orders. A positive lower bound on the weighted mean for any choice of partitions at fixed $r$ uniformly in $k$ would suffice.

## Preserving extra depth on a regular grid

For an interval of length $L$ starting at $a$, suppose for every $-(m-1)\le j\le1$ the residue of $2a+jL$ modulo $N$ lies in $tS_N\bmod N$. Then
$$
 F(b)-F(a)\ge L D_m(L)
$$
for any original set independent at depth $m+t$. Indeed the correcting integer $j$ for a local edge sum $s\in mS_L$ is in that range because $1\le s+jL\le2L-1$. Thus even negative corrections are accounted for. For $N=2^k$ and $L=N/2^d$ the condition holds on each aligned interval with $t$ equal to the maximum length needed to express an integer below $2^d$ by positive smooth summands. Multiply the summands by $L$. Hence $D_{m+t}(N)\ge D_m(L)$.

This regular-grid inequality can also be obtained by correcting lifts in residue classes. The new flexibility of (1) lies in nondivisor lengths, for instance consecutive gaps between all smooth numbers. A partition can only force a contradiction if some smaller orders carry enough deficit. Iterating the first inequality without controlling the change of depth does not prove this.
