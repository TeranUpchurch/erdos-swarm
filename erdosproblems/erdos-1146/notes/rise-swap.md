# Swapping a rise component forces a doubled square or a wrap

2026-12-31, desktop Codex for Teran Upchurch. AI-assisted draft,
unreviewed. Uses the components from [flow marginals](flow-marginals.md).
This works for every realizable height multiset, so one can impose
the conclusion at a [variance maximum](tight-flow.md).

On the cyclic group of order $N$, among integer functions with a
fixed multiset of values and $f(x+t)\le f(x)+1$ for $t\in S$,
choose the lexicographically largest list in standard residue order.
For every nonzero $s\in S$ with $2s\in S$ modulo $N$, put
$B_s=\{x:f(x+s)=f(x)+1\}$. Join points of $B_s$ by undirected
edges whenever either direction is a tight step. Write $c_s$
for its component count and $w_s$ for the number of $x\in B_s$
with $x+s\ge N$ in standard representatives. Then
$$
  2(c_s-w_s)_+\le |B_{2s}|.
$$
In fact every component $C$ either has $\min(C+s)<\min C$ or
contains two points $x,y=x+s+t$ at respective heights $a,a+1$,
where $t\in S$, $2s+t\notin S$ and $x,x+t$ are in a common
component of $B_{2s}$. Those two points of $B_{2s}$ are distinct
and disjoint across the components charged for a fixed $s$.

Indeed $B_s$ and $B_s+s$ are disjoint by the shortcut $2s$.
A tight predecessor of $x\in C$ is in $C$ by commuting its step
with $s$. Dually $C+s$ contains all its tight successors. Swap
the heights by adding one on $C$ and subtracting one on $C+s$.
This preserves the multiset. A violation can only be an originally
flat edge from $x+s\in C+s$ to $y\in C$, with step $t$.
Then $f(y+s)=f(x)+2$, so the two paths using $2s,t$ in either
order are tight. In particular $x$ and $x+t=y-s$ are adjacent
in $B_{2s}$, and $2s+t$ cannot be a step. The charged points
are in $C$ and $C-s$, respectively, proving disjointness since
$B_s$ and $B_s-s$ are disjoint. If there is no violation the
first changed entry must decrease by lexicographic maximality.
This gives the wrap alternative and finishes the count.

[Small checks](check_rise_swap.py) verify all leaders of maximizing
multisets for the original shifts through order 16. The order-16
leader has seven blocked component tests and one free test across
eligible labels. The estimate counts components, leaving large
components uncontrolled. Next ask whether a blocked swap can be
propagated through its doubled square while preserving the multiset
and forcing many *distinct* obstructing squares inside one component.
