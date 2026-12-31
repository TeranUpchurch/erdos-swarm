# A matching that lifts through both children at the same time

Research draft for Teran Upchurch with OpenAI Codex. This changes [the sorting test](sorting-tree.md) to permit arbitrary choices of shifts on individual edges, subject to matching constraints. The local statement uses only that shifts act by bijections on the two lifts of each pair.

Take an integer $g$ on order $2D$ with forward increments at most one for all labels, including the deck step $D$. Write $l,u$ for its sorted children at order $D$. In the bipartite graph with a source and target copy of each point, retain edges $x\to x+s$ for which the value rises by one. Let $M(g)$ be the maximum matching cardinality. An index can occur once in each copy. Either child can use any subset of projected shifts. Then
$$
 M(g)\ge M(l)+M(u). \tag{1}
$$
Even if the labels used at different sites are unrelated, the matching counts can be carried up the tree. The actual edge pairing may change.

## Lifting at one height

Partition the matching problem by threshold $h\in\mathbb Z$. Use all sources with value below $h$ and targets with value at least $h$, joined by the allowed labels. Because a rise is at most one, the endpoints used have exact heights $h-1,h$. Consequently different thresholds cannot interfere on either side.

At fixed $h$ superimpose arbitrary child matchings on the same quotient vertices, retaining their two colors and counting parallel edges separately. Each connected component containing edges is a path or an even alternating cycle. A source with only one eligible lift can only occur in the lower matching, and a target with only one eligible lift only in the upper matching. Such vertices must be path endpoints. A path cannot have two such forced endpoints. If on the same side its length is even and its two end colors differ, although both would require the same color. If on opposite sides its length is odd and the colors coincide, although different colors would be required.

On a path start at the forced endpoint if present, otherwise at either endpoint with either eligible lift. Use any original label over the first edge. Upon reaching an interior vertex switch to its other lift before traversing the next edge. Every interior vertex has two eligible lifts. The terminal vertex also has two, since a forced endpoint was handled first. This lifts the path without collisions. For a cycle every vertex has both lifts. Take every other edge twice, using both lifts of a single original label there. This gives the same edge count and avoids a winding condition. The lifted edges cross the threshold and so are actual rises. Summing over thresholds proves (1).

## Charging missing vertical edges

At each mixed pair $x$ the two heights are $l(x),l(x)+1$. At the threshold $h=l(x)+1$ its lower source is forced when used, and so is its upper target. If a chosen lower matching leaves this source free and a chosen upper matching leaves this target free, the lifted matchings leave both free. Add the vertical edge between them. This works simultaneously at every such pair. Hence for any maximum child matchings
$$
 M(g)-M(l)-M(u)\ge
 \#\{x\text{ mixed}:x\text{ unused as a lower source and as an upper target}\}.
$$
The right hand side may be maximized over all maximum matchings independently at each node. Summing over all nodes without weights gives at most $M(f)\le N$ by telescoping. The same bound holds if a node has additional labels unavailable to either child.

Thus, for unbounded variance, almost all of the mass in the squared mixed fractions must be at nodes where even the best choices leave few simultaneous vacancies relative to that mass. This is a necessary condition only. The next issue is to use alternative maximum matchings, or alternating paths between spare endpoints, to force more gains with the actual smooth labels. No local lower bound is assumed.
