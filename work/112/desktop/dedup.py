"""dedup.py OUT IN... : merge enum19 outputs, keep one graph per isomorphism class
(option --rev: classes up to isomorphism and reversal).  Lines: n blocks of 8 hex, then arcs."""
import sys, collections
import networkx as nx
from networkx.algorithms.isomorphism import DiGraphMatcher
args = sys.argv[1:]; rev = '--rev' in args; args = [a for a in args if a != '--rev']
out, ins = args[0], args[1:]
def parse(h):
    n = len(h) // 8; o = [int(h[8*i:8*i+8], 16) for i in range(n)]
    g = nx.DiGraph(); g.add_nodes_from(range(n))
    g.add_edges_from((i, j) for i in range(n) for j in range(n) if o[i] >> j & 1)
    return g
def inv(g):
    deg = sorted((g.out_degree(v), g.in_degree(v)) for v in g)
    tri = sorted(sum(1 for a in g.successors(v) for b in g.successors(a) if g.has_edge(b, v)) for v in g)
    return (tuple(deg), tuple(tri), nx.weisfeiler_lehman_graph_hash(g, iterations=4))
buckets = collections.defaultdict(list); total = 0; kept = []
for fn in ins:
    for line in open(fn):
        line = line.split()
        if not line: continue
        total += 1
        g = parse(line[0])
        keys = [inv(g)]
        if rev: keys.append(inv(g.reverse(copy=True)))
        key = min(keys)
        cands = buckets[key]
        forms = [g] + ([g.reverse(copy=True)] if rev else [])
        if any(DiGraphMatcher(h, f).is_isomorphic() for h in cands for f in forms): continue
        cands.append(g); kept.append(line)
with open(out, 'w', newline='\n') as f:
    for l in kept: f.write(' '.join(l) + '\n')
print('read', total, 'classes', len(kept), 'by arcs', sorted(collections.Counter(int(l[1]) for l in kept).items()))
