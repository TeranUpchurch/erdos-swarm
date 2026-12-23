# Notes, attempt 1 (Problem 766, fixed-graph function)

Written up in partial.md:
- For l=k-2+t, 3<=t<=k-2: Bohman-Keevash lower bound n^{2-(k-2)/(l-1)}(log)^δ against theta graph θ_{s,t} + pendant path,
  s=1+floor((k-2)/t), upper bound n^{1+1/s}. If t | k-2, the upper exponent for l equals the lower exponent for l+1
  and the log gives strictness.
- k=6 completely: ex(domino) <= 0.6622 n^{3/2} < ex(K_{2,3}) ~ 0.7071 n^{3/2}, and every 8-edge bipartite graph on
  6 vertices contains K_{2,3}. Script: check_domino.py (sanity checks only).

Obstacles:
- Exponent window: this method gives l -> l+1 only if some l-edge graph has ex = O(n^{2-(k-2)/l}).
  Powers of a balanced rooted tree with more than 2 roots miss it; with 2 roots only thetas arise.
  K_{r,k-r}, r>=3, misses it as well. So it gives nothing for l > 2k-4 or for t not dividing k-2.
- Soft argument: ex(n;{G-e}) < ex(n;G) holds for the family, but I found no way to pass to a single G-e when G is
  not edge-transitive.
- k=7 (l=8..12): 10->11 (t=5) and 11->12 (top, edge-transitive) are fine. Open: 8->9 and 9->10.
  8->9: domino+pendant gives f(7,8) <= 0.6622 n^{3/2}, and 9-edge graphs containing K_{2,3} have constant >= 0.7071.
  What is left is the K_{2,3}-free 9-edge bipartite graphs on 7 vertices (Q_3 minus a vertex is one; not enumerated):
  need a lower bound for their ex above that of some 8-edge graph.
  9->10: every 10-edge bipartite graph on 7 vertices contains K_{2,3}; a 9-edge graph with constant < 0.7071 would do
  (Q_3 minus a vertex is the candidate; not attempted).
- Guess, not proved: the true constant for the domino is 1/2 (polarity graph).
