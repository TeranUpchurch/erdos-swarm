# Notes on Erdős 667 (attempt 1, 2026-12-23)

Notation: write F for the complement graph. Its class (p,r) is: every p-set spans at most r edges, with r = C(p,2) - q.
f(p,r) is the exponent of the minimum independence number, so f(p,r) = c(p,q). The live range is p-2 <= r <= C(p,2)-1.
The step "c(p,q-1) < c(p,q)" is the same as f(p,r+1) < f(p,r).

## Attack 1: combine every elementary rigorous bound by computer (bounds.py)
Lower bounds used:
- r <= p-2 gives 1.
- The sphere argument (below).
- Ramsey for K_s-free classes.
- Neighbourhood recursion x/(1+x) with x = f(p-1, r-p+1).
- Codegree recursion: take the max of n/d and (d^2/n)^y with y = f(p-2, r-2(p-2)), optimised jointly.
- Monotonicity in r.

Upper bounds used:
- Deletion, (p-2)/r.
- The K_{t+1}-free class (Bradač, 1/t) whenever turan(p,t) <= r.

Result for p <= 9 (`python bounds.py 9`): the strict steps proved are exactly the ones already known:
- q=2;
- q = C(p-2,2)+1 and q = C(p-1,2)+1;
- the Ivaj1 divisor steps.

Nothing new. Many open steps are touching points with L(q) = U(q-1). Examples: (4,3), (5,5), (5,3), (6,10), (6,8), (8,21).
At a touching point, ANY epsilon improvement of the lower bound would prove the step strict.

## Attack 2: sphere argument (rederives the Ivaj1 divisor steps; a self-contained proof)
Sparse range r = p-1+k, k >= 0. WLOG every component has >= p vertices; small components are absorbed with a loss of factor p.
Let j = floor((p-1)/(k+2)). For i <= j, the BFS sphere S_i around any root induces max degree <= k.
Reason: a star K_{1,k+1} inside S_i, together with the BFS root paths, is a connected subgraph with <= 1+(k+2)i <= p vertices and excess k. Extend it along the component to p vertices; that p-set has >= p+k edges, which is forbidden.
The standard odd-girth growth argument (find a slow-growth level, take S_i, delete B_{i+1}, recurse) then gives alpha >= n^{j/(j+1)}/O(1).
Comparing with deletion (p-2)/(p+k): the step is strict iff (k+2) | (p-1). This is exactly Ivaj1's family.
The theta-graph Turán bound (Faudree–Simonovits) only gives 1-1/l with l = 1+floor((p-2)/(k+2)). It is always weaker, and only touches when (k+2) | (p-2).

## Attack 3: chains to the girth problems (why the touching points are hard)
- q=2 to q=3 for every p: N(v) lies in class (p-1, C(p-1,2)-3). The recursion bottoms out at c(4,3) >= 1/2 and gives c(p,3) >= 1/(p-2) = U(c(p,2)).
  Since x/(1+x) is strictly increasing, c(4,3) > 1/2 would make the step q=2 to q=3 strict for ALL p >= 4. But c(4,3) > 1/2 is the girth-5 version of Erdős 159, which is open.
- (5,5): class (5,5) contains all girth-5 graphs, so c(5,5) <= c(4,3). Hence strictness c(5,5) > 1/2 implies c(4,3) > 1/2, which is again 159-hard.
- (6,10): class (6,5) means girth >= 7. It needs alpha >= n^{2/3+eps} for girth-7 graphs, beyond the Moore bound, which is the classic open problem.
- Conclusion: every touching point I checked is a "beat the Moore / sphere bound for independence in locally sparse graphs" problem. None is known.

## Attack 4: disproof via constructions that beat deletion
To get equality f(p,r) = f(p,r+1), we need an upper construction at r+1 that matches the lower bound at r.
- The only constructions beating deletion are Bradač's K_s-free graphs.
- An equality inside a K_s-free window would need K_s-free graphs with alpha = n^{1/(s-1)+o(1)} in which every p-set (p > s) spans <= C(s,2)-2 edges.
- Such graphs must contain many K_{s-1}. The constraint forces neighbourhoods into class (s, C(s-1,2)-3), whose lower bound pushes alpha above n^{1/(s-1)}. So there is no window of length 2 from this source; the computed table confirms L(r+1) < U(r) is never violated.
- Dead without a new algebraic construction. I could not see arXiv 2609.37987 (no network).

## Attack 5: p=5 open steps
- q=5: equivalent-hard to 159 (see Attack 3).
- q=3 (r=7 vs r=8): need c(5,3) > 3/8.
  - Structure: the common neighbourhood of an edge is independent; that of a non-edge induces a matching; N(v) has girth >= 5.
  - Elementary counting gives only 1/3. This is an Erdős–Rogers-type lower-bound problem, and I found no handle.

## Verdict / next ideas
- A full "yes" implies 159 (known). A "no" needs a construction beating deletion at the same p, and none is in sight.
- Most promising new partial: a rigorous epsilon-improvement at a touching point that is NOT a pure girth problem. Candidates are those where L comes from the codegree/neighbourhood recursion rather than the sphere, e.g. (6,8), (6,4), (8,14), (8,11). For these, check whether the recursion bottoms out at a girth problem too (it probably does: (6,8) has L = 1/2 from the sphere/K_3 bound).
- Do not redo: the elementary bound combination (bounds.py), the theta Turán bounds, the sphere argument.
