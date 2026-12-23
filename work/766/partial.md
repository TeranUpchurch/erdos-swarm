# Erdős Problem 766: partial results

`f(n;k,l) = min ex(n;G)` over graphs `G` with `k` vertices and `l` edges, `k < l <= k^2/4`, `k` fixed, `n -> infinity`.
Constants may depend on `k`. This is the fixed-graph function of `statement.md`, not the host-dependent forcing number.

## Results

Write `l = k-2+t`, so `k < l <= 2k-4` means `3 <= t <= k-2`.

**Theorem A (estimates).** For `3 <= t <= k-2` (and `l <= k^2/4`) there are `c, C, δ > 0` depending on `k` with

    c n^{1+(t-1)/(k+t-3)} (log n)^δ  <=  f(n;k,k-2+t)  <=  C n^{1+1/(1+floor((k-2)/t))}.

The lower bound, in the form `c n^{2-(k-2)/(l-1)} (log n)^δ`, holds for every `l` with `k < l <= k^2/4`.

**Corollary B (strict jumps).** Let `k < l <= 2k-4`, `t = l-k+2`, `q = floor((k-2)/t)`. For every `l'` with
`k-1+ceil((k-2)/q) <= l' <= k^2/4` we have `f(n;k,l) = o(f(n;k,l'))`.
In particular, if `t` divides `k-2` and `l+1 <= k^2/4`, then `f(n;k,l) = o(f(n;k,l+1))`, so
`f(n;k,l) < f(n;k,l+1)` for large `n`. The step from `l = 2k-4` to `2k-3` (`t = k-2`) is one such case.

**Theorem C (k = 6).** For large `n`, `f(n;6,7) < f(n;6,8) < f(n;6,9)`. This is the whole range `6 < l <= 9`,
so the answer to the monotonicity question is yes for `k = 6`.
(For `k <= 5` the range contains at most one value of `l`, so there is nothing to prove.)

**Not proved.** Strictness for `k >= 7` at steps `l -> l+1` other than those with `(l-k+2) | (k-2)` and the easy top step;
estimates with matching exponents (none are obtained here for general `l`; when `t | k-2` the two exponents are
`1+(t-1)/(k+t-3)` and `1+t/(k+t-2)`, which are close but different).

## Cited theorems

* **[BK]** T. Bohman, P. Keevash, *The early evolution of the H-free process*, Invent. Math. 181 (2010) 291-336.
  If `H` is strictly 2-balanced, i.e. `(e(F)-1)/(v(F)-2) < (e(H)-1)/(v(H)-2)` for all proper subgraphs `F` with
  `v(F) >= 3` (here `H` is bipartite and contains a cycle), then
  `ex(n;H) >= c n^{2-(v(H)-2)/(e(H)-1)} (log n)^{1/(e(H)-1)}`.
* **[FS]** R. Faudree, M. Simonovits, *On a class of degenerate extremal graph problems*, Combinatorica 3 (1983) 83-93.
  If `θ_{s,t}` is the union of `t` internally disjoint paths of length `s` with common ends, then
  `ex(n;θ_{s,t}) = O_{s,t}(n^{1+1/s})`, `s >= 2`. (For `s = 2` this is Kővári-Sós-Turán for `K_{2,t}`.)
* **[F]** Z. Füredi, *New asymptotics for bipartite Turán numbers*, J. Combin. Theory Ser. A 75 (1996) 141-144.
  `ex(n;K_{2,r+1}) = (√r/2 + o(1)) n^{3/2}`. Only `r = 2` is used: `ex(n;K_{2,3}) = (1/√2+o(1)) n^{3/2}`.

## Proof of Theorem A

**Lemma 1.** If `G` is a `k`-vertex graph obtained from `H` by successively adding vertices of degree 1, then
`ex(n;G) <= ex(n;H) + kn`.

*Proof.* Let a graph have `n` vertices and more than `ex(n;H)+kn` edges. Repeatedly delete vertices of degree less than `k`.
Fewer than `kn` edges are lost, so a nonempty graph with more than `ex(n;H)` edges and minimum degree at least `k` remains.
It contains `H` (it has at most `n` vertices). Since all degrees are at least `k`, the remaining at most `k-1` vertices
can be attached greedily. ∎

**Upper bound.** Put `q = floor((k-2)/t) >= 1`, `s = q+1`, `r = k-2-tq`. The graph `θ_{s,t}` has `2+t(s-1) = k-r` vertices
and `ts = k-r-2+t` edges. Attach a pendant path with `r` new vertices. The result has `k` vertices and `k-2+t = l` edges.
By [FS] and Lemma 1 its extremal number is `O(n^{1+1/s})`.

**Lower bound.** Let `G` have `k` vertices and `l > k` edges. If `G` is not bipartite, `ex(n;G) >= floor(n^2/4)`, which is
larger than claimed. Let `G` be bipartite. Among subgraphs of `G` with at least 3 vertices, choose `H` maximising
`(e-1)/(v-2)`, and among the maximisers one minimal under inclusion. Then `H` is strictly 2-balanced, and
`m := (e(H)-1)/(v(H)-2) >= (l-1)/(k-2) > 1`. Hence `e(H) >= v(H)`, so `H` contains a cycle. By [BK],
`ex(n;G) >= ex(n;H) >= c n^{2-1/m}(log n)^{1/(e(H)-1)} >= c n^{2-(k-2)/(l-1)}(log n)^{1/l}`.
There are finitely many `G`, so the constant can be chosen uniformly. With `l = k-2+t` the exponent is `1+(t-1)/(k+t-3)`. ∎

## Proof of Corollary B

Let `t' = l'-k+2`. The lower bound for `l'` is `c n^{1+(t'-1)/(k+t'-3)}(log n)^δ` and the upper bound for `l` is
`C n^{1+1/(1+q)}`. The ratio tends to infinity as soon as `1/(1+q) <= (t'-1)/(k+t'-3)`, that is
`k-2 <= q(t'-1)`, that is `t' >= 1+ceil((k-2)/q)`, that is `l' >= k-1+ceil((k-2)/q)`.
If `t | k-2`, then `(k-2)/q = t` and the condition is `l' >= k-1+t = l+1`. ∎

(The logarithmic factor matters: when `t | k-2`, the upper exponent for `l` equals the lower exponent for `l+1`.)

## Proof of Theorem C

**8 → 9.** Here `k-2 = 4` and `l = 8` gives `t = 4`, which divides 4. Apply Corollary B.

**7 → 8.** Let `D` be the *domino*: two 4-cycles sharing exactly one edge and no other vertex. It has 6 vertices and
7 edges, so `f(n;6,7) <= ex(n;D)`.

**Lemma 2.** `f(n;6,8) >= (1/√2+o(1)) n^{3/2}`.

*Proof.* A non-bipartite `G` has `ex(n;G) >= floor(n^2/4)`. A bipartite graph with 6 vertices and 8 edges has parts of
sizes `(2,4)` or `(3,3)`, since parts `(1,5)` allow only 5 edges. So it is `K_{2,4}` or `K_{3,3}` minus an edge.
Both contain `K_{2,3}`. Use [F]. ∎

**Lemma 3.** `ex(n;D) <= (√(32/73)+o(1)) n^{3/2}`, and `√(32/73) < 0.6622 < 0.7071 < 1/√2`.

Lemmas 2 and 3 give `f(n;6,7) < f(n;6,8)` for large `n`, with a gap of order `n^{3/2}`.

### Proof of Lemma 3

Let a `D`-free graph have `n` vertices and `e` edges. Let `N(u,w) = N(u)∩N(w)` and `cod(u,w) = |N(u,w)|` for `u ≠ w`.
For an edge `uv` let `B(uv)` be the set of edges `{z,w}` with `z ∈ N(u)\{v}`, `w ∈ N(v)\{u}`. Each gives a 4-cycle
`u v w z`, and two disjoint members of `B(uv)` give a domino with shared edge `uv`. So

> (0) `B(uv)` is an intersecting family of edges.

Call `{v,c}` *heavy* if `cod(v,c) >= 4`.

**(a) For fixed `u`, the sets `N(u,w)` over `w` heavy with `u` are pairwise disjoint.**
Suppose `v ∈ N(u,w)∩N(u,w')`, `w ≠ w'`, both pairs heavy. Choose `v' ∈ N(u,w')\{v,w}` and then
`v'' ∈ N(u,w)\{v,v',w'}`. Then `{v'',w}` and `{v',w'}` are disjoint members of `B(uv)`, contradicting (0).

Let `Out(v)` be the union of `N(v,c)` over all `c` heavy with `v`, and `out(v) = |Out(v)|`. By (a),
`out(v) = Σ_c cod(v,c)` over heavy `c`, and `out(v) <= d(v)`.

**(b) At most `e/4` edges `uv` satisfy both `u ∈ Out(v)` and `v ∈ Out(u)`.** Call such edges *double*.
Let `u ∈ N(v,c)` and `v ∈ N(u,x)` with `{v,c}`, `{u,x}` heavy.

First, `c = x`. Otherwise choose `w ∈ N(v,c)\{u,x}` (at least 2 choices) and `y ∈ N(u,x)\{v,c}` (at least 2 choices)
with `w ≠ y`. Then `c ∈ N(u)\{v}`, `w ∈ N(v)\{u}`, `y ∈ N(u)\{v}`, `x ∈ N(v)\{u}`, and `{c,w}`, `{y,x}` are disjoint
members of `B(uv)`, a contradiction.

So `c` is adjacent to both `u` and `v`, and `{u,c}`, `{v,c}` are heavy. Next, for given `v` and `c` there is at most one
double edge `vu` of this kind. Suppose `vu_1` and `vu_2` are two. Then `v ∈ N(u_i,c)` and `cod(u_i,c) >= 4`.
The set `N(u_1,c)\{v,u_2}` has at least 2 elements, and so does `N(u_2,c)\{v,u_1}`. Choose distinct `p_1`, `p_2` from
them. Then `{u_1,p_1}`, `{u_2,p_2}` are disjoint, with `u_i ∈ N(v)\{c}` and `p_i ∈ N(c)\{v}`, so they are disjoint
members of `B(vc)`, a contradiction.

By (a) the number of `c` heavy with `v` is at most `d(v)/4`. So `v` lies in at most `d(v)/4` double edges, and there are
at most `(1/2)Σ d(v)/4 = e/4` of them.

Consequently `Σ_v out(v) <= e + e/4`, and

    (1)   Σ_v (d(v)-out(v)) >= (3/4) e.

**(c) Light pairs.** For an ordered adjacent pair `(u,v)` let `W_{uv}` be the set of `w ∈ N(v)\{u}` with
`cod(u,w) ∈ {2,3}`. If `|W_{uv}| >= 7`, then there is a `c` heavy with `v` such that `u ∈ N(v,c)` and, for every
`w ∈ W_{uv}\{c}`, `N(u,w) = {v,c}` (in particular `w ∈ N(v,c)`).

For each `w ∈ W_{uv}` pick `z_w ∈ N(u,w)\{v}`. Then `{z_w,w} ∈ B(uv)`. An edge arises from at most two `w`, so
`|B(uv)| >= 4`. An intersecting family of at least 4 edges is a star. Let `c` be its centre. For `w ∈ W_{uv}\{c}` every
`z ∈ N(u,w)\{v}` has `c ∈ {z,w}`, so `z = c`. Thus `N(u,w) = {v,c}`, so `c ≠ v`, `c ~ u` and `c ~ w`. Hence `N(v,c)`
contains `u` and all of `W_{uv}\{c}`, at least 7 vertices, and `{v,c}` is heavy.

**(d) Counting.** Consider ordered paths `(u,v,w)`, `u ≠ w`, with `cod(u,w) ∈ {2,3}`, i.e. `w ∈ W_{uv}`. Call the path
*exceptional* if `|W_{uv}| <= 6`, or if `|W_{uv}| >= 7` and `w = c` with `c` as in (c). There are at most `6·2e = 12e`
exceptional paths. Let `R` be the number of non-exceptional ones. By (c), each has `u,w ∈ N(v,c)` for some `c` heavy
with `v`, so

    (2)   R <= Σ_v Σ_{c heavy with v} cod(v,c)^2 <= Σ_v out(v)^2.

Now `Σ_v d(v)(d(v)-1) = Σ cod(u,w)` over ordered pairs `u ≠ w`. Heavy pairs contribute `Σ_u out(u) <= 2e`. Every other
pair contributes at most `1 + max(0,cod(u,w)-1)`. For a pair with codegree 2 or 3, if one of its paths is exceptional,
the excess `cod-1` is at most 2, hence at most twice the number of its exceptional paths. If none is, then
`cod(u,w) = 2` by (c), and the excess 1 is half the number of its non-exceptional paths. So

    (3)   Σ_v d(v)^2 <= n^2 + 2e + 2e + 24e + R/2 <= n^2 + 28e + (1/2) Σ_v out(v)^2.

**Conclusion.** Let `X = Σ d(v)^2` and `Y = Σ out(v)^2`. Since `0 <= out(v) <= d(v)`, we have
`(d-out)^2 <= d^2-out^2`. With (1) and Cauchy-Schwarz,

    (9/16) e^2/n <= Σ (d(v)-out(v))^2 <= X - Y.

Also `4e^2/n <= X`. Adding, and using (3) in the form `2X - Y <= 2n^2 + 56e`,

    (73/16) e^2/n <= 2X - Y <= 2n^2 + 56e.

Hence `e = O(n^{3/2})`, so `56e = o(n^2)` and `e <= (√(32/73)+o(1)) n^{3/2}`. ∎

## Computer check (not used in the proof)

`check_domino.py` tests (a)-(d) on 150 random maximal domino-free graphs, some with planted twin vertices, and on two twin
blow-ups of projective-plane incidence graphs, where many non-exceptional paths occur. No violation was found. No double
edge occurred in these samples, so (b) was tested only vacuously. The script also confirms that all bipartite graphs on
6 vertices with 8 edges contain `K_{2,3}`.
